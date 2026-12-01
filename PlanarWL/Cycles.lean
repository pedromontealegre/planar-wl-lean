import PlanarWL.Reconstruction
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Las dos primeras letras fijan las columnas de todo el ciclo de un
esqueleto visible. Si el ciclo es generador se recupera el grafo entero. -/

namespace PlanarWL

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

abbrev StableColor := (t : ℕ) → PairColor t

def Column (G : Graph V) (H : Graph W) (e : V ≃ W) (b : V) : Prop :=
  ∀ x, profile G x b = profile H (e x) (e b)

/-- Un testigo de color único en una columna alineada determina su propia columna. -/
theorem column_of_singleton {e : V ≃ W} {a b : V} (col : Column G H e a)
    (only : ∀ v, profile G v a = profile G b a → v = b) : Column G H e b := by
  intro x
  obtain ⟨k,hk⟩ := match_witnesses (col x)
  obtain ⟨v,hv⟩ := k.surjective (e b)
  obtain ⟨left,right⟩ := hk v
  rw [hv] at left right
  exact only v (right.trans (col b).symm) ▸ left

/-- Al recorrer el soporte del color, los dos únicos vecinos de cada
vértice intermedio son su predecesor y su sucesor. -/
structure CycleTrace (G : Graph V) (visible : StableColor → Prop) (p : ℕ → V) : Prop where
  distinct : ∀ i, p i ≠ p (i + 2)
  neighbors : ∀ i z, visible (profile G z (p (i + 1))) ↔ z = p i ∨ z = p (i + 2)

theorem two_neighbor_colors {e : V ≃ W} {a b c : V} (visible : StableColor → Prop) (ne : a ≠ c)
    (neighbors : ∀ z, visible (profile G z b) ↔ z = a ∨ z = c)
    (cur : Column G H e b) (x : V) :
    (profile G x a = profile H (e x) (e a) ∧ profile G x c = profile H (e x) (e c)) ∨
    (profile G x a = profile H (e x) (e c) ∧ profile G x c = profile H (e x) (e a)) := by
  obtain ⟨k, hk⟩ := match_witnesses (cur x)
  have image (z : V) (hz : z = a ∨ z = c) : k z = e a ∨ k z = e c := by
    have hz' := (neighbors z).mpr hz
    obtain ⟨y, hy⟩ := e.surjective (k z)
    rw [(hk z).2, ← hy, ← cur y] at hz'
    rcases (neighbors y).mp hz' with rfl | rfl
    · exact Or.inl hy.symm
    · exact Or.inr hy.symm
  rcases image c (Or.inr rfl) with hc | hc
  · rcases image a (Or.inl rfl) with ha | ha
    · exact (ne (k.injective (ha.trans hc.symm))).elim
    · exact Or.inr ⟨ha ▸ (hk a).1, hc ▸ (hk c).1⟩
  · rcases image a (Or.inl rfl) with ha | ha
    · exact Or.inl ⟨ha ▸ (hk a).1, hc ▸ (hk c).1⟩
    · exact (ne (k.injective (ha.trans hc.symm))).elim

theorem next_column {e : V ≃ W} {a b c : V} (visible : StableColor → Prop) (ne : a ≠ c)
    (neighbors : ∀ z, visible (profile G z b) ↔ z = a ∨ z = c)
    (prev : Column G H e a) (cur : Column G H e b) : Column G H e c := by
  intro x
  rcases two_neighbor_colors visible ne neighbors cur x with direct | swapped
  · exact direct.2
  · exact swapped.2.trans ((prev x).symm.trans swapped.1)

theorem cycle_columns {visible : StableColor → Prop} {p : ℕ → V} (trace : CycleTrace G visible p)
    {e : V ≃ W} (h₀ : Column G H e (p 0)) (h₁ : Column G H e (p 1)) :
    ∀ i, Column G H e (p i) :=
  Nat.twoStepInduction h₀ h₁ fun i => next_column visible (trace.distinct i) (trace.neighbors i)

/-- La tabla de intersección permite elegir una biyección con la imagen
prescrita de un testigo que tenga los dos colores requeridos. -/
theorem match_witnesses_at {a b z : V} {c d w : W}
    (hp : profile G a b = profile H c d) (hl : profile G a z = profile H c w)
    (hr : profile G z b = profile H w d) :
    ∃ e : V ≃ W, e z = w ∧ ∀ x, profile G a x = profile H c (e x) ∧
      profile G x b = profile H (e x) d := by
  classical
  obtain ⟨e, he⟩ := match_witnesses hp
  refine ⟨e.trans (Equiv.swap (e z) w), Equiv.swap_apply_left .., fun x => ?_⟩
  exact ⟨(he x).1.trans (Equiv.apply_swap_eq_self ((he z).1.symm.trans hl) (e x)).symm,
    (he x).2.trans (Equiv.apply_swap_eq_self (v := fun y => profile H y d)
      ((he z).2.symm.trans hr) (e x)).symm⟩

private theorem bag_last {K : Type*} {f g : V → K} (y : V) (counts : bag f = bag g)
    (others : ∀ z, z ≠ y → f z = g z) : f y = g y := by
  classical
  let rest := Finset.univ.erase y
  have split (v : V → K) : bag v = v y ::ₘ rest.val.map v := by
    rw [← Multiset.map_cons, bag]
    exact congrArg (Multiset.map v) (Multiset.cons_erase (Finset.mem_univ y)).symm
  have same : rest.val.map f = rest.val.map g :=
    Multiset.map_congr rfl fun z hz => others z (Finset.mem_erase.mp hz).1
  rw [split f, split g, same] at counts
  exact (Multiset.cons_inj_left _).mp counts

def OmitsAtMostTwo (S : Set V) : Prop :=
  ∀ x y z, x ∉ S → y ∉ S → z ∉ S → x = y ∨ x = z ∨ y = z

/-- Cuando se conocen todas las columnas salvo dos, en la fila de un
vértice exterior solo puede faltar la entrada hacia el otro. El histograma
de la fila y su diagonal fijan esa última entrada. -/
theorem complete_columns {S : Set V} (small : OmitsAtMostTwo S) (nonempty : S.Nonempty)
    {e : V ≃ W} (known : ∀ a ∈ S, Column G H e a) (x y : V) :
    profile G x y = profile H (e x) (e y) := by
  classical
  by_cases hy : y ∈ S
  · exact known y hy x
  by_cases hx : x ∈ S
  · exact profile_reverse (known x hx y)
  obtain ⟨a,ha⟩ := nonempty
  have diag := profile_right_endpoint (profile_reverse (known a ha x))
  by_cases eq : x = y
  · exact eq ▸ diag
  obtain ⟨k,hk⟩ := match_witnesses diag
  apply bag_last (g := fun z => profile H (e x) (e z)) y
  · exact bag_congr (k.trans e.symm) fun z => by simpa using (hk z).1
  · intro z hzy
    by_cases hz : z ∈ S
    · exact known z hz x
    · rcases small x y z hx hy hz with h | rfl | h
      · exact (eq h).elim
      · exact diag
      · exact (hzy h.symm).elim

/-- Se pueden alinear dos columnas elegidas en el origen y prescribir a la
vez la imagen de un vértice de igual color diagonal. -/
theorem align_two_columns (a b : V) {z : V} {w : W} (diag : profile G z z = profile H w w) :
    ∃ e : V ≃ W, e z = w ∧ Column G H e a ∧ Column G H e b := by
  obtain ⟨s, hs⟩ := match_witnesses diag
  obtain ⟨t, ht⟩ := match_witnesses (hs a).2
  obtain ⟨e, ez, he⟩ := match_witnesses_at (ht b).1 (hs a).2 (profile_reverse (ht b).2)
  have ea : e a = s a := ((profile_diagonal (he a).1).mp rfl).symm
  have eb : e b = t b := (profile_diagonal (he b).2).mp rfl
  exact ⟨e, ez, fun x => ea.symm ▸ profile_reverse (he x).1, fun x => eb.symm ▸ (he x).2⟩

theorem orbit_of_two_columns {a b : V} (small : OmitsAtMostTwo ({a,b} : Set V))
    {z : V} {w : W} (diag : profile G z z = profile H w w) : ∃ f : Iso G H, f.bij z = w := by
  obtain ⟨e,ez,ca,cb⟩ := align_two_columns a b diag
  have known : ∀ x ∈ ({a,b} : Set V), Column G H e x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ca
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ cb
  exact ⟨isoOfProfiles e (complete_columns small ⟨a,Set.mem_insert _ _⟩ known), ez⟩

theorem orbit_of_cycle_omitting_two {visible : StableColor → Prop} {p : ℕ → V}
    (trace : CycleTrace G visible p) (small : OmitsAtMostTwo (Set.range p)) {z : V} {w : W}
    (diag : profile G z z = profile H w w) : ∃ f : Iso G H, f.bij z = w := by
  obtain ⟨e,ez,h₀,h₁⟩ := align_two_columns (p 0) (p 1) diag
  have columns : ∀ b ∈ Set.range p, Column G H e b := by
    rintro _ ⟨i,rfl⟩
    exact cycle_columns trace h₀ h₁ i
  exact ⟨isoOfProfiles e (complete_columns small (Set.range_nonempty _) columns), ez⟩

theorem orbit_of_spanning_cycle {visible : StableColor → Prop} {p : ℕ → V}
    (trace : CycleTrace G visible p) (covers : Function.Surjective p) {z : V} {w : W}
    (diag : profile G z z = profile H w w) : ∃ f : Iso G H, f.bij z = w :=
  orbit_of_cycle_omitting_two trace (fun x _ _ hx _ _ => (hx (covers x)).elim) diag

theorem identifies_of_spanning_cycle {visible : StableColor → Prop} {p : ℕ → V}
    (trace : CycleTrace G visible p) (covers : Function.Surjective p) (h : TwoEquivalent G H) :
    Nonempty (Iso G H) :=
  identifies_of_orbits (p 0) (fun _ => orbit_of_spanning_cycle trace covers) h

theorem cycle_neighbors (n i : ℕ) :
    (i : Fin (n+3)) ≠ ((i+2 : ℕ) : Fin (n+3)) ∧ ∀ z,
    (SimpleGraph.cycleGraph (n+3)).Adj z ((i+1 : ℕ) : Fin (n+3)) ↔ z = i ∨ z = ((i+2 : ℕ) : Fin (n+3)) := by
  constructor
  · intro he
    have htwo : (2 : Fin (n+3)) ≠ 0 := by
      intro hh
      have hh' := congrArg Fin.val hh
      change 2 % (n + 3) = 0 at hh'
      rw [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at hh'
      omega
    apply htwo
    simpa using he.symm
  · intro z
    rw [SimpleGraph.adj_comm _ z]
    change z ∈ (SimpleGraph.cycleGraph (n+3)).neighborSet _ ↔ _
    rw [SimpleGraph.cycleGraph_neighborSet]
    simp [Nat.cast_add, add_assoc, one_add_one_eq_two]

/-- La familia de todos los ciclos de longitud al menos tres, con colores
arbitrarios de vértices y arcos y sin hipótesis sobre el candidato. -/
theorem cycleGraph_identified (n : ℕ) (G : Graph (Fin (n + 3)))
    (cycle : G.graph = SimpleGraph.cycleGraph (n + 3)) {H : Graph W} (h : TwoEquivalent G H) :
    Nonempty (Iso G H) := by
  let p (i : ℕ) : Fin (n + 3) := i
  apply identifies_of_spanning_cycle (p := p) (visible := fun c => (c 0).edge.isSome) _ _ h
  · constructor
    · exact fun i => (cycle_neighbors n i).1
    · intro i z
      change (G.edge z (p (i+1))).isSome ↔ _
      rw [← G.adj_iff_edge, cycle]
      exact (cycle_neighbors n i).2 z
  · intro x
    exact ⟨x.val, by simp [p]⟩

theorem small_graphs_identified {V W : Type*} [Fintype V] [Fintype W]
    {G : Graph V} {H : Graph W} (size : Fintype.card V ≤ 3) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  classical
  apply LiftsOrbits.identifies _ eqv
  intro z w diag
  apply orbit_of_two_columns (a := z) (b := z) _ diag
  intro x y t hx hy ht
  by_contra! diff
  have xz : x ≠ z := by simpa using hx
  have yz : y ≠ z := by simpa using hy
  have tz : t ≠ z := by simpa using ht
  have card := Finset.card_le_univ ({x,y,t,z} : Finset V)
  simp [Finset.card_insert_of_not_mem,xz,yz,tz,diff.1,diff.2.1,diff.2.2] at card
  omega

end PlanarWL
