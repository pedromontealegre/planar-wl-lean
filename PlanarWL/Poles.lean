import PlanarWL.Cycles
import PlanarWL.Harmonic

/-! Ruedas y bipirámides. El ecuador se reconoce por su fibra o por el grado.
Se permiten colores de arcos distintos en sentidos opuestos. -/

namespace PlanarWL

/-- Ciclo de longitud `n+3` con `k` polos independientes adyacentes a todo el ciclo. -/
def cycleWithPoles (n k : ℕ) : SimpleGraph (Fin (n+3) ⊕ Fin k) where
  Adj
    | .inl i, .inl j => (SimpleGraph.cycleGraph (n+3)).Adj i j
    | .inr _, .inr _ => False
    | _, _ => True
  symm := by
    rintro (i | i) (j | j) h
    · exact SimpleGraph.Adj.symm h
    · trivial
    · trivial
    · exact h
  loopless := by rintro (i | i); exacts [(SimpleGraph.cycleGraph _).loopless _, id]

instance (n k : ℕ) : DecidableRel (cycleWithPoles n k).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph _).Adj i j))
  | .inr _, .inr _ => isFalse id
  | .inl _, .inr _ | .inr _, .inl _ => isTrue True.intro

variable {W : Type*} [Fintype W] {n k : ℕ} {G : Graph (Fin (n+3) ⊕ Fin k)} {H : Graph W}

private theorem rim_omits (hk : k ≤ 2) :
    OmitsAtMostTwo (Set.range (fun i : ℕ => Sum.inl (β := Fin k) (i : Fin (n+3)))) := by
  have mem (i : Fin (n+3)) :
      Sum.inl i ∈ Set.range (fun j : ℕ => Sum.inl (β := Fin k) (j : Fin (n+3))) :=
    ⟨i.val, by simp⟩
  have outside (v : Fin (n+3) ⊕ Fin k)
      (h : v ∉ Set.range (fun i : ℕ => Sum.inl (β := Fin k) (i : Fin (n+3)))) :
      ∃ j : Fin k, v = .inr j := by
    cases v with
    | inl i => exact (h (mem i)).elim
    | inr j => exact ⟨j,rfl⟩
  intro x y z hx hy hz
  obtain ⟨x,rfl⟩ := outside x hx
  obtain ⟨y,rfl⟩ := outside y hy
  obtain ⟨z,rfl⟩ := outside z hz
  simp only [Sum.inr.injEq, Fin.ext_iff]
  have := x.isLt
  have := y.isLt
  have := z.isLt
  omega

/-- Un ecuador marcado, incluso en el cuadrado de la bipirámide octaédrica.
Una unión de colores diagonales basta para reconocerlo. -/
theorem orbit_of_marked_rim (shape : G.graph = cycleWithPoles n k) (hk : k ≤ 2)
    (marked : ∀ j r, profile G (.inr j) (.inr j) ≠ profile G (.inl r) (.inl r))
    {z : Fin (n+3) ⊕ Fin k} {w : W} (diag : profile G z z = profile H w w) :
    ∃ f : Iso G H, f.bij z = w := by
  let p := fun i : ℕ => Sum.inl (β := Fin k) (i : Fin (n+3))
  let visible := fun c : StableColor => ∃ r s, (SimpleGraph.cycleGraph (n+3)).Adj r s ∧
    profile G (.inl r) (.inl s) = c
  apply orbit_of_cycle_omitting_two (p := p) (visible := visible) _ (rim_omits hk) diag
  constructor
  · exact fun i h => (cycle_neighbors n i).1 (Sum.inl.inj h)
  · intro i v
    cases v with
    | inl v =>
      simp only [p, Sum.inl.injEq]
      rw [← (cycle_neighbors n i).2 v]
      constructor
      · rintro ⟨r,s,adj,h⟩
        have eq := adj_of_atom (profile_atom h)
        rw [shape] at eq
        exact eq.mp adj
      · exact fun adj => ⟨_,_,adj,rfl⟩
    | inr v =>
      constructor
      · rintro ⟨r,s,_,h⟩
        exact (marked v r (profile_right_endpoint (profile_reverse h.symm))).elim
      · simp [p]

private theorem pole_degree (shape : G.graph = cycleWithPoles n k) (j : Fin k) :
    valency G (.inr j) = n + 3 := by
  classical
  unfold valency
  rw [Fintype.sum_sum_type]
  simp [shape, cycleWithPoles, indicator]

private theorem rim_degree (shape : G.graph = cycleWithPoles n k) (i : Fin (n+3)) :
    valency G (.inl i) = 2 + k := by
  classical
  have deg := SimpleGraph.cycleGraph_degree_three_le (v := i)
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] at deg
  unfold valency
  rw [Fintype.sum_sum_type]
  simp [shape, cycleWithPoles, indicator, Finset.sum_boole, deg]

private theorem octahedron_orbits {G : Graph (Fin 4 ⊕ Fin 2)} (shape : G.graph = cycleWithPoles 1 2) :
    LiftsOrbits G H := by
  intro z w diag
  obtain ⟨e,ez,c₀,c₁⟩ := align_two_columns (.inl 0) (.inl 1) diag
  have opposite : ∀ (a : Fin 4) (v : Fin 4 ⊕ Fin 2),
      (v ≠ .inl a ∧ ¬ (cycleWithPoles 1 2).Adj v (.inl a)) ↔ v = .inl (a+2) := by decide
  have mate (a : Fin 4) (c : Column G H e (.inl a)) : Column G H e (.inl (a+2)) := by
    apply column_of_singleton c
    intro v hv
    have opp := (opposite a _).mpr rfl
    have adj := adj_of_atom (profile_atom hv)
    rw [shape] at adj
    exact (opposite a v).mp ⟨fun eq => opp.1 ((profile_diagonal hv).mp eq), fun h => opp.2 (adj.mp h)⟩
  let p := fun i : ℕ => Sum.inl (β := Fin 2) (i : Fin 4)
  have known : ∀ x ∈ Set.range p, Column G H e x := by
    rintro _ ⟨i,rfl⟩
    change Column G H e (.inl (i : Fin 4))
    generalize (i : Fin 4) = j
    fin_cases j
    · exact c₀
    · exact c₁
    · exact mate 0 c₀
    · exact mate 1 c₁
  exact ⟨isoOfProfiles e (complete_columns (rim_omits (n := 1) (k := 2) (by decide))
    (Set.range_nonempty p) known), ez⟩

/-- Cubre todos los tamaños, también el tetraedro y el octaedro con ecuador
sin marcar, y permite prescribir la imagen de cualquier vértice. -/
theorem cycleWithPoles_orbits (shape : G.graph = cycleWithPoles n k) (hk : k ≤ 2) :
    LiftsOrbits G H := by
  by_cases degrees : n+3 = 2+k
  · have cases : (n = 0 ∧ k = 1) ∨ (n = 1 ∧ k = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · intro z w diag
      apply orbit_of_two_columns (a := Sum.inl (β := Fin 1) (0 : Fin 3)) (b := .inl 1) _ diag
      unfold OmitsAtMostTwo
      decide
    · exact octahedron_orbits shape
  · intro z w diag
    apply orbit_of_marked_rim shape hk _ diag
    intro j r same
    apply degrees
    have d := valency_agrees same
    rw [pole_degree shape, rim_degree shape] at d
    exact_mod_cast d

/-- Identificación absoluta de todos los ciclos, ruedas y bipirámides
con cualquier coloración inicial de vértices y arcos. -/
theorem cycleWithPoles_identified (shape : G.graph = cycleWithPoles n k) (hk : k ≤ 2)
    (h : TwoEquivalent G H) : Nonempty (Iso G H) :=
  (cycleWithPoles_orbits shape hk).identifies h

end PlanarWL
