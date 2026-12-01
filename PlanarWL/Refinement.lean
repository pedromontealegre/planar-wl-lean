import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold

/-! Refinamiento con nombres canónicos. La igualdad de multiconjuntos conserva
la multiplicidad de cada testigo, incluso al comparar dos tipos de vértices. -/

namespace PlanarWL

structure Graph (V : Type*) where
  graph : SimpleGraph V
  vertex : V → ℕ
  arc : V → V → ℕ

def uncolored {V : Type*} (G : SimpleGraph V) : Graph V :=
  ⟨G, fun _ => 0, fun _ _ => 0⟩

variable {V W : Type*}

/-- Las etiquetas fuera de las aristas carecen de significado. -/
noncomputable def Graph.edge (G : Graph V) (x y : V) : Option (ℕ × ℕ) := by
  classical
  exact if G.graph.Adj x y then some (G.arc x y, G.arc y x) else none

theorem Graph.adj_iff_edge (G : Graph V) (x y : V) :
    G.graph.Adj x y ↔ (G.edge x y).isSome := by
  classical
  by_cases h : G.graph.Adj x y <;> simp [Graph.edge, h]

structure Iso (G : Graph V) (H : Graph W) where
  bij : V ≃ W
  vertex : ∀ x, G.vertex x = H.vertex (bij x)
  edge : ∀ x y, G.edge x y = H.edge (bij x) (bij y)

theorem Iso.adj {G : Graph V} {H : Graph W} (f : Iso G H) (x y : V) :
    G.graph.Adj x y ↔ H.graph.Adj (f.bij x) (f.bij y) := by
  rw [G.adj_iff_edge, H.adj_iff_edge, f.edge]

def bag {α β : Type*} [Fintype α] (f : α → β) : Multiset β := Finset.univ.val.map f

theorem bag_congr {α β C : Type*} [Fintype α] [Fintype β]
    {f : α → C} {g : β → C} (e : α ≃ β) (h : ∀ x, f x = g (e x)) :
    bag f = bag g := by
  unfold bag
  rw [show f = g ∘ e from funext h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem bag_eq_iff {α β C : Type*} [Fintype α] [Fintype β] (f : α → C) (g : β → C) :
    bag f = bag g ↔ ∃ e : α ≃ β, ∀ x, f x = g (e x) := by
  classical
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => bag_congr e he⟩
  have cards (c : C) : Fintype.card {x // f x = c} = Fintype.card {y // g y = c} := by
    have hc := congrArg (Multiset.count c) h
    simp only [bag, Multiset.count_map, eq_comm (a := c)] at hc
    simpa only [Fintype.card_subtype, Finset.card_def, Finset.filter_val] using hc
  let e := fun c => Fintype.equivOfCardEq (cards c)
  exact ⟨Equiv.ofFiberEquiv e, fun x => (Equiv.ofFiberEquiv_map e x).symm⟩

def VertexColor : ℕ → Type
  | 0 => ℕ
  | t+1 => VertexColor t × Multiset (VertexColor t × (ℕ × ℕ))

noncomputable def one [Fintype V] (G : Graph V) : (t : ℕ) → V → VertexColor t
  | 0, x => G.vertex x
  | t+1, x => by
    classical
    exact (one G t x, bag fun y : G.graph.neighborSet x =>
      (one G t y, G.arc x y, G.arc y x))

def OneEquivalent [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) : Prop :=
  ∀ t, bag (one G t) = bag (one H t)

structure Atom where
  diagonal : Bool
  source : ℕ
  target : ℕ
  edge : Option (ℕ × ℕ)
  deriving DecidableEq

noncomputable def atom (G : Graph V) (x y : V) : Atom := by
  classical
  exact ⟨decide (x = y), G.vertex x, G.vertex y, G.edge x y⟩

theorem adj_of_atom {G : Graph V} {H : Graph W} {a b : V} {c d : W}
    (h : atom G a b = atom H c d) : G.graph.Adj a b ↔ H.graph.Adj c d := by
  have edges : G.edge a b = H.edge c d := congrArg Atom.edge h
  rw [G.adj_iff_edge, H.adj_iff_edge, edges]

def PairColor : ℕ → Type
  | 0 => Atom
  | t+1 => PairColor t × Multiset (PairColor t × PairColor t)

noncomputable def two [Fintype V] (G : Graph V) : (t : ℕ) → V → V → PairColor t
  | 0, x, y => atom G x y
  | t+1, x, y => (two G t x y, bag fun z => (two G t x z, two G t z y))

/-- Un nombre estable es el perfil de todas las rondas con el mismo vocabulario. -/
noncomputable def profile [Fintype V] (G : Graph V) (x y : V) := fun t => two G t x y

def TwoEquivalent [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) : Prop :=
  ∀ t, bag (fun p : V × V => two G t p.1 p.2) = bag (fun p : W × W => two H t p.1 p.2)

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

theorem two_truncate {a b : V} {c d : W} {i j : ℕ} (le : i ≤ j) :
    two G j a b = two H j c d → two G i a b = two H i c d := by
  induction j, le using Nat.le_induction with
  | base => exact id
  | succ j _ ih => exact fun h => ih (congrArg Prod.fst h)

/-- Un único nivel separa todas las parejas de perfiles distintos de las dos entradas. -/
theorem exists_comparison_round (G : Graph V) (H : Graph W) :
    ∃ k, ∀ (p : V × V) (q : W × W),
      two G k p.1 p.2 = two H k q.1 q.2 → profile G p.1 p.2 = profile H q.1 q.2 := by
  classical
  let first (z : (V × V) × (W × W)) : ℕ :=
    if h : ∃ t, two G t z.1.1 z.1.2 ≠ two H t z.2.1 z.2.2 then Nat.find h else 0
  refine ⟨Finset.univ.sup first, fun p q he => ?_⟩
  funext t
  by_contra hn
  have bad : ∃ i, two G i p.1 p.2 ≠ two H i q.1 q.2 := ⟨t, hn⟩
  have bound := Finset.le_sup (f := first) (Finset.mem_univ (p, q))
  have hle : Nat.find bad ≤ Finset.univ.sup first := by simpa [first, bad] using bound
  exact Nat.find_spec bad (two_truncate hle he)

/-- Tabla de intersección estable. Una sola biyección empareja simultáneamente
los dos colores de cada testigo y sirve en todas las rondas. -/
theorem match_witnesses {a b : V} {c d : W} (h : profile G a b = profile H c d) :
    ∃ e : V ≃ W, ∀ z, profile G a z = profile H c (e z) ∧
      profile G z b = profile H (e z) d := by
  obtain ⟨k, hk⟩ := exists_comparison_round G H
  have hm := congrArg Prod.snd (congrFun h (k + 1))
  obtain ⟨e, he⟩ := (bag_eq_iff _ _).mp hm
  exact ⟨e, fun z => ⟨hk (a,z) (c,e z) (congrArg Prod.fst (he z)),
    hk (z,b) (e z,d) (congrArg Prod.snd (he z))⟩⟩

theorem twoEquivalent_iff :
    TwoEquivalent G H ↔ ∃ e : (V × V) ≃ (W × W), ∀ p : V × V,
      profile G p.1 p.2 = profile H (e p).1 (e p).2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_comparison_round G H
    obtain ⟨e, he⟩ := (bag_eq_iff _ _).mp (h k)
    exact ⟨e, fun p => hk p (e p) (he p)⟩
  · rintro ⟨e, he⟩ t
    exact bag_congr e fun p => congrFun (he p) t

theorem profile_atom {x y : V} {u v : W} (h : profile G x y = profile H u v) :
    atom G x y = atom H u v := congrFun h 0

theorem profile_diagonal {x y : V} {u v : W} (h : profile G x y = profile H u v) :
    x = y ↔ u = v := by
  classical
  simpa [atom] using congrArg Atom.diagonal (profile_atom h)

theorem profile_right_endpoint {x y : V} {u v : W} (h : profile G x y = profile H u v) :
    profile G y y = profile H v v := by
  obtain ⟨e, he⟩ := match_witnesses h
  have hev : e y = v := (profile_diagonal (he y).2).mp rfl
  exact hev ▸ (he y).2

/-- Inversión de una pareja con arcos orientados y de cada pareja de testigos. -/
def reverseColor : (t : ℕ) → PairColor t → PairColor t
  | 0, c => ⟨c.diagonal, c.target, c.source, c.edge.map Prod.swap⟩
  | t+1, c => (reverseColor t c.1, c.2.map fun p => (reverseColor t p.2, reverseColor t p.1))

theorem two_reverse (t : ℕ) (a b : V) : two G t b a = reverseColor t (two G t a b) := by
  classical
  induction t generalizing a b with
  | zero =>
    by_cases hab : G.graph.Adj a b
    · simp [two, reverseColor, atom, Graph.edge, hab, G.graph.symm hab, eq_comm (a := b)]
    · simp [two, reverseColor, atom, Graph.edge, hab, mt (G.graph.adj_comm b a).mp hab, eq_comm (a := b)]
  | succ t ih =>
    apply Prod.ext (ih a b)
    simp only [two, reverseColor, bag, Multiset.map_map, Function.comp_def]
    exact congrArg (fun f => Finset.univ.val.map f) (funext fun z => Prod.ext (ih z b) (ih a z))

theorem profile_reverse {x y : V} {u v : W} (h : profile G x y = profile H u v) :
    profile G y x = profile H v u := by
  funext t
  exact (two_reverse t x y).trans ((congrArg (reverseColor t) (congrFun h t)).trans (two_reverse t u v).symm)

end PlanarWL
