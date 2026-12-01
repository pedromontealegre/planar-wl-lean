import PlanarWL.PublishedTutte
import PlanarWL.DrawnCycleCut
import PlanarWL.HarmonicPlacement

/-! Aplicación del teorema de Tutte a una cara del esqueleto con varios
parches interiores. Se conservan todos los vecinos de cada vértice interior. -/

namespace PlanarWL.Tutte

open scoped Classical

def StrictConvexRim {n : ℕ} (q : ZMod n → ℝ × ℝ) : Prop :=
  ∀ i, ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, L (q i) = L (q (i+1)) ∧
    ∀ j, j ≠ i → j ≠ i+1 → L (q j) < L (q i)

/-- Teorema baricéntrico de Tutte para borde estrictamente convexo,
en su versión internamente 3-conexa (Kleist et al., §4, ec. (1)). -/
def ConvexBarycentricEmbedding : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ (J : SimpleGraph X) (c : ZMod n ↪ X), (∀ i, J.Adj (c i) (c (i+1))) → OuterCycle J c →
  InternallyThreeConnected J c → ∀ p : X → ℝ × ℝ, StrictConvexRim (p ∘ c) →
    (∀ x ∉ Set.range c, (J.degree x : ℝ) • p x = ∑ y ∈ J.neighborFinset x, p y) → Drawing J p

variable {V : Type} [Fintype V] {G : Graph V} {F : Set V}

/-- Datos topológicos de la región cerrada de una cara. Las aristas entre
dos vértices del borde pueden quedar en el lado opuesto del ciclo. -/
structure PlanePatch (G : Graph V) (F : Set V) where
  vertices : Set V
  length : ℕ
  size : 3 ≤ length
  pin : ZMod length ↪ vertices
  graph : SimpleGraph vertices
  step : ∀ i, graph.Adj (pin i) (pin (i+1))
  outer : OuterCycle graph pin
  marked : ∀ v : vertices, v.val ∈ F ↔ v ∈ Set.range pin
  neighbors : ∀ x : vertices, x ∉ Set.range pin → ∀ y, G.graph.Adj x y → y ∈ vertices
  adj : ∀ x y : vertices, x ∉ Set.range pin → (graph.Adj x y ↔ G.graph.Adj x y)

instance (d : PlanePatch G F) : NeZero d.length := ⟨by have := d.size; omega⟩

theorem PlanePatch.internal (d : PlanePatch G F) (three : ThreeConnected G.graph) :
    InternallyThreeConnected d.graph d.pin := by
  let K := polygonGraph d.length
  have stepK (i : ZMod d.length) : K.Adj i (i+1) := by
    apply And.intro
    · exact fun eq => (d.step i).ne (congrArg d.pin eq)
    · exact Or.inl rfl
  have edges (i j : ZMod d.length) (e : K.Adj i j) : d.graph.Adj (d.pin i) (d.pin j) := by
    rcases e.2 with h | h
    · exact h ▸ d.step i
    · exact h ▸ (d.step j).symm
  have card : 3 ≤ Fintype.card (ZMod d.length) := by simpa only [ZMod.card] using d.size
  exact internal_of_collar d.size d.graph d.pin K stepK edges
    (collar_three_connected d.graph K d.pin card edges (cycle_delete_one d.size K stepK)
      (escape_to_boundary_in_disk G.graph three d.vertices d.graph d.pin card d.neighbors
        (fun x y off h => (d.adj x y off).mpr h)))

private theorem harmonic_planar_mean (p : V → ℝ × ℝ) {x : V} (hx : x ∉ F) :
    harmonicPlacement G F p x = ∑ y, transition G x y • harmonicPlacement G F p y := by
  apply Prod.ext
  · simpa only [harmonicPlacement,Prod.fst_sum,Prod.smul_fst,smul_eq_mul] using
      harmonicPlacement_mean G F (fun v => (p v).1) hx
  · simpa only [harmonicPlacement,Prod.snd_sum,Prod.smul_snd,smul_eq_mul] using
      harmonicPlacement_mean G F (fun v => (p v).2) hx

/-- El dibujo baricéntrico de la cara coincide con las posiciones armónicas
del grafo original, también si quitar el borde deja varias componentes en ella. -/
theorem PlanePatch.drawing (tutte : ConvexBarycentricEmbedding) (d : PlanePatch G F)
    (three : ThreeConnected G.graph) (pins : V → ℝ × ℝ)
    (strict : StrictConvexRim (fun i => pins (d.pin i))) :
    Drawing d.graph (fun x => harmonicPlacement G F pins x.val) := by
  let Q := harmonicPlacement G F pins
  apply tutte d.size d.graph d.pin d.step d.outer (d.internal three)
  · have on (i : ZMod d.length) : Q (d.pin i) = pins (d.pin i) :=
      harmonicPlacement_boundary G F pins ((d.marked _).mpr ⟨i,rfl⟩)
    simpa only [Function.comp_apply,on,Q,StrictConvexRim] using strict
  · intro x off
    apply degree_smul_of_transition
    change Q x = ∑ y : d.vertices, transition (uncolored d.graph) x y • Q y
    simp_rw [local_transition d.graph x (d.neighbors x off) (fun y => d.adj x y off)]
    rw [show Q x = _ from harmonic_planar_mean pins (mt (d.marked x).mp off)]
    symm
    apply sum_restrict_to_pins d.vertices (fun u => transition G x u • Q u)
    intro y outside
    have zero : transition G x y = 0 := by
      apply le_antisymm _ ((transition_stochastic G).nonneg x y)
      apply le_of_not_gt
      intro h
      exact outside ((transition_step h).elim (fun eq => eq ▸ x.property) (d.neighbors x off y))
    simp [zero]

end PlanarWL.Tutte
