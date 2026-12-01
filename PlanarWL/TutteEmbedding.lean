import PlanarWL.TutteBoundaryPolygon
import PlanarWL.TutteFacialCollar
import PlanarWL.TutteCollarEquilibrium
import PlanarWL.FaryWood
import PlanarWL.SidePatch

/-! El teorema de Tutte para los discos del manuscrito se deduce del teorema
clásico para grafos 3-conexos con pesos positivos por vértice (Gortler,
Gotsman y Thurston, teorema 4.1). El anillo se construye en una cara del
grafo, independientemente de las posiciones baricéntricas prescritas. -/

namespace PlanarWL.Tutte

open scoped Classical
open PolygonSeparation (Plane)
noncomputable section

/-- Enunciado 3-conexo demostrado en el módulo `WeightedTutte`. Los coeficientes de
cada vértice interior son positivos en todos sus vecinos y suman uno. -/
def ThreeConnectedWeightedTutte : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ (J : SimpleGraph X) (c : ZMod n ↪ X), (∀ i, J.Adj (c i) (c (i+1))) → OuterCycle J c →
    ThreeConnected J → ∀ p : X → Plane, Drawing (polygonGraph n) (p ∘ c) → StrictConvexRim (p ∘ c) →
    (∀ x ∉ Set.range c, ∃ w : X → ℝ, (∀ y ∈ J.neighborFinset x, 0<w y) ∧
      ∑ y ∈ J.neighborFinset x, w y=1 ∧ ∑ y ∈ J.neighborFinset x, w y • p y=p x) → Drawing J p

variable {X : Type} [Fintype X] {n : ℕ} [NeZero n]

theorem PositiveEquilibrium.barycenter {J : SimpleGraph X} {p : X → Plane} {x : X}
    (h : PositiveEquilibrium J p x) (neighbor : ∃ y, J.Adj x y) :
    ∃ w : X → ℝ, (∀ y ∈ J.neighborFinset x, 0<w y) ∧
      ∑ y ∈ J.neighborFinset x, w y=1 ∧ ∑ y ∈ J.neighborFinset x, w y • p y=p x := by
  classical
  obtain ⟨a,positive,off,eq⟩ := h
  obtain ⟨y,xy⟩ := neighbor
  let N := J.neighborFinset x
  let m := ∑ i ∈ N, a i
  have pos : 0<m := Finset.sum_pos' (fun i hi => (positive _ (J.mem_neighborFinset .. |>.mp hi)).le)
    ⟨y,(J.mem_neighborFinset ..).mpr xy,positive y xy⟩
  have bal : ∑ i ∈ N, a i • (p i-p x) = 0 := by
    rw [←eq]
    simp only [N,J.neighborFinset_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : J.Adj x i <;> simp [e,off]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sub_eq_zero] at bal
  refine ⟨fun i => m⁻¹*a i,fun i hi => mul_pos (inv_pos.mpr pos) (positive _ ((J.mem_neighborFinset ..).mp hi)),?_,?_⟩
  · change ∑ i ∈ N, m⁻¹*a i=1
    rw [←Finset.mul_sum]; exact inv_mul_cancel₀ pos.ne'
  · change ∑ i ∈ N, (m⁻¹*a i) • p i=p x
    simp only [mul_smul]
    rw [←Finset.smul_sum,bal,smul_smul,show m⁻¹*(∑ i ∈ N, a i)=1 from inv_mul_cancel₀ pos.ne',one_smul]

omit [NeZero n] in
private theorem preconnected_of_internal {J : SimpleGraph X} {c : ZMod n ↪ X}
    (internal : InternallyThreeConnected J c) : J.Preconnected := by
  rcases internal.2 ∅ (by simp) with all | ⟨bad,_⟩
  · intro x y
    exact (all ⟨x,by simp⟩ ⟨y,by simp⟩).map (SimpleGraph.Embedding.induce _).toHom
  · simp at bad

/-- El ciclo nuevo es inducido y su complemento es el grafo original
conexo. Por Jordan delimita una cara y por Fáry puede elegirse exterior. -/
theorem outerCycle_of_collar (size : 3≤n) (J : SimpleGraph X) (c : ZMod n ↪ X)
    (rim : ∀ i, J.Adj (c i) (c (i+1))) (outer : OuterCycle J c) (con : J.Preconnected) :
    OuterCycle (collarGraph J (polygonGraph n) c) (Sum.inr : ZMod n → X ⊕ ZMod n) := by
  let G := collarGraph J (polygonGraph n) c
  let pin := Function.Embedding.inr (α:=X) (β:=ZMod n)
  obtain ⟨p,z,draw,off,_,face⟩ := outer
  obtain ⟨q,y,hy,gp,drawing,front⟩ := Fary.Wood.general_position_with_chosen_face draw size rim off face
  have generic : Fary.Wood.GeneralPosition (q ∘ c) := fun _ _ _ a b d =>
    gp _ _ _ (c.injective.ne a) (c.injective.ne b) (c.injective.ne d)
  obtain ⟨g,dg⟩ := PolygonBand.drawing_with_collar size rim drawing generic hy front
  let rest := G.induce (Set.range pin)ᶜ
  let old (v : X) : {a : X ⊕ ZMod n // a ∉ Set.range pin} := ⟨Sum.inl v,by rintro ⟨i,h⟩; exact Sum.inr_ne_inl h⟩
  let hom : J →g rest := ⟨old,fun e => e⟩
  have part : rest.Preconnected := by
    have onto : Function.Surjective old := by
      rintro ⟨v|i,off⟩
      · exact ⟨v,rfl⟩
      · exact (off ⟨i,rfl⟩).elim
    intro a b
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact (con x y).map hom
  have step (i : ZMod n) : G.Adj (pin i) (pin (i+1)) := PolygonSeparation.step_adj size i
  obtain ⟨a,ha,_,border⟩ := face_of_nonseparating_cycle polygonJordan dg size pin step
    (fun _ _ h => h.2) part
  exact faryWithChosenFace size G pin step g dg a ha border

/-- Resultado 9 del artículo. El teorema ponderado para grafos 3-conexos
se aplica al polígono exterior. La restricción del dibujo al disco
original prueba el enunciado del manuscrito. -/
theorem convexBarycentricEmbedding_of_threeConnected (tutte : ThreeConnectedWeightedTutte) :
    ConvexBarycentricEmbedding := by
  intro X _ n _ size J c rim outer internal p strict mean
  let G := collarGraph J (polygonGraph n) c
  let pin := Function.Embedding.inr (α:=X) (β:=ZMod n)
  let P := collarPlacement p c
  have con := preconnected_of_internal internal
  have three := collar_three_connected_of_internal size J c rim internal
  have polygon : StrictConvexRim (P ∘ pin) := strict.outer_copy_strict (rimCenter (p ∘ c))
  apply restrict_drawing (J:=G) (Function.Embedding.inl (α:=X) (β:=ZMod n)) (fun h => h) (p:=P)
  apply tutte size G pin (fun i => PolygonSeparation.step_adj size i) (outerCycle_of_collar size J c rim outer con)
    three P (polygon.drawing size) polygon
  rintro (x|i) off
  · apply (collar_positive_equilibrium size J c rim p strict mean x).barycenter
    obtain ⟨walk⟩ := con x (c 0)
    have first {a b : X} (w : J.Walk a b) : a=b ∨ ∃ v, J.Adj a v := by
      cases w with
      | nil => exact Or.inl rfl
      | cons e _ => exact Or.inr ⟨_,e⟩
    rcases first walk with h|⟨v,h⟩
    · exact ⟨.inr 0,h⟩
    · exact ⟨.inl v,h⟩
  · exact (off ⟨i,rfl⟩).elim

end
end PlanarWL.Tutte
