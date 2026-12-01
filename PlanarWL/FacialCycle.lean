import PlanarWL.DrawnCycleCut

/-! El cambio de cara exterior del §3 a partir de Jordan poligonal y del
teorema de Fáry–Wagner para grafos planos con encaje prescrito. -/

namespace PlanarWL.Tutte

/-- Consecuencia del teorema de Jordan para una poligonal simple cerrada:
hay dos regiones distintas y ambas tienen la poligonal entera por frontera. -/
def PolygonJordan : Prop := ∀ {n : ℕ} [NeZero n], 3 ≤ n → ∀ u : ZMod n → ℝ × ℝ,
  Drawing (polygonGraph n) u →
    let F := boundaryTrace u id
    ∃ a ∉ F, ∃ b ∉ F, Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) ∧
      frontier (connectedComponentIn Fᶜ a) = F ∧ frontier (connectedComponentIn Fᶜ b) = F

/-- Especialización de Fáry–Wagner para una cara elegida en la esfera.
Se toma el punto del infinito en esa cara y se realiza el encaje prescrito
por aristas rectas. Los datos son de un grafo plano arbitrario. -/
def FaryWithChosenFace : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ (J : SimpleGraph X) (c : ZMod n ↪ X), (∀ i, J.Adj (c i) (c (i+1))) →
  ∀ (p : X → ℝ × ℝ), Drawing J p → ∀ a ∉ drawingTrace J p,
    frontier (connectedComponentIn (drawingTrace J p)ᶜ a) = boundaryTrace p c → OuterCycle J c

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → ℝ × ℝ} {n : ℕ} [NeZero n]
  {c : ZMod n ↪ V}

/-- La cara con borde c existe también cuando la componente del grafo está
en el lado no acotado de la poligonal. La prueba incluye los índices k
que no corresponden a ninguna componente. -/
theorem cut_outer_of_jordan_fary (jordan : PolygonJordan) (fary : FaryWithChosenFace)
    (draw : Drawing G p) (size : 3 ≤ n) (edges : ∀ i, G.Adj (c i) (c (i+1))) (k : ℕ) :
    OuterCycle (cutGraph G c k) (diskPin G c k) := by
  classical
  have rim : Drawing (polygonGraph n) (p ∘ c) := by
    apply restrict_drawing c _ draw
    intro i j h
    rcases h.2 with rfl | rfl
    · exact edges i
    · exact (edges j).symm
  let F := boundaryTrace p c
  obtain ⟨a,ha,b,hb,disjoint,frontA,frontB⟩ := jordan size _ rim
  let A := connectedComponentIn Fᶜ a
  let B := connectedComponentIn Fᶜ b
  have chooseFace (w : ℝ × ℝ) (outside : w ∉ F)
      (front : frontier (connectedComponentIn Fᶜ w) = F)
      (free : ∀ x : diskVertices G c k, x.val ∉ Set.range c → p x ∉ connectedComponentIn Fᶜ w) :
      OuterCycle (cutGraph G c k) (diskPin G c k) := by
    obtain ⟨off,same⟩ := region_after_cut draw edges w outside free
    exact fary size _ _ (cutGraph_step edges) _ (cut_drawing draw) w off (same ▸ front)
  by_cases clear : ∀ x : diskVertices G c k, x.val ∉ Set.range c → p x ∉ A
  · exact chooseFace a ha frontA clear
  · push_neg at clear
    obtain ⟨x,hx,inA⟩ := clear
    apply chooseFace b hb frontB
    intro y hy inB
    have same := ((x.property.resolve_left hx).2).trans ((y.property.resolve_left hy).2).symm
    have path := (diskIndex_iff_reachable (J := G) (⟨x.val,hx⟩ : {v // v ∉ Set.range c}) ⟨y.val,hy⟩).mp same
    have inX := patch_in_region draw edges path
    have which : A = connectedComponentIn Fᶜ (p x) := connectedComponentIn_eq inA
    have inYA : p y ∈ A := which.symm ▸ inX
    exact Set.disjoint_left.mp disjoint inYA inB

end PlanarWL.Tutte
