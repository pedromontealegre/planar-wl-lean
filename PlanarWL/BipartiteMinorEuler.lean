import PlanarWL.BipartiteEulerCuts
import PlanarWL.ContactBranches

/-! Resultado 8 del artículo. La fórmula de Euler se aplica al menor dibujado.
La suma de las longitudes de las listas de vecinos cuenta cada arista una vez. -/

namespace PlanarWL

open scoped Classical

namespace BipartiteEuler

private noncomputable def neighborEdgeEquiv {L R : Type} (N : R → Finset L) :
    (Σ j : R, {i // i ∈ N j}) ≃ (bipartiteNeighbors N).edgeSet := by
  let edge (w : Σ j : R, {i // i ∈ N j}) : (bipartiteNeighbors N).edgeSet :=
    ⟨s(Sum.inl w.2.val,Sum.inr w.1),w.2.property⟩
  apply Equiv.ofBijective edge
  constructor
  · rintro ⟨j,i,hi⟩ ⟨k,l,hl⟩ equal
    have ends := Sym2.eq_iff.mp (congrArg Subtype.val equal)
    change ((Sum.inl i : L ⊕ R) = .inl l ∧ (Sum.inr j : L ⊕ R) = .inr k) ∨ _ at ends
    rcases ends with ⟨il,jk⟩ | ⟨bad,_⟩
    · cases Sum.inr.inj jk
      cases Sum.inl.inj il
      rfl
    · exact Sum.noConfusion bad
  · rintro ⟨w,hw⟩
    induction w using Sym2.inductionOn with
    | _ u v =>
      cases u with
      | inl i =>
        cases v with
        | inl l => exact False.elim hw
        | inr j => exact ⟨⟨j,i,hw⟩,rfl⟩
      | inr j =>
        cases v with
        | inl i => exact ⟨⟨j,i,hw⟩,Subtype.ext (Sym2.eq_swap ..)⟩
        | inr k => exact False.elim hw

theorem card_edges {L R : Type} [Fintype L] [Fintype R] (N : R → Finset L) :
    Fintype.card (bipartiteNeighbors N).edgeSet = ∑ j, (N j).card := by
  classical
  rw [← Fintype.card_congr (neighborEdgeEquiv N),Fintype.card_sigma]
  simp

end BipartiteEuler

/-- Cota de Euler para los modelos de menor bipartito simple del manuscrito,
a partir del cierre por menores y del resultado 10 sobre mapas faciales. -/
theorem bipartiteMinorEdgeBound_of_euler (closed : PlanarMinorClosure)
    (faces : Tutte.PlaneSubdivisionFaces) : BipartiteMinorEdgeBound := by
  intro X L R _ _ _ J N planar model size
  let H := bipartiteNeighbors N
  have coloring : H.Coloring Bool := SimpleGraph.Coloring.mk Sum.isRight (by
    rintro (i|j) (k|l) adj <;> simp_all [H,bipartiteNeighbors])
  have bound := BipartiteEuler.planar_edge_bound faces coloring (closed H J planar model.some)
    (by simpa only [Fintype.card_sum] using size)
  simpa only [H,BipartiteEuler.card_edges,Fintype.card_sum] using bound

end PlanarWL
