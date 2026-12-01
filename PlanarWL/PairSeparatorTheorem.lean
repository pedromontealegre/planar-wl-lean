import PlanarWL.PairDetection
import PlanarWL.ClosedWalkConnectivity

/-! Detección de pares separadores por el color estable de 2-WL.
Se transportan los momentos diagonales de la matriz del doble borrado. -/

namespace PlanarWL.PairDetection
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

theorem detects_separating_pair {a b : V} {c d : W} (pair : profile G a b = profile H c d)
    (sep : Separates G.graph a b) : Separates H.graph c d := by
  have cd : c ≠ d := (profile_diagonal pair).not.mp sep.1
  refine ⟨cd,fun pre => sep.2 ?_⟩
  let b' : Off a := ⟨b,sep.1.symm⟩
  let d' : Off c := ⟨d,cd.symm⟩
  obtain ⟨f,hf⟩ := match_witnesses pair
  have fa : f a = c := ((profile_diagonal (hf a).1).mp rfl).symm
  have fb : f b = d := (profile_diagonal (hf b).2).mp rfl
  let f₁ : Off a ≃ Off c := f.subtypeEquiv (fun x => by
    change x ≠ a ↔ f x ≠ c
    rw [← fa]
    exact f.injective.eq_iff.not.symm)
  have fd : f₁ b' = d' := Subtype.ext fb
  let e : Off b' ≃ Off d' := f₁.subtypeEquiv (fun x => by
    change x ≠ b' ↔ f₁ x ≠ d'
    rw [← fd]
    exact f₁.injective.eq_iff.not.symm)
  apply (residualIso G.graph a b').preconnected_iff.mp
  apply AdjacencySpectrum.preconnected_of_closed_walks _ _ e _ ((residualIso H.graph c d').preconnected_iff.mpr pre)
  intro n x
  exact closed_after_pair (G := G) (H := H) b' d' x (e x) pair (hf x.val.val).1 (hf x.val.val).2 n

/-- El conjunto de extremos de pares separadores es una unión de colores diagonales. -/
theorem separator_vertices_stable (G : Graph V) :
    PairGluing.MarkedTogether G G (separatorVertices G.graph) (separatorVertices G.graph) := by
  have forward {x u : V} (h : profile G x x = profile G u u) :
      x ∈ separatorVertices G.graph → u ∈ separatorVertices G.graph := by
    rintro ⟨y,sep⟩
    obtain ⟨f,hf⟩ := match_witnesses h
    exact ⟨f y,detects_separating_pair (hf y).1 sep⟩
  exact fun {_ _} h => ⟨forward h,forward h.symm⟩

end PlanarWL.PairDetection
