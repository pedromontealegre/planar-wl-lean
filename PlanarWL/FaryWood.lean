import PlanarWL.FaryWoodPlaneSphere
import PlanarWL.FaryWoodPlaneDisk

/-! Teorema de Fáry–Wagner con una cara exterior prescrita. La
ampliación del dibujo hasta un mapa esférico, la cadena del disco y la
inducción de Wood se aplican al mismo ciclo del grafo original. -/

namespace PlanarWL.Tutte

open Set Fary Fary.Wood Fary.Wood.TriangleFaces
open PolygonSeparation (Plane)
noncomputable section

/-- Todo ciclo simple que delimita una cara de un dibujo finito por
segmentos puede delimitar la cara exterior de un dibujo por segmentos
del mismo grafo. -/
theorem faryWithChosenFace : FaryWithChosenFace := by
  apply fary_of_framed_triangulation
  intro X _ n _ J c size rim q y _ off border f H full gp sub edges inner
  let a : X ⊕ Fin 3 := .inr 0
  let b : X ⊕ Fin 3 := .inr 1
  let d : X ⊕ Fin 3 := .inr 2
  let p := Sum.elim q f
  let inc := Function.Embedding.inl (α:=X) (β:=Fin 3)
  have pos : 0<orient (p a) (p b) (p d) := inside_area (inner (c 0))
  let T := framedFaces full gp pos edges inner
  have bounded (x z t : X ⊕ Fin 3) (h : EmptyFace H p x z t) : T.Face x z t := Or.inl h
  have outer : T.Face b a d := Or.inr FrameOutside.first
  have links := connected_links_of_empty_faces full gp T bounded
  have sphere := spherical_of_empty_faces full gp T bounded
  have connected := maximal_preconnected full gp
  have oriented : T.Oriented a b p := by
    intro i j k face
    have neg : orient (p b) (p a) (p d)<0 := by rw [orient_swap]; exact neg_neg_of_pos pos
    constructor
    · intro ext
      have orb := (T.outer_orbit outer (t:=(i,j,k)) face).mp ext
      have sign : ∀ t : Triple (X ⊕ Fin 3), cycled (b,a,d) t → orient (p t.1) (p t.2.1) (p t.2.2)<0 := by
        rintro t (rfl|rfl|rfl)
        · exact neg
        · exact orient_cycle .. ▸ neg
        · exact orient_cycle _ _ _ ▸ orient_cycle _ _ _ ▸ neg
      exact sign _ orb
    · intro keep
      rcases face with h|outside
      · exact h.2.2.2.1
      · apply False.elim; apply keep
        cases outside <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr (Or.inl ⟨rfl,rfl⟩) | exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨e,area,ys⟩ := regular_shear full.1.1
  let P := e ∘ p
  have mark : T.Oriented a b P := fun i j k face => area (p i) (p j) (p k) ▸ oriented i j k face
  let chart := e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  obtain ⟨newOff,newBorder⟩ := chosen_face_coordinates chart off border
  have aux (x : X) : inc x≠a ∧ inc x≠b ∧ inc x≠d := ⟨Sum.inl_ne_inr,Sum.inl_ne_inr,Sum.inl_ne_inr⟩
  obtain ⟨r,s,rs,disk⟩ := extract_plane_disk T sphere connected (p:=P) (draw_affine full.1 e.toLinearEquiv.toAffineEquiv)
    ys outer mark inc aux sub c size rim (chart y) newOff newBorder
  exact ⟨_,inferInstance,H,T,inc,r,s,links,sphere,connected,rs,disk⟩

end
end PlanarWL.Tutte
