import PlanarWL.FarySegments

/-! Elección de la cara exterior y reducción al enderezamiento de un mapa
poligonal. Las aristas del grafo de entrada están parametrizadas por sus
segmentos. El cambio de polo es continuo e inyectivo en la traza completa. -/

namespace PlanarWL.Tutte.Fary

open Set Metric
open PolygonSeparation (Plane)

variable {X : Type} [Fintype X] {n : ℕ} [NeZero n]

/-- Mapa poligonal con la cara elegida en el exterior. La propiedad
`pieces` acota el número de tramos por arista. -/
structure PolygonalExterior (J : SimpleGraph X) (c : ZMod n → X) (p : X → Plane) (f : Plane → Plane) : Prop where
  continuousOn : ContinuousOn f (drawingTrace J p)
  injOn : InjOn f (drawingTrace J p)
  pieces : ∀ u v, J.Adj u v → ∃ parts : Fin 4 → Set Plane,
    f '' segment ℝ (p u) (p v) = ⋃ i, parts i ∧
    ∀ i, parts i = ∅ ∨ ∃ x y, parts i = segment ℝ x y
  exterior : ∃ z ∉ f '' drawingTrace J p,
    ¬ Bornology.IsBounded (connectedComponentIn (f '' drawingTrace J p)ᶜ z) ∧
    frontier (connectedComponentIn (f '' drawingTrace J p)ᶜ z) = f '' boundaryTrace p c

omit [NeZero n] in
/-- Cambio de cara tanto para una región acotada como para una ya exterior. -/
theorem exists_polygonalExterior (J : SimpleGraph X) (c : ZMod n → X) (p : X → Plane)
    {a : Plane} (outside : a ∉ drawingTrace J p)
    (front : frontier (connectedComponentIn (drawingTrace J p)ᶜ a) = boundaryTrace p c) :
    ∃ f : Plane → Plane, PolygonalExterior J c p f := by
  let T := drawingTrace J p
  let R := connectedComponentIn Tᶜ a
  by_cases bound : Bornology.IsBounded R
  · have op : IsOpen R := (trace_closed J p).isOpen_compl.connectedComponentIn
    have conn : IsPreconnected R := isPreconnected_connectedComponentIn
    obtain ⟨s,hs,inside⟩ := Metric.isOpen_iff.mp op a (mem_connectedComponentIn outside)
    let r := s/2
    have rp : 0 < r := half_pos hs
    have rs : r < s := half_lt_self hs
    have off : R ⊆ Tᶜ := connectedComponentIn_subset _ _
    have faceIn : frontier R ⊆ T := by
      intro z h
      by_contra ht
      obtain ⟨w,hw,hR⟩ := mem_closure_iff.mp h.1
        _ ((trace_closed J p).isOpen_compl.connectedComponentIn) (mem_connectedComponentIn ht)
      have same := (connectedComponentIn_eq hR).trans (connectedComponentIn_eq hw).symm
      have zR : z ∈ R := by change z ∈ connectedComponentIn Tᶜ a; rw [same]; exact mem_connectedComponentIn ht
      exact h.2 (op.interior_eq.symm ▸ zR)
    obtain ⟨z,hz,unbounded,face⟩ := bounded_face_image rp rs inside op conn bound off faceIn
    let e := poleChart a rp
    have far : T ⊆ e.source := fun x hx near => off (inside (lt_of_le_of_lt near rs)) hx
    refine ⟨poleMap a r,⟨e.continuousOn.mono far,e.injOn.mono far,?_,z,hz,unbounded,?_⟩⟩
    · intro u v edge
      exact pole_image_polygonal rp (fun x hx => far (Or.inr ⟨u,v,edge,hx⟩))
    · rw [←front]; exact face
  · refine ⟨id,⟨continuous_id.continuousOn,Function.injective_id.injOn,?_,?_⟩⟩
    · intro u v _
      refine ⟨fun _ => segment ℝ (p u) (p v),by rw [image_id]; exact (iUnion_const (ι := Fin 4) _).symm,fun _ => Or.inr ⟨_,_,rfl⟩⟩
    · simpa only [image_id] using (show ∃ z ∉ T, ¬ Bornology.IsBounded (connectedComponentIn Tᶜ z) ∧
        frontier (connectedComponentIn Tᶜ z) = boundaryTrace p c from ⟨a,outside,bound,front⟩)

end PlanarWL.Tutte.Fary
