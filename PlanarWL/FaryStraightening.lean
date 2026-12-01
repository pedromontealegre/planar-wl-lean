import PlanarWL.FaryChosenFace

/-! Transporte de un dibujo cuando la imagen completa de cada arista es
el segmento entre las imágenes de sus extremos. La inyectividad en la
traza basta para transportar los interiores relativos y sus incidencias. -/

namespace PlanarWL.Tutte.Fary

open Set
open PolygonSeparation (Plane)

variable {X : Type*} {J : SimpleGraph X} {p : X → Plane} {f : Plane → Plane}

private theorem vertex_mem_trace (v : X) : p v ∈ drawingTrace J p := Or.inl ⟨v,rfl⟩

private theorem edge_subset_trace {u v : X} (e : J.Adj u v) :
    segment ℝ (p u) (p v) ⊆ drawingTrace J p := fun _ h => Or.inr ⟨u,v,e,h⟩

private theorem image_open_edge (draw : Drawing J p) (inj : InjOn f (drawingTrace J p))
    {u v : X} (e : J.Adj u v)
    (edge : f '' segment ℝ (p u) (p v) = segment ℝ (f (p u)) (f (p v))) :
    f '' openSegment ℝ (p u) (p v) = openSegment ℝ (f (p u)) (f (p v)) := by
  have distinct : f (p u) ≠ f (p v) := fun h =>
    e.ne (draw.1 (inj (vertex_mem_trace _) (vertex_mem_trace _) h))
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have closed := openSegment_subset_segment ℝ _ _ hw
    have onTrace := edge_subset_trace e closed
    apply mem_openSegment_of_ne_left_right _ _ (edge ▸ mem_image_of_mem _ closed)
    · exact fun h => no_vertex_in_edge draw e u (inj (vertex_mem_trace _) onTrace h ▸ hw)
    · exact fun h => no_vertex_in_edge draw e v (inj (vertex_mem_trace _) onTrace h ▸ hw)
  · intro hz
    obtain ⟨w,hw,rfl⟩ := edge.symm ▸ openSegment_subset_segment ℝ _ _ hz
    refine ⟨w,mem_openSegment_of_ne_left_right ?_ ?_ hw,rfl⟩
    · rintro rfl
      exact distinct (left_mem_openSegment_iff.mp hz)
    · rintro rfl
      exact distinct (right_mem_openSegment_iff.mp hz)

/-- Las tres condiciones de un dibujo rectilíneo se transportan por un mapa
inyectivo en la traza que lleva cada arista sobre su nueva cuerda. -/
theorem drawing_of_edge_images (draw : Drawing J p) (inj : InjOn f (drawingTrace J p))
    (edges : ∀ u v, J.Adj u v → f '' segment ℝ (p u) (p v) = segment ℝ (f (p u)) (f (p v))) :
    Drawing J (f ∘ p) := by
  have opens {u v} (e : J.Adj u v) := image_open_edge draw inj e (edges u v e)
  refine ⟨fun u v h => draw.1 (inj (vertex_mem_trace _) (vertex_mem_trace _) h),?_,?_⟩
  · intro u v x e _ _ h
    obtain ⟨w,hw,eq⟩ := (opens e).symm ▸ h
    have same := inj (edge_subset_trace e (openSegment_subset_segment ℝ _ _ hw)) (vertex_mem_trace x) eq
    exact no_vertex_in_edge draw e x (same ▸ hw)
  · intro u v x y e d diff rev
    change Disjoint (openSegment ℝ (f (p u)) (f (p v))) (openSegment ℝ (f (p x)) (f (p y)))
    rw [←opens e,←opens d,disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    have same := inj (edge_subset_trace d (openSegment_subset_segment ℝ _ _ ht))
      (edge_subset_trace e (openSegment_subset_segment ℝ _ _ hs)) eq
    exact disjoint_left.mp (draw.2.2 u v x y e d diff rev) hs (same ▸ ht)

theorem image_drawingTrace
    (edges : ∀ u v, J.Adj u v → f '' segment ℝ (p u) (p v) = segment ℝ (f (p u)) (f (p v))) :
    f '' drawingTrace J p = drawingTrace J (f ∘ p) := by
  ext z
  constructor
  · rintro ⟨w,⟨x,rfl⟩ | ⟨u,v,e,hw⟩,rfl⟩
    · exact vertex_mem_trace _
    · exact edge_subset_trace e (edges u v e ▸ mem_image_of_mem _ hw)
  · rintro (⟨x,rfl⟩ | ⟨u,v,e,hz⟩)
    · exact mem_image_of_mem _ (vertex_mem_trace x)
    · obtain ⟨w,hw,rfl⟩ := (edges u v e).symm ▸ hz
      exact mem_image_of_mem _ (edge_subset_trace e hw)

variable {X : Type} {J : SimpleGraph X} {p : X → Plane}
    {n : ℕ} {c : ZMod n → X}

/-- Si cada imagen de arista es un solo segmento con los extremos
prescritos, el exterior poligonal entrega exactamente `OuterCycle`. -/
theorem PolygonalExterior.outerCycle {f : Plane → Plane} (h : PolygonalExterior J c p f)
    (draw : Drawing J p) (steps : ∀ i, J.Adj (c i) (c (i+1)))
    (edges : ∀ u v, J.Adj u v → f '' segment ℝ (p u) (p v) = segment ℝ (f (p u)) (f (p v))) :
    OuterCycle J c := by
  obtain ⟨z,off,unbounded,face⟩ := h.exterior
  rw [image_drawingTrace edges] at off unbounded face
  refine ⟨f ∘ p,z,drawing_of_edge_images draw h.injOn edges,off,unbounded,face.trans ?_⟩
  simp only [boundaryTrace,image_iUnion,edges _ _ (steps _),Function.comp_apply]

end PlanarWL.Tutte.Fary
