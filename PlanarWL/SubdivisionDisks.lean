import PlanarWL.PlaneFaceCycles
import PlanarWL.RingFacialSide
import PlanarWL.SkeletonRegions

/-! Discos de las caras de un esqueleto subdividido. El orden del contorno
alterna las esquinas y los intermedios, también en una lente de dos caminos. -/

namespace PlanarWL.Tutte

open scoped Classical
variable {B E : Type} {K : SimpleGraph (B ⊕ E)}

instance (f : SubdivisionBoundary K) : NeZero f.length := ⟨by have := f.two; omega⟩

private def SubdivisionBoundary.slot (f : SubdivisionBoundary K) : Bool × ZMod f.length ↪ B ⊕ E where
  toFun u := if u.1 then .inr (f.middle u.2) else .inl (f.corner u.2)
  inj' := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c <;> simp_all [f.corner.injective.eq_iff,f.middle.injective.eq_iff]

def SubdivisionBoundary.rim (f : SubdivisionBoundary K) : ZMod (f.length*2) ↪ B ⊕ E :=
  (Article.ringFaceSlots f.length).toEmbedding.trans f.slot

theorem SubdivisionBoundary.rim_corner (f : SubdivisionBoundary K) (i) :
    f.rim ((Article.ringFaceSlots _).symm (false,i)) = .inl (f.corner i) :=
  congrArg f.slot ((Article.ringFaceSlots _).apply_symm_apply (false,i))

theorem SubdivisionBoundary.rim_middle (f : SubdivisionBoundary K) (i) :
    f.rim ((Article.ringFaceSlots _).symm (true,i)) = .inr (f.middle i) :=
  congrArg f.slot ((Article.ringFaceSlots _).apply_symm_apply (true,i))

theorem SubdivisionBoundary.rim_range (f : SubdivisionBoundary K) (x : B ⊕ E) :
    x ∈ Set.range f.rim ↔ f.OnRim x := by
  have on (u : Bool × ZMod f.length) : f.OnRim (f.slot u) := by
    obtain ⟨b,i⟩ := u
    cases b <;> exact ⟨i,rfl⟩
  refine ⟨fun ⟨j,h⟩ => h ▸ on (Article.ringFaceSlots _ j),?_⟩
  have atSlot (u : Bool × ZMod f.length) : f.rim ((Article.ringFaceSlots _).symm u)=f.slot u :=
    congrArg f.slot ((Article.ringFaceSlots _).apply_symm_apply u)
  obtain b|e := x <;> rintro ⟨i,rfl⟩
  · exact ⟨_,atSlot (false,i)⟩
  · exact ⟨_,atSlot (true,i)⟩

theorem SubdivisionBoundary.rim_step (f : SubdivisionBoundary K) (j : ZMod (f.length*2)) :
    K.Adj (f.rim j) (f.rim (j+1)) := by
  have half (i : ZMod f.length) (last : Bool) :
      K.Adj (f.slot (false,Article.ringEndpoint i last)) (f.slot (true,i)) := by
    cases last
    · exact (f.incidences i).1.symm
    · exact (f.incidences i).2.symm
  change K.Adj (f.slot (Article.ringFaceSlots _ j)) (f.slot (Article.ringFaceSlots _ (j+1)))
  obtain ⟨i,last,h|h⟩ := Article.ringFaceSlots_step f.two j
  · rw [h.1,h.2]; exact half i last
  · rw [h.1,h.2]; exact (half i last).symm

variable {V : Type} [Fintype V] {G : Graph V} {p : V → ℝ × ℝ} {inc : B ⊕ E ↪ V}

/-- Se realiza cada cara del mapa como subgrafo de la aparición con todos
los vecinos de sus vértices interiores. Los clavos siguen exactamente el
orden de la cara y se incluyen todos los vértices del ambiente en su lado. -/
theorem SubdivisionFaceMap.disk {m : ℕ} (map : SubdivisionFaceMap K (p ∘ inc) m)
    (draw : DrawnSkeleton G.graph K p inc) (jordan : PolygonJordan) (fary : FaryWithChosenFace)
    (F : Set V) (support : F=Set.range inc) (i : Fin m) :
    ∃ (d : PlanePatch G F) (slots : ZMod ((map.face i).length*2) ≃ ZMod d.length),
      (∀ j, (d.pin (slots j)).val=inc ((map.face i).rim j)) ∧
      (∀ j, slots (j+1)=slots j+1) ∧
      ∀ x, x ∈ d.vertices ↔ x ∈ Set.range ((map.face i).rim.trans inc) ∨ p x ∈ map.region i := by
  let f := map.face i
  let pin := f.rim.trans inc
  have size : 3 ≤ f.length*2 := by have := f.two; omega
  have edge (j) : G.graph.Adj (pin j) (pin (j+1)) := draw.edges (f.rim_step j)
  obtain ⟨z,_,actual,side⟩ := map.side i size f.rim f.rim_step f.rim_range
  have free (v) (hv : v ∈ F) : p v ∉ connectedComponentIn (boundaryTrace p pin)ᶜ z := by
    change p v ∉ connectedComponentIn (boundaryTrace (p ∘ inc) f.rim)ᶜ z
    rw [← side,actual]
    obtain ⟨u,rfl⟩ := support ▸ hv
    exact fun h => connectedComponentIn_subset _ _ h (Or.inl ⟨u,rfl⟩)
  have pins : Set.range pin ⊆ F := by
    rintro _ ⟨j,rfl⟩
    exact support ▸ ⟨_,rfl⟩
  let d := patchOfSide jordan fary draw.draw size pin edge F pins z free
  refine ⟨d,Equiv.refl _,fun _ => rfl,fun _ => rfl,?_⟩
  intro x
  change (x ∈ Set.range pin ∨ p x ∈ connectedComponentIn (boundaryTrace (p ∘ inc) f.rim)ᶜ z) ↔ _
  rw [←side]

end PlanarWL.Tutte
