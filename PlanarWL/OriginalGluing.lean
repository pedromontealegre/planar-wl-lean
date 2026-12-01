import PlanarWL.OriginalFaces
import PlanarWL.PolyhedralSupport

/-! Dibujo armónico de los nueve núcleos sin subdividir. Se aplica Tutte
en las caras de su encaje. En una coincidencia entre caras los pesos
solo pueden apoyarse en los dos extremos de una arista común. -/

namespace PlanarWL.Article

open Core Tutte
open scoped Classical
variable {s : Solid} {V : Type} [Fintype V] {G : Graph V}
local notation "K" => subdivision s.graph 0

theorem original_marks (o : Occurrence G K) : markedSet G o.marks.skeleton=Set.range o.corners := by
  rw [o.subdivision_support (polyhedral_marks s 0 o)]
  apply Set.Subset.antisymm
  · rintro _ ⟨i|⟨_,l⟩,rfl⟩
    · exact ⟨i,rfl⟩
    · exact Fin.elim0 l
  · rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩

theorem original_skeleton (o : Occurrence G K) {p : V → FacePlane} (draw : Drawing G.graph p) :
    DrawnSkeleton G.graph s.graph p o.corners := by
  refine ⟨draw,fun {x y} edge => ?_⟩
  exact (o.iso.map_rel_iff.mpr (show (K).Adj (.inl x) (.inl y) from ⟨rfl,edge⟩)).1

def OriginalContains (o : Occurrence G K) {p : V → FacePlane} {m : ℕ}
    (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m) (i : Fin m) (x : V) : Prop :=
  x ∈ Set.range ((map.face i).corner.trans o.corners) ∨ p x ∈ map.region i

theorem covers_original (o : Occurrence G K) {p : V → FacePlane} (draw : Drawing G.graph p) {m : ℕ}
    (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m) (x : V) :
    ∃ i, OriginalContains o map i x ∧ o.SupportedOver (Set.range (map.face i).corner) x := by
  let F := markedSet G o.marks.skeleton
  have mark : F=Set.range o.corners := original_marks o
  have sub := original_skeleton o draw
  by_cases on : x ∈ F
  · obtain ⟨a,rfl⟩ := mark ▸ on
    obtain ⟨i,j,rfl⟩ := map.atVertex a
    refine ⟨i,Or.inl ⟨j,rfl⟩,?_⟩
    intro u pos
    have eq : u=o.corners ((map.face i).corner j) := by
      by_contra bad
      rw [boundaryWeights,hitLimit_boundary_value G _ _ _ (Or.inl on)] at pos
      simp [indicator,Ne.symm bad] at pos
    exact eq ▸ ⟨.inl _,⟨j,rfl⟩,rfl⟩
  · obtain ⟨i,region⟩ := map.complete (p x) (sub.off (by rw [←mark]; exact on))
    refine ⟨i,Or.inr (region ▸ mem_connectedComponentIn (sub.off (by rw [←mark]; exact on))),?_⟩
    intro u pos
    let v : {w // w ∉ F} := ⟨x,on⟩
    have hit := (hit_pos_iff_patch_contact G v u).mp pos
    obtain ⟨c,rfl⟩ := mark ▸ patch_contacts_subset v hit
    have front := sub.contact_of_range mark v hit
    change p (o.corners c) ∈ frontier (connectedComponentIn _ (p x)) at front
    rw [region] at front
    exact ⟨.inl c,(map.boundary i _).mp front,rfl⟩

theorem original_face_injective (o : Occurrence G K) {p : V → FacePlane} (draw : Drawing G.graph p)
    (three : ThreeConnected G.graph) (jordan : PolygonJordan) (fary : FaryWithChosenFace) (tutte : ConvexBarycentricEmbedding)
    {m : ℕ} (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m) (i : Fin m) :
    Set.InjOn (s.cloud G o.corners o.marks false 0) (OriginalContains o map i) := by
  let f := map.face i
  let F := markedSet G o.marks.skeleton
  let c := f.corner.trans o.corners
  have mark : F=Set.range o.corners := original_marks o
  have edge j : G.graph.Adj (c j) (c (j+1)) := (original_skeleton o draw).edges (f.step j)
  have pins : Set.range c ⊆ F := by
    rintro _ ⟨j,rfl⟩; exact mark ▸ ⟨_,rfl⟩
  obtain ⟨z,off,actual,side⟩ := map.side i
  have free (v) (on : v ∈ F) : p v ∉ connectedComponentIn (boundaryTrace p c)ᶜ z := by
    change p v ∉ connectedComponentIn (boundaryTrace (p ∘ o.corners) f.corner)ᶜ z
    rw [←side,actual]
    obtain ⟨b,rfl⟩ := mark ▸ on
    exact fun h => connectedComponentIn_subset _ _ h (Or.inl ⟨b,rfl⟩)
  let d := patchOfSide jordan fary draw f.size c edge F pins z free
  have within {x} (hx : OriginalContains o map i x) : x ∈ d.vertices := by
    change x ∈ Set.range c ∨ p x ∈ connectedComponentIn (boundaryTrace (p ∘ o.corners) f.corner)ᶜ z
    rw [←side]; exact hx
  obtain ⟨R,strict⟩ := original_projection f (map.exposed i)
  let plane (u) := R (o.initialPins u)
  have rim : StrictConvexRim (fun j => plane (d.pin j)) := by
    change StrictConvexRim (fun j => R (o.initialPins (o.corners (f.corner j))))
    simpa only [initial_corner] using strict
  have drawn := d.drawing tutte three plane rim
  let cloud := s.cloud G o.corners o.marks false 0
  have placed (x) : R (coordinateMatrix cloud x)=harmonicPlacement G F plane x := by
    rw [initial_cloud_placement]; simp [harmonicPlacement,plane,F]
  intro x hx y hy same
  have eq := congrArg R (show coordinateMatrix cloud x=coordinateMatrix cloud y from congrArg (fun v : Point3 => ![v.1,v.2.1,v.2.2]) same)
  rw [placed,placed] at eq
  exact congrArg Subtype.val (drawn.1 (a₁:=⟨x,within hx⟩) (a₂:=⟨y,within hy⟩) eq)

private theorem original_edge_separates (o : Occurrence G K) (three : ThreeConnected G.graph) {x y : V}
    (ne : x≠y) (rows : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton))) (support : o.CommonEdgeSupport x y) :
    s.cloud G o.corners o.marks false 0 x≠s.cloud G o.corners o.marks false 0 y := by
  obtain ⟨e,hit⟩ := support
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
  let pin : Fin 2 → V := ![o.corners a,o.corners b]
  let P := coordinateMatrix (s.cloud G o.corners o.marks false 0)
  have atCorner (j) : P (o.corners j)=s.vertexMatrix j := by
    funext c; fin_cases c <;> simp [P,coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]
  have diff : P (pin 1)≠P (pin 0) := by
    change P (o.corners b)≠P (o.corners a)
    rw [atCorner,atCorner]
    obtain ⟨w,h⟩ := s.polytopeModel.vertices a
    have less := h b edge.ne.symm
    change dotProduct (s.vertexMatrix b) w<dotProduct (s.vertexMatrix a) w at less
    intro same; rw [same] at less; exact lt_irrefl _ less
  have aff : AffineIndependent ℝ (fun j => P (pin j)) := by
    letI : Subsingleton {j : Fin 2 // j≠0} := ⟨by decide⟩
    apply (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mpr
    apply (linearIndependent_subsingleton_index_iff _).mpr
    rintro ⟨j,hj⟩
    fin_cases j
    · exact (hj rfl).elim
    · exact sub_ne_zero.mpr diff
  have inF (j) : o.corners j ∈ markedSet G o.marks.skeleton := original_marks o ▸ ⟨j,rfl⟩
  apply separates_at_pins o false 0 pin (fun j => by fin_cases j <;> exact inF _) aff three rows ne
  intro u pos
  obtain ⟨j|⟨_,l⟩,on,rfl⟩ := hit u pos
  · change j ∈ e.val at on
    rw [ends,Sym2.mem_iff] at on
    rcases on with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · exact Fin.elim0 l

theorem original_cloud_injective (o : Occurrence G K) (whitney : WhitneyOriginalFaces) (jordan : PolygonJordan)
    (fary : FaryWithChosenFace) (tutte : BarycentricEmbedding) (convex : ConvexBarycentricEmbedding) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (excluded : ¬ HasK33ContactModel G.graph) :
    Function.Injective (s.cloud G o.corners o.marks false 0) := by
  obtain ⟨p,draw⟩ := planar
  have sub := original_skeleton o draw
  have embed : Drawing s.graph (p ∘ o.corners) := restrict_drawing o.corners (fun h => sub.edges h) draw
  obtain ⟨m,⟨map⟩⟩ := whitney s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges _ embed
  let F := markedSet G o.marks.skeleton
  have mark : F=Set.range o.corners := original_marks o
  have member (a) : o.corners a ∈ F := mark ▸ ⟨a,rfl⟩
  have rows : Function.Injective (boundaryWeights G F) := by
    apply boundaryWeights_injective three excluded
    · intro v
      obtain ⟨i,_,supports⟩ := covers_original o draw map v.val
      obtain ⟨a,off⟩ := facet_misses_corner (map.exposed i)
      refine ⟨o.corners a,member a,fun hit => off (o.corner_over (supports _ ?_))⟩
      exact (hit_pos_iff_patch_contact G v _).mpr hit
    · obtain ⟨i,_⟩ := map.atVertex 0
      let f := map.face i
      apply patch_drawings_of_cycle jordan fary (regularDiskTutte_of_barycentric tutte) ⟨p,draw⟩ three (f.corner.trans o.corners) f.size
        (fun j => sub.edges (f.step j))
      rintro _ ⟨j,rfl⟩; exact member _
  intro x y same
  by_contra ne
  obtain ⟨i,hx,hitX⟩ := covers_original o draw map x
  obtain ⟨j,hy,hitY⟩ := covers_original o draw map y
  by_cases eq : i=j
  · subst j
    exact ne (original_face_injective o draw three jordan fary convex map i hx hy same)
  obtain ⟨first⟩ := facet_cornerSupport (map.exposed i)
  obtain ⟨last⟩ := facet_cornerSupport (map.exposed j)
  have alsoX := o.equal_support_face three false last same.symm hitY
  have alsoY := o.equal_support_face three false first same hitX
  obtain ⟨e,edge⟩ := edge_of_intersection s first last (map.intersections i j eq)
  apply original_edge_separates o three ne rows _ same
  refine ⟨e,fun u pos => pinsOver_inter o _ _ e edge ?_⟩
  exact pos.elim (fun h => ⟨hitX u h,alsoX u h⟩) (fun h => ⟨alsoY u h,hitY u h⟩)

end PlanarWL.Article
