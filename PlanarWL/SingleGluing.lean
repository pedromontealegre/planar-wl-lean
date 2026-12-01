import PlanarWL.SingleSubdivisionMap
import PlanarWL.PolyhedralSupport
import PlanarWL.SimpleStabilizers

/-! Inyectividad global del dibujo de una subdivisión simple. En dos
caras distintas con una coincidencia inicial, ambas filas están apoyadas
en los tres clavos independientes de una arista común. -/

namespace PlanarWL.Article

open Core Tutte Filter
open scoped Classical Topology
variable {s : Solid} {V : Type} [Fintype V] {G : Graph V}
local notation "K" => subdivision s.graph 1

theorem single_exposed {q} (draw : Drawing K q) {m : ℕ} (map : SubdivisionFaceMap K q m)
    (whitney : WhitneyPolyhedralFaces) (i : Fin m) :
    ExposedCorners s.vertexMatrix (Set.range (map.face i).corner) := by
  let f := map.face i
  obtain ⟨z,off,trace,side⟩ := map.side i (by have := f.two; omega : 3≤f.length*2) f.rim f.rim_step f.rim_range
  exact whitney s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges
    q draw f (single_face_long f) z off (trace.symm.trans side)

private theorem single_common_edge {q} (draw : Drawing K q) {m : ℕ} (map : SubdivisionFaceMap K q m)
    (whitney : WhitneyPolyhedralFaces) (intersections : WhitneyFaceIntersections) {i j : Fin m} (ne : i≠j) :
    ∃ e : s.graph.edgeSet, ∀ v, v ∈ Set.range (map.face i).corner → v ∈ Set.range (map.face j).corner → v ∈ e.val := by
  have anchor (l : Fin m) : ∃ z ∉ drawingTrace K q, map.region l=connectedComponentIn (drawingTrace K q)ᶜ z := by
    let f := map.face l
    obtain ⟨z,off,region,_⟩ := map.side l (by have := f.two; omega : 3≤f.length*2) f.rim f.rim_step f.rim_range
    exact ⟨z,off,region⟩
  obtain ⟨x,hx,atX⟩ := anchor i
  obtain ⟨y,hy,atY⟩ := anchor j
  have diff := map.region_injective.ne ne
  rw [atX,atY] at diff
  obtain ⟨first⟩ := facet_cornerSupport (single_exposed draw map whitney i)
  obtain ⟨last⟩ := facet_cornerSupport (single_exposed draw map whitney j)
  apply edge_of_intersection s first last
  intro a b ab ha hb v hv
  have shared c (hc : c ∈ Set.range (map.face i).corner ∩ Set.range (map.face j).corner) :
      q (.inl c) ∈ frontier (connectedComponentIn (drawingTrace K q)ᶜ x) ∩ frontier (connectedComponentIn (drawingTrace K q)ᶜ y) := by
    rw [←atX,←atY]
    exact ⟨(map.boundary i _).mpr hc.1,(map.boundary j _).mpr hc.2⟩
  exact intersections s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges q draw
    x hx y hy diff a b ab (shared a ha) (shared b hb) v (shared v hv)

private theorem simple_separates_on_edge (o : Occurrence G K) (three : ThreeConnected G.graph) {x y : V}
    (ne : x≠y) (rows : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton))) (support : o.CommonEdgeSupport x y) :
    s.cloud G o.corners o.marks false 1 x ≠ s.cloud G o.corners o.marks false 1 y := by
  obtain ⟨e,hit⟩ := support
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  let pin : Fin 3 → V := ![o.corners a,o.corners b,o.midVertex (e,0)]
  have on z : o.vertex z ∈ markedSet G o.marks.skeleton := by rw [o.subdivision_support (polyhedral_marks s 1 o)]; exact ⟨z,rfl⟩
  apply separates_at_pins o false 1 pin (fun j => by fin_cases j <;> exact on _) _ three rows ne
  · intro u pos
    obtain ⟨v|⟨w,j⟩,hw,rfl⟩ := hit u pos
    · change v ∈ e.val at hw
      rw [ends,Sym2.mem_iff] at hw
      rcases hw with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · change w=e at hw
      subst w; fin_cases j; exact ⟨2,rfl⟩
  · let P := coordinateMatrix (s.cloud G o.corners o.marks false 1)
    have eq : (fun j => P (pin j))=(![P (o.corners a),P (o.corners b),P (o.midVertex (e,0))] : Fin 3 → Lens.Vec) := by
      funext j; fin_cases j <;> rfl
    exact eq ▸ o.simple_edge_independent (by norm_num : (0:ℝ)<1) (e,0) ends

theorem single_cloud_injective (o : Occurrence G K) (allowed : admissible s 1) (faces : PlaneSubdivisionFaces)
    (jordan : PolygonJordan) (fary : FaryWithChosenFace) (tutte : BarycentricEmbedding) (convex : ConvexBarycentricEmbedding)
    (whitney : WhitneyPolyhedralFaces) (intersections : WhitneyFaceIntersections) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (excluded : ¬ HasK33ContactModel G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (s.cloud G o.corners o.marks false t) := by
  obtain ⟨p,draw⟩ := planar
  obtain ⟨m,⟨map⟩⟩ := single_face_map o faces draw
  have sub : Drawing K (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  let C (i : Fin m) := Set.range (map.face i).corner
  let F := markedSet G o.marks.skeleton
  have mark : F=Set.range o.vertex := o.subdivision_support (polyhedral_marks s 1 o)
  have member z : o.vertex z ∈ F := mark ▸ ⟨z,rfl⟩
  have rows : Function.Injective (boundaryWeights G F) := by
    apply boundaryWeights_injective three excluded
    · intro x
      obtain ⟨i,_,supports⟩ := covers_by_faces o (by decide) draw map x.val
      obtain ⟨a,off⟩ := facet_misses_corner (single_exposed sub map whitney i)
      refine ⟨o.corners a,member (.inl a),fun hit => off (o.corner_over (supports _ ?_))⟩
      exact (hit_pos_iff_patch_contact G x _).mpr hit
    · obtain ⟨i,_,_⟩ := covers_by_faces o (by decide) draw map (o.corners 0)
      let f := map.face i
      apply patch_drawings_of_cycle jordan fary (regularDiskTutte_of_barycentric tutte) ⟨p,draw⟩ three (f.rim.trans o.vertex)
        (by have := f.two; omega : 3≤f.length*2) (fun j => (o.iso.map_rel_iff.mpr (f.rim_step j)).1)
      rintro _ ⟨j,rfl⟩
      exact member _
  apply (s.cloud_injective_near G o.corners o.marks false).mp
  intro x y ne
  by_cases same : s.cloud G o.corners o.marks false 0 x=s.cloud G o.corners o.marks false 0 y
  swap
  · exact ⟨0,same⟩
  obtain ⟨i,hx,hitX⟩ := covers_by_faces o (by decide) draw map x
  obtain ⟨j,hy,hitY⟩ := covers_by_faces o (by decide) draw map y
  by_cases eq : i=j
  · subst j
    exact (separates_in_large_patch o allowed (by decide) three jordan fary convex whitney ne
      ⟨p,draw,m,map,i,single_face_long _,hx,hy⟩).exists
  obtain ⟨first⟩ := facet_cornerSupport (single_exposed sub map whitney i)
  obtain ⟨last⟩ := facet_cornerSupport (single_exposed sub map whitney j)
  have alsoX := o.equal_support_face three false last same.symm hitY
  have alsoY := o.equal_support_face three false first same hitX
  obtain ⟨e,edge⟩ := single_common_edge sub map whitney intersections eq
  refine ⟨1,simple_separates_on_edge o three ne rows ⟨e,?_⟩⟩
  intro u pos
  apply pinsOver_inter o _ _ e edge
  exact pos.elim (fun h => ⟨hitX u h,alsoX u h⟩) (fun h => ⟨alsoY u h,hitY u h⟩)

end PlanarWL.Article
