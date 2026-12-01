import PlanarWL.PolytopeSubdivisionFaces

/-! Correspondencia de Whitney para el dibujo subdividido del artículo.
Las dos facetas por una arista ya ocupan los dos lados de cada semiarista.
Por ello la región elegida tiene exactamente las esquinas de una de ellas. -/

namespace PlanarWL.Article

open Set Matrix Tutte Polytope PolygonSeparation
open scoped Classical
noncomputable section

private theorem three_corners {B : Type} [Fintype B] {C : Set B} {a b : B}
    (ab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) (third : ∃ k ∈ C, k ≠ a ∧ k ≠ b) :
    3 ≤ Fintype.card C := by
  obtain ⟨k,hk,ka,kb⟩ := third
  exact Fintype.two_lt_card_iff.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,⟨k,hk⟩,fun e => ab (congrArg Subtype.val e),
    fun e => ka (congrArg Subtype.val e.symm),fun e => kb (congrArg Subtype.val e.symm)⟩

private theorem one_of_two_sides {F : Set Plane} {x z l r : Plane} (on : x ∈ F) (flat : FlatAt F x)
    (hz : x ∈ frontier (connectedComponentIn Fᶜ z)) (hl : x ∈ frontier (connectedComponentIn Fᶜ l))
    (hr : x ∈ frontier (connectedComponentIn Fᶜ r)) (ne : connectedComponentIn Fᶜ l ≠ connectedComponentIn Fᶜ r) :
    connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ l ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ r := by
  obtain ⟨_,_,_,_,_,_,options,_⟩ := incident_components_of_flat on flat
  rcases options z hz with h|h <;> rcases options l hl with a|a <;> rcases options r hr with b|b <;>
    first | exact Or.inl (h.trans a.symm) | exact Or.inr (h.trans b.symm) | exact (ne (a.trans b.symm)).elim

/-- Región del dibujo elegida para la faceta expuesta por `F`. La elección
depende del politopo y del dibujo y sirve para comparar aristas diferentes. -/
def Polytope.Support.drawingRegion {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}
    (F : Support X) (P : Skeleton J X) (large : 3 ≤ Fintype.card F.corners)
    {q : Node J → Plane} (draw : Drawing (subdivision J 1) q) : Set Plane :=
  connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ (F.drawing_face P large draw).choose

theorem Polytope.Support.corner_on_drawingRegion {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}
    (F : Support X) (P : Skeleton J X) (large : 3 ≤ Fintype.card F.corners)
    {q : Node J → Plane} (draw : Drawing (subdivision J 1) q) (v : B) :
    q (.inl v) ∈ frontier (F.drawingRegion P large draw) ↔ v ∈ F.corners :=
  (F.drawing_face P large draw).choose_spec.2.1 v

/-- Una región que toca el interior de una semiarista es la región de
una de las dos facetas incidentes en la arista del politopo. -/
theorem Polytope.Skeleton.region_at_halfedge {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}
    (P : Skeleton J X) (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) {q : Node J → Plane}
    (draw : Drawing (subdivision J 1) q) {a b : B} (ab : J.Adj a b) {x z : Plane}
    (inside : x ∈ openSegment ℝ (q (.inr (edgeMark ab))) (q (.inl a)))
    (touch : x ∈ frontier (connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z)) :
    ∃ (F : Support X) (large : 3 ≤ Fintype.card F.corners),
      connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z = F.drawingRegion P large draw := by
  have half : (subdivision J 1).Adj (.inr (edgeMark ab)) (.inl a) := Sym2.mem_mk_left ..
  have segmentHit := openSegment_subset_segment ℝ _ _ inside
  have on : x ∈ drawingTrace (subdivision J 1) q := Or.inr ⟨_,_,half,segmentHit⟩
  obtain ⟨F,H,fa,fb,ha,hb,thirdF,thirdH,distinct⟩ := P.incident_supports origin ab
  have sf := three_corners ab.ne fa fb thirdF
  have sh := three_corners ab.ne ha hb thirdH
  have different : F.drawingRegion P sf draw ≠ H.drawingRegion P sh draw := by
    intro same
    apply distinct
    ext v
    rw [← F.corner_on_drawingRegion P sf draw,← H.corner_on_drawingRegion P sh draw,same]
  have left := (F.drawing_face P sf draw).choose_spec.2.2 ab fa fb segmentHit
  have right := (H.drawing_face P sh draw).choose_spec.2.2 ab ha hb segmentHit
  rcases one_of_two_sides on (flat_edge draw half inside) touch left right different with which|which
  · exact ⟨F,sf,which⟩
  · exact ⟨H,sh,which⟩

private theorem rim_frontier {B : Type} {J : SimpleGraph B} {q : Node J → Plane}
    (draw : Drawing (subdivision J 1) q) (f : SubdivisionBoundary (subdivision J 1)) {z : Plane}
    (off : z ∉ drawingTrace (subdivision J 1) q)
    (side : connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z = connectedComponentIn (boundaryTrace q f.rim)ᶜ z) :
    frontier (connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z) = boundaryTrace q f.rim := by
  let u := q ∘ f.rim
  have poly : Drawing (polygonGraph (f.length*2)) u := by
    apply restrict_drawing f.rim _ draw
    rintro i j ⟨_,eq|eq⟩
    · exact eq ▸ f.rim_step i
    · exact eq ▸ (f.rim_step j).symm
  have clear : z ∉ boundaryTrace u id := by
    intro h
    obtain ⟨j,on⟩ := mem_trace.mp h
    exact off (Or.inr ⟨_,_,f.rim_step j,on⟩)
  rw [side]
  exact frontier_component (trace_connected u).nonempty (trace_closed u) (trace_connected u).isPreconnected
    (polygon_flat (fullCycle f).size u poly) clear

/-- Resultado 12. Las esquinas del contorno facial en el dibujo de la
subdivisión simple son exactamente los vértices que expone un plano soporte
del politopo dado, normalizado a altura uno. -/
theorem whitneyPolyhedralFaces : WhitneyPolyhedralFaces := by
  intro B _ J X origin vertices edges q draw f _ z off side
  let P : Skeleton J X := ⟨vertices,edges⟩
  let T := drawingTrace (subdivision J 1) q
  let R := connectedComponentIn Tᶜ z
  let a := f.corner 0
  let b := f.corner (0+1)
  have ends : (f.middle 0).1.val = s(a,b) := boundary_edge_of_subdivision f 0
  have ab : J.Adj a b := (show s(a,b) ∈ J.edgeSet from ends ▸ (f.middle 0).1.property)
  let m := edgeMark ab
  have mark : f.middle 0 = m := Prod.ext (Subtype.ext ends) (Subsingleton.elim ..)
  have segmentEdge : (subdivision J 1).Adj (.inr m) (.inl a) := Sym2.mem_mk_left ..
  obtain ⟨x,inside⟩ : (openSegment ℝ (q (.inr m)) (q (.inl a))).Nonempty :=
    ⟨_,(1/2 : ℝ),(1/2 : ℝ),by norm_num,by norm_num,by norm_num,rfl⟩
  have atEdge := openSegment_subset_segment ℝ _ _ inside
  have front : frontier R = boundaryTrace q f.rim := rim_frontier draw f off side
  have onR : x ∈ frontier R := by
    rw [front]
    apply (subdivision_parts J).incident_segment (fullCycle f) q _ segmentEdge atEdge
    exact (f.rim_range _).mpr ⟨0,mark⟩
  obtain ⟨F,large,which⟩ := P.region_at_halfedge origin draw ab inside onR
  have equal : range f.corner = F.corners := by
    ext v
    rw [← corner_on_trace draw f,← front,show R = F.drawingRegion P large draw from which]
    exact F.corner_on_drawingRegion P large draw v
  exact equal ▸ F.exposed

end
end PlanarWL.Article
