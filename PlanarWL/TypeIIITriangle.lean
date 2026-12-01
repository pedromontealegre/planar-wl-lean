import PlanarWL.PolyhedralIncidence
import PlanarWL.PolyhedralAxialFacets
import PlanarWL.PlaneDualContraction
import PlanarWL.WhitneyIntersections
import PlanarWL.WhitneySubdivision
import PlanarWL.PlaneFacialCycles
import PlanarWL.PolygonJordan

/-! Última exclusión del teorema 30 de Kiefer y Neuen. La observación 21
transporta los contactos exteriores entre las dos marcas de una arista. La
tercera esquina común de los extremos se reconoce por el color del par.
En la cara triangular, cada contacto exterior es esa esquina o un intermedio
incidente en ella. En la otra cara ambos casos obligarían a repetir la esquina. -/

namespace PlanarWL.Article

open Core Core.AxisData Tutte PolyhedralPins
open scoped Classical

variable {V B : Type} [Fintype V] {G : Graph V} {K : SimpleGraph B} {t : ℕ}

/-- Si los extremos de una arista tienen una única esquina vecina común,
todas las marcas del haz tienen el mismo color de par hacia esa esquina. -/
theorem Occurrence.triangle_corner_profile (o : Occurrence G (subdivision K t))
    (marks : o.matchesSubdivision o.marks) (e : K.edgeSet) {a b c : B}
    (ends : e.val = s(a,b)) (ac : K.Adj a c) (bc : K.Adj b c)
    (unique : ∀ i, K.Adj a i → K.Adj b i → i = c) (k l : Fin t) :
    profile G (o.midVertex (e,k)) (o.corners c) = profile G (o.midVertex (e,l)) (o.corners c) := by
  obtain ⟨σ,hσ⟩ := match_witnesses (o.subdivision_fiber marks (e,k) (e,l))
  have color := (hσ (o.corners c)).1
  have marked (i : B) : o.marks.corner (profile G (o.corners i) (o.corners i)) := (marks.1 _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := (marks.1 _).mp (show o.marks.corner _ from profile_right_endpoint color ▸ marked c)
  change o.corners j = σ (o.corners c) at hj
  rw [←hj] at color
  have adjacent (i : B) (hi : i ∈ e.val) : K.Adj i j := by
    obtain ⟨τ,hτ⟩ := match_witnesses color.symm
    obtain ⟨left,right⟩ := hτ (o.corners i)
    obtain ⟨q,hq⟩ := (marks.1 _).mp (show o.marks.corner _ from profile_right_endpoint left ▸ marked i)
    change o.corners q = τ (o.corners i) at hq
    rw [←hq] at left right
    have hmem : q ∈ e.val := (marks.2.2 (e,k) q).mp (left ▸ (marks.2.2 (e,l) i).mpr hi)
    rw [ends,Sym2.mem_iff] at hmem
    apply (o.cornerEdge_iff marks i j).mpr
    rw [right]
    exact (o.cornerEdge_iff marks q c).mp (hmem.elim (fun h => h ▸ ac) (fun h => h ▸ bc))
  have eq := unique j (adjacent a (ends ▸ Sym2.mem_mk_left ..)) (adjacent b (ends ▸ Sym2.mem_mk_right ..))
  rwa [eq] at color

variable {s : Solid}
local notation "D" => subdivision s.graph 2
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

private def touchesCorner (o : Occurrence G D) (c : Fin s.order) (x : V) : Prop :=
  x = o.corners c ∨ o.marks.middle (profile G x x) ∧ o.marks.incident (profile G x (o.corners c))

private theorem touches_of_color (o : Occurrence G D) (c : Fin s.order) {x y : V}
    (color : profile G x (o.corners c) = profile G y (o.corners c)) :
    touchesCorner o c x → touchesCorner o c y := by
  rintro (same | ⟨middle,inc⟩)
  · exact Or.inl ((profile_diagonal color).mp same)
  · exact Or.inr ⟨profile_right_endpoint (profile_reverse color) ▸ middle,color ▸ inc⟩

private theorem third_on_rim (o : Occurrence G D) (f : SubdivisionBoundary D) (c : Fin s.order)
    (z : Node) (on : f.OnRim z) (touch : touchesCorner o c (o.vertex z)) : f.OnRim (.inl c) := by
  rcases touch with same | ⟨mid,inc⟩
  · exact o.vertex.injective same ▸ on
  · obtain i | ⟨e,l⟩ := z
    · exact (o.middle_off_corner (polyhedral_marks s 2 o) i mid).elim
    · exact ends_on_rim f e on c (((polyhedral_marks s 2 o).2.2 (e,l) c).mp inc)

private theorem touches_on_triangle (o : Occurrence G D) (f : SubdivisionBoundary D)
    (e : s.graph.edgeSet) {a b c : Fin s.order} (ends : e.val = s(a,b))
    (tri : ∀ i, f.OnRim (.inl i) → i = a ∨ i = b ∨ i = c)
    (z : Node) (on : f.OnRim z) (away : z ∉ Set.range (lensRim e ends)) : touchesCorner o c (o.vertex z) := by
  obtain i | ⟨w,l⟩ := z
  · rcases tri i on with eq|eq|eq
    · exact (away ((lens_corner e ends).mpr (eq ▸ ends ▸ Sym2.mem_mk_left ..))).elim
    · exact (away ((lens_corner e ends).mpr (eq ▸ ends ▸ Sym2.mem_mk_right ..))).elim
    · exact Or.inl (congrArg o.corners eq)
  · apply Or.inr
    refine ⟨o.middle_at (polyhedral_marks s 2 o) (w,l),((polyhedral_marks s 2 o).2.2 (w,l) c).mpr ?_⟩
    by_contra miss
    have pair (v : Fin s.order) (hv : v ∈ w.val) : v = a ∨ v = b := by
      rcases tri v (ends_on_rim f w on v hv) with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (miss (h ▸ hv)).elim
    obtain ⟨u,v,uv⟩ : ∃ u v, w.val = s(u,v) := Sym2.inductionOn w.val fun u v => ⟨u,v,rfl⟩
    have diff : u ≠ v := (show s.graph.Adj u v from (show s(u,v) ∈ s.graph.edgeSet from uv ▸ w.property)).ne
    apply away
    apply (lens_middle e ends w l).mpr
    apply Subtype.ext
    rw [uv,ends]
    rcases pair u (uv ▸ Sym2.mem_mk_left ..) with h|h <;>
      rcases pair v (uv ▸ Sym2.mem_mk_right ..) with h'|h' <;>
      first | exact (diff (h.trans h'.symm)).elim | (rw [h,h']; exact Sym2.eq_swap ..) | exact (congrArg₂ (fun x y => s(x,y)) h h')

/-- Datos de las dos caras de una arista, verificados sobre las coordenadas
y la lista de vecinos de cada núcleo. -/
private structure TriangularEdge (s : Solid) where
  a : Fin s.order
  b : Fin s.order
  c : Fin s.order
  triangle : Facet s
  polygon : Facet s
  edge : b ∈ s.neighbors a
  toA : c ∈ s.neighbors a
  toB : c ∈ s.neighbors b
  unique : ∀ i, i ∈ s.neighbors a → i ∈ s.neighbors b → i = c
  first : supports s triangle = true
  second : supports s polygon = true
  corners : triangle.corners = {a,b,c}
  aPoly : a ∈ polygon.corners
  bPoly : b ∈ polygon.corners
  few : (triangle.corners ∩ polygon.corners).card ≤ 2

private theorem no_double_at_triangle (data : TriangularEdge s) (o : Occurrence G D)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) : False := by
  let e : s.graph.edgeSet := ⟨s(data.a,data.b),data.edge⟩
  have edge : s.graph.Adj data.a data.b := data.edge
  have ac : s.graph.Adj data.a data.c := data.toA
  have bc : s.graph.Adj data.b data.c := data.toB
  have third : data.c ∉ e.val := by
    change data.c ∉ s(data.a,data.b)
    exact fun hit => (Sym2.mem_iff.mp hit).elim ac.ne.symm bc.ne.symm
  let marks := polyhedral_marks s 2 o
  have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
  have outside (k : Fin 2) : ∃ x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x := by
    have pos := o.outsideBundle_positive marks size three (e,k)
    by_contra! no
    exact (not_le_of_gt pos) (Finset.sum_nonpos fun x _ => no x)
  obtain ⟨p,draw⟩ := planar
  have sub : Drawing D (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  obtain ⟨m,map,faces⟩ := double_contact_faces o planeSubdivisionFaces polygonJordan draw three
  have ends (w : s.graph.edgeSet) : ∃ a b, w.val = s(a,b) := Sym2.inductionOn w.val fun a b => ⟨a,b,rfl⟩
  choose a b pair using ends
  choose lens side sides using fun (w : s.graph.edgeSet) => faces w (a w) (b w) (pair w)
  have inc w k := (sides w).2.1 k
  have common := double_sides_intersection sub map planeDualDeletion whitneyFaceIntersections lens side
    (fun w u k => ((sides w).1 _).trans (lens_middle w (pair w) u k)) inc
  let f (k : Fin 2) := map.face (side e k)
  let C (k : Fin 2) := Finset.univ.map (f k).corner
  have mem (k i) : i ∈ C k ↔ (f k).OnRim (.inl i) := by
    simp [C,SubdivisionBoundary.OnRim,Set.mem_range]
  have contacts (k : Fin 2) (x : V) (hit : 0 < outsideBundle G o.marks (o.midVertex (e,k)) x) :
      ∃ z, o.vertex z = x ∧ (f k).OnRim z ∧ z ∉ Set.range (lensRim e (a:=data.a) (b:=data.b) rfl) := by
    obtain ⟨z,h,on,away⟩ := (sides e).2.2 k x hit
    refine ⟨z,h,on,fun bad => away ?_⟩
    obtain i|⟨w,l⟩ := z
    · exact (lens_corner e (pair e)).mpr ((lens_corner e (a:=data.a) (b:=data.b) rfl).mp bad)
    · exact (lens_middle e (pair e) w l).mpr ((lens_middle e (a:=data.a) (b:=data.b) rfl w l).mp bad)
  have long (k) : 3 ≤ (f k).length := by
    obtain ⟨x,pos⟩ := outside k
    obtain ⟨z,_,on,away⟩ := contacts k x pos
    exact long_of_outside o (f k) e rfl (inc e k).2 on away
  have card (k) : 2 < (C k).card := by
    simpa only [C,Finset.card_map,Finset.card_univ,ZMod.card] using long k
  have endpoint (k i) (hi : i ∈ e.val) : i ∈ C k :=
    (mem k i).mpr (ends_on_rim (f k) e (inc e k).2 i hi)
  have classify (k) : C k = data.triangle.corners ∨ C k = data.polygon.corners := by
    obtain ⟨w,on,off⟩ := double_face_exposed whitneyPolyhedralFaces sub map (side e k) (long k)
    apply exposed_at_certified_edge data.triangle data.polygon data.first data.second data.few edge.ne
      (by simp [data.corners]) (by simp [data.corners]) data.aPoly data.bPoly
      (endpoint k data.a (Sym2.mem_mk_left ..)) (endpoint k data.b (Sym2.mem_mk_right ..)) (card k)
      (w:=w)
    · exact fun i h => on i ((mem k i).mp h)
    · exact fun i h => off i (fun hx => h ((mem k i).mpr hx))
  have both (i) (left : i ∈ C 0) (right : i ∈ C 1) : i ∈ e.val :=
    common e i ((mem 0 i).mp left) ((mem 1 i).mp right)
  have distinct : C 0 ≠ C 1 := by
    intro same
    have bound : C 0 ⊆ {data.a,data.b} := by
      intro i hi
      exact Finset.mem_insert.mpr ((Sym2.mem_iff.mp (both i hi (same ▸ hi))).imp_right Finset.mem_singleton.mpr)
    have count := Finset.card_le_card bound
    rw [Finset.card_pair edge.ne] at count
    exact (not_le_of_gt (card 0)) count
  have conflict (k l : Fin 2) (tri : C k = data.triangle.corners) (off : data.c ∉ C l) : False := by
    obtain ⟨x,pos⟩ := outside k
    obtain ⟨z,h,on,away⟩ := contacts k x pos
    have touch := touches_on_triangle o (f k) e (a:=data.a) (b:=data.b) (c:=data.c) rfl (fun i hi => by
      have hmem := (mem k i).mpr hi
      simpa only [tri,data.corners,Finset.mem_insert,Finset.mem_singleton] using hmem) z on away
    rw [h] at touch
    have colors := o.triangle_corner_profile marks e rfl ac bc data.unique k l
    obtain ⟨τ,hτ⟩ := match_witnesses colors
    obtain ⟨first,last⟩ := hτ x
    have positive : 0 < outsideBundle G o.marks (o.midVertex (e,l)) (τ x) :=
      outsideBundle_agrees G G o.marks first ▸ pos
    obtain ⟨z',hz,on',_⟩ := contacts l (τ x) positive
    exact off ((mem l _).mpr (third_on_rim o (f l) _ z' on' (hz ▸ touches_of_color o _ last touch)))
  have member : data.c ∈ data.triangle.corners := by simp [data.corners]
  rcases classify 0 with tr|p0
  · exact conflict 0 1 tr (fun hi => third (both _ (tr ▸ member) hi))
  · rcases classify 1 with tr|p1
    · exact conflict 1 0 tr (fun hi => third (both _ hi (tr ▸ member)))
    · exact distinct (p0.trans p1.symm)

private def cuboctEdge : TriangularEdge .cuboctahedron where
  a := 0
  b := 1
  c := 2
  triangle := ⟨((-1,0),(-1,0),(-1,0)),{0,1,2},0,0⟩
  polygon := ⟨((-1,0),(0,0),(0,0)),{0,1,3,5},0,0⟩
  edge := by decide
  toA := by decide
  toB := by decide
  unique := by decide
  first := by decide
  second := by decide
  corners := rfl
  aPoly := by decide
  bPoly := by decide
  few := by decide

private def icosidodecEdge : TriangularEdge .icosidodecahedron where
  a := 0
  b := 1
  c := 2
  triangle := ⟨((-1,0),(-1,0),(-1,0)),{0,1,2},0,0⟩
  polygon := ⟨((0,0),(-1,-1),(-2,0)),{0,1,12,14,25},0,0⟩
  edge := by decide
  toA := by decide
  toB := by decide
  unique := by decide
  first := by decide
  second := by decide
  corners := rfl
  aPoly := by decide
  bPoly := by decide
  few := by decide

/-- Las dos exclusiones finales del teorema 30, para cualquier coloración
inicial de vértices y arcos del grafo 3-conexo planar. -/
theorem no_double_rectified (rectified : s = .cuboctahedron ∨ s = .icosidodecahedron)
    (o : Occurrence G D) (planar : Planar G.graph) (three : ThreeConnected G.graph) : False := by
  obtain rfl|rfl := rectified
  · exact no_double_at_triangle cuboctEdge o planar three
  · exact no_double_at_triangle icosidodecEdge o planar three

end PlanarWL.Article
