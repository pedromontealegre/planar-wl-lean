import PlanarWL.PolyhedralAxialFacets
import PlanarWL.PolyhedralQuarterAxes

/-! Transporte de las filas en los seis núcleos sin subdividir. Una arista
entre dos vértices interiores permanece en un parche. Una arista que toca
una esquina se trata en una cara incidente mediante su espejo común, o
mediante los dos ejes señalados cuando ambas esquinas son cuaternarias. -/

namespace PlanarWL.Article

open Core Core.AxisData Tutte Submodule
open scoped Classical InnerProductSpace

private theorem AxisRing.scale {s : Solid} {v : Euclidean3} {n : ℕ} (ring : AxisRing s v n) {r : ℝ} (nz : r≠0) :
    AxisRing s (r • v) n := by
  obtain ⟨S,size,off,preserve⟩ := ring
  refine ⟨S,size,?_,?_⟩
  · simpa only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr nz)] using off
  · intro g z hz
    have fixed : g.val v=v := by
      apply smul_right_injective Euclidean3 nz
      change r • g.val v=r • v
      simpa only [map_smul] using g.property.1
    exact preserve ⟨g.val,fixed,g.property.2⟩ z hz

private theorem SharedMirror.swap {s : Solid} {x y : Euclidean3} (mirror : SharedMirror s x y) : SharedMirror s y x := by
  obtain ⟨g,rev,fix⟩ := mirror
  exact ⟨⟨g.val,fix,g.property.2⟩,rev,g.property.1⟩

private theorem SharedMirror.scale_right {s : Solid} {x y : Euclidean3} (mirror : SharedMirror s x y) (r : ℝ) :
    SharedMirror s x (r • y) := by
  obtain ⟨g,rev,fix⟩ := mirror
  exact ⟨g,rev,by rw [map_smul,fix]⟩

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}
local notation "K" => subdivision s.graph 0

private theorem arc_of_ring (o : Occurrence G K) (izm : IzmestievPolarVolume)
    (inject : Function.Injective (s.cloud G o.corners o.marks false 0))
    (nz : ∀ v, s.cloud G o.corners o.marks false 0 v≠0) (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false 0))
    {x y a : V} {n : ℕ} (prime : n.Prime)
    (ring : AxisRing s (euclideanPoint (s.cloud G o.corners o.marks false 0 x)) n)
    (mirror : SharedMirror s (euclideanPoint (s.cloud G o.corners o.marks false 0 x))
      (euclideanPoint (s.cloud G o.corners o.marks false 0 y))) :
    FrameArc G (s.cloud G o.corners o.marks false 0) a x y :=
  polyhedral_arc_of_common_mirror o izm false 0 inject (nz x) noMirror
    ⟨axis_prime_of_ring o izm false 0 inject x (nz x) noMirror prime ring,mirror⟩

private theorem corner_prime_ring (o : Occurrence G K) (active : s.usesCornerPaths=false)
    (i : Fin s.order) (ordinary : ¬FourCorner s i) :
    ∃ n : ℕ, n.Prime ∧ AxisRing s (euclideanPoint (s.cloud G o.corners o.marks false 0 (o.corners i))) n := by
  obtain ⟨off,order⟩ := (checked_latitudes s active).1 i
  rw [if_neg ordinary] at order
  rw [o.cloud_corner]
  exact ⟨_,order,ring_of_parallel s _ _ off⟩

private theorem actual_corner_pair_face (o : Occurrence G K) (active : s.usesCornerPaths=false)
    {p : V → FacePlane} (draw : Drawing G.graph p) {m : ℕ} (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m)
    {i j : Fin s.order} (edge : G.graph.Adj (o.corners i) (o.corners j)) :
    ∃ f, i∈(facet s f).corners ∧ j∈(facet s f).corners := by
  by_cases core : s.graph.Adj i j
  · obtain ⟨f,hf⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) ((checked_faces s active).2.2 i j core))
    exact ⟨f,(Finset.mem_filter.mp hf).2⟩
  obtain ⟨z,out,left,right,_⟩ := (original_skeleton o draw).direct_region core edge
  obtain ⟨k,region⟩ := map.complete z out
  obtain ⟨w,on,off⟩ := map.exposed k
  obtain ⟨f,known,_⟩ := listed_whitney_facet active (map.face k) on off
  rw [region] at left right
  exact ⟨f,(Set.ext_iff.mp known i).mp ((map.boundary k i).mp left),(Set.ext_iff.mp known j).mp ((map.boundary k j).mp right)⟩

private theorem extra_face_ray (o : Occurrence G K) (three : ThreeConnected G.graph) (izm : IzmestievPolarVolume)
    (inject : Function.Injective (s.cloud G o.corners o.marks false 0))
    (nz : ∀ v, s.cloud G o.corners o.marks false 0 v≠0) (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false 0))
    {x : V} (extra : x∉markedSet G o.marks.skeleton) (f : FacetCycle s.graph)
    (support : o.SupportedOver (Set.range f.corner) x) {w : Lens.Vec}
    (on : ∀ i∈Set.range f.corner, dotProduct (s.vertexMatrix i) w=1)
    (off : ∀ i∉Set.range f.corner, dotProduct (s.vertexMatrix i) w<1) :
    ∃ r : ℝ, r≠0 ∧ euclideanPoint (s.cloud G o.corners o.marks false 0 x)=r • spatialNormal w := by
  rcases extra_on_mid_or_face_normal o three izm 0 inject extra (nz x) noMirror support ⟨w,on,off⟩ on
    with ⟨m,_⟩|⟨r,dir⟩
  · exact Fin.elim0 m.2
  have wn : spatialNormal w≠0 := by
    intro z
    have eq := (spatialNormal_score w (f.corner 0)).trans (on _ (Set.mem_range_self 0))
    simp [z] at eq
  have rn : r≠0 := fun z => wn (dir.symm.trans (by rw [z,zero_smul]))
  exact ⟨r⁻¹,inv_ne_zero rn,by rw [←dir,inv_smul_smul₀ rn]⟩

private theorem corner_extra_arc (o : Occurrence G K) (active : s.usesCornerPaths=false) (three : ThreeConnected G.graph)
    (izm : IzmestievPolarVolume) (inject : Function.Injective (s.cloud G o.corners o.marks false 0))
    (nz : ∀ v, s.cloud G o.corners o.marks false 0 v≠0) (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false 0))
    {p : V → FacePlane} (draw : Drawing G.graph p) {m : ℕ} (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m)
    {i : Fin s.order} {y a : V} (extra : y∉markedSet G o.marks.skeleton) (edge : G.graph.Adj (o.corners i) y) :
    FrameArc G (s.cloud G o.corners o.marks false 0) a (o.corners i) y := by
  let P := s.cloud G o.corners o.marks false 0
  let F := markedSet G o.marks.skeleton
  have marked : F=Set.range o.corners := original_marks o
  let Y : {z // z∉F} := ⟨y,extra⟩
  obtain ⟨k,_,support⟩ := covers_original o draw map y
  obtain ⟨w,on,off⟩ := map.exposed k
  obtain ⟨r,nr,ray⟩ := extra_face_ray o three izm inject nz noMirror extra (map.face k) support on off
  obtain ⟨f,known,q,nq,normal⟩ := listed_whitney_facet active (map.face k) on off
  have pin : o.corners i∈F := (Set.ext_iff.mp marked _).mpr (Set.mem_range_self i)
  have hit := (hit_pos_iff_patch_contact G Y (o.corners i)).mpr
    ⟨fun inside => inside.choose pin,y,⟨extra,.refl _⟩,edge.symm⟩
  have member : i∈(facet s f).corners := (Set.ext_iff.mp known i).mp (o.corner_over (support _ hit))
  have direction : euclideanPoint (P y)=(r*q) • exactSpatial (facet s f).normal := by rw [←smul_smul,←normal]; exact ray
  have mirror : SharedMirror s (euclideanPoint (P (o.corners i))) (euclideanPoint (P y)) := by
    rw [direction,show P (o.corners i)=_ from o.cloud_corner false 0 i]
    exact (shared_of_mirror_table (((checked_mirrors s).2 f i member).1)).scale_right _
  by_cases four : FourCorner s i
  · obtain ⟨axis,order⟩ := (checked_latitudes s active).2 f
    have different : s≠.cube := by rcases four.1 with h|h <;> simp [h]
    apply FrameArc.reverse
    apply arc_of_ring o izm inject nz noMirror (order.resolve_left different) _ mirror.swap
    change AxisRing s (euclideanPoint (P y)) _
    rw [direction]
    exact (ring_of_parallel _ _ _ axis).scale (mul_ne_zero nr nq)
  · obtain ⟨n,prime,ring⟩ := corner_prime_ring o active i four
    exact arc_of_ring o izm inject nz noMirror prime ring mirror

/-- Transporte de todos los arcos desde una misma raíz. La conclusión
vale para cualquier ocupación de las caras del núcleo original. -/
theorem axial_arcs_of_original_map (o : Occurrence G K) (active : s.usesCornerPaths=false) (three : ThreeConnected G.graph)
    (izm : IzmestievPolarVolume) (inject : Function.Injective (s.cloud G o.corners o.marks false 0))
    (nz : ∀ v, s.cloud G o.corners o.marks false 0 v≠0) (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false 0))
    {p : V → FacePlane} (draw : Drawing G.graph p) {m : ℕ} (map : OriginalFaceMap s.graph s.vertexMatrix (p ∘ o.corners) m)
    (x y : V) (edge : G.graph.Adj x y) :
    FrameArc G (s.cloud G o.corners o.marks false 0) (axialAnchor o) x y := by
  let P := s.cloud G o.corners o.marks false 0
  let F := markedSet G o.marks.skeleton
  have marked : F=Set.range o.corners := original_marks o
  by_cases hx : x∈F
  · obtain ⟨i,rfl⟩ := (Set.ext_iff.mp marked _).mp hx
    by_cases hy : y∈F
    · obtain ⟨j,rfl⟩ := (Set.ext_iff.mp marked _).mp hy
      obtain ⟨f,hi,hj⟩ := actual_corner_pair_face o active draw map edge
      have mirror : SharedMirror s (euclideanPoint (P (o.corners i))) (euclideanPoint (P (o.corners j))) := by
        simp only [P,o.cloud_corner]
        exact shared_of_mirror_table (((checked_mirrors s).2 f i hi).2 j hj)
      by_cases four : FourCorner s i
      · by_cases other : FourCorner s j
        · exact arc_of_four_corners o active izm inject nz noMirror four other
        · obtain ⟨_,prime,ring⟩ := corner_prime_ring o active j other
          exact .reverse (arc_of_ring o izm inject nz noMirror prime ring mirror.swap)
      · obtain ⟨_,prime,ring⟩ := corner_prime_ring o active i four
        exact arc_of_ring o izm inject nz noMirror prime ring mirror
    · exact corner_extra_arc o active three izm inject nz noMirror draw map hy edge
  by_cases hy : y∈F
  · obtain ⟨j,rfl⟩ := (Set.ext_iff.mp marked _).mp hy
    exact .reverse (corner_extra_arc o active three izm inject nz noMirror draw map hx edge.symm)
  let X : {i // i∉F} := ⟨x,hx⟩
  let Y : {i // i∉F} := ⟨y,hy⟩
  have same := patch_of_reachable (SimpleGraph.Adj.reachable (show (G.graph.induce Fᶜ).Adj X Y from edge))
  obtain ⟨k,_,sx⟩ := covers_original o draw map x
  have sy : o.SupportedOver (Set.range (map.face k).corner) y := fun u pos =>
    sx u ((hit_pos_iff_patch_contact G X u).mpr (same ▸ (hit_pos_iff_patch_contact G Y u).mp pos))
  obtain ⟨w,on,off⟩ := map.exposed k
  obtain ⟨r,nr,rx⟩ := extra_face_ray o three izm inject nz noMirror hx (map.face k) sx on off
  obtain ⟨q,_,qy⟩ := extra_face_ray o three izm inject nz noMirror hy (map.face k) sy on off
  apply FrameArc.collinear (nz x)
  exact (minor_of_scaled (r:=q*r⁻¹) (x:=P x) (y:=P y) (by
    dsimp only [P]; rw [rx,smul_smul,mul_assoc,inv_mul_cancel₀ nr,mul_one,qy])).1

end PlanarWL.Article
