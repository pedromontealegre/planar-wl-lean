import PlanarWL.PolyhedralIncidence
import PlanarWL.PolyhedralProjection

/-! Soporte de los pesos en el parámetro cero del dibujo poliédrico. Un
clavo está sobre una cara expuesta si la esquina, o los dos extremos de
su arista original, pertenecen a esa cara. -/

namespace PlanarWL.Article

open Core Matrix Tutte PolyhedralPins
open scoped Classical
variable {s : Solid} {k : ℕ} {V : Type} [Fintype V] {G : Graph V}
local notation "K" => subdivision s.graph k
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin k)

def OriginalEndsIn (C : Set (Fin s.order)) : Node → Prop
  | .inl i => i ∈ C
  | .inr w => ∀ i ∈ w.1.val, i ∈ C

def Occurrence.pinsOver (o : Occurrence G K) (C : Set (Fin s.order)) : Set V :=
  o.vertex '' {z | OriginalEndsIn C z}

structure CornerSupport (s : Solid) (C : Set (Fin s.order)) where
  normal : Lens.Vec
  level : ℝ
  onFace : ∀ i ∈ C, dotProduct (s.vertexMatrix i) normal=level
  offFace : ∀ i ∉ C, dotProduct (s.vertexMatrix i) normal<level

theorem facet_cornerSupport {C : Set (Fin s.order)} (face : ExposedCorners s.vertexMatrix C) : Nonempty (CornerSupport s C) := by
  obtain ⟨n,on,off⟩ := face
  exact ⟨⟨n,1,on,off⟩⟩

theorem facet_misses_corner {C : Set (Fin s.order)} (face : ExposedCorners s.vertexMatrix C) : ∃ i, i ∉ C := by
  obtain ⟨w,on,_⟩ := face
  let L : Lens.Vec →ₗ[ℝ] ℝ := {
    toFun x := dotProduct x w
    map_add' _ _ := add_dotProduct _ _ _
    map_smul' _ _ := smul_dotProduct _ _ _ }
  by_contra! full
  have sub : Set.range s.vertexMatrix ⊆ {x | 1≤L x} := by
    rintro _ ⟨i,rfl⟩
    exact (on i (full i)).ge
  have origin := convexHull_min sub (convex_halfSpace_ge L.isLinear 1) (interior_subset s.polytopeModel.origin)
  change 1≤L 0 at origin
  rw [map_zero] at origin
  exact (by norm_num : ¬(1:ℝ)≤0) origin

theorem Occurrence.corner_over (o : Occurrence G K) {C : Set (Fin s.order)} {a : Fin s.order}
    (hit : o.corners a ∈ o.pinsOver C) : a ∈ C := by
  obtain ⟨z,h,eq⟩ := hit
  obtain rfl : z=.inl a := o.vertex.injective eq
  exact h

theorem edge_cornerSupport (e : s.graph.edgeSet) : Nonempty (CornerSupport s {v | v ∈ e.val}) := by
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
  obtain ⟨n,eq,off⟩ := (s.polytopeModel.edges _ _ edge.ne).mp edge
  refine ⟨⟨n,(s.vertexMatrix *ᵥ n) a,?_,?_⟩⟩
  · intro i h; change i ∈ e.val at h
    rw [ends,Sym2.mem_iff] at h
    rcases h with rfl|rfl
    · rfl
    · exact eq.symm
  · intro i h; change i ∉ e.val at h
    rw [ends,Sym2.mem_iff,not_or] at h
    exact off _ h.1 h.2

theorem on_rim_over (f : SubdivisionBoundary K) (z : Node) (on : f.OnRim z) :
    OriginalEndsIn (Set.range f.corner) z := by
  obtain a|⟨e,u⟩ := z
  · exact on
  · obtain ⟨i,eq⟩ := on
    intro v inc
    have endpts := subdivision_boundary_ends f i
    rw [eq] at endpts
    rw [endpts,Sym2.mem_iff] at inc
    rcases inc with rfl|rfl <;> exact ⟨_,rfl⟩

noncomputable def Occurrence.initialPins (o : Occurrence G K) : V → Lens.Vec :=
  coefficients G o.marks false 0 * coordinateMatrix (s.cornerPoint o.corners)

theorem initial_cloud_placement (o : Occurrence G K) (double : Bool) (x : V) :
    coordinateMatrix (s.cloud G o.corners o.marks double 0) x=harmonicPlacement G (markedSet G o.marks.skeleton) o.initialPins x := by
  rw [cloud_as_harmonic]
  cases double <;> simp [Occurrence.initialPins,coefficients]

theorem initial_corner (o : Occurrence G K) (i) : o.initialPins (o.corners i)=s.vertexMatrix i := by
  have inF : o.corners i ∈ markedSet G o.marks.skeleton := Or.inl ((polyhedral_marks s k o).1 _ |>.mpr ⟨i,rfl⟩)
  funext j
  rw [←show (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.corners i)) j=o.initialPins (o.corners i) j from
    cloud_at_pin o false 0 inF j]
  fin_cases j <;> simp [coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]

private theorem initial_middle (o : Occurrence G K) (w : s.graph.edgeSet × Fin k)
    {a b} (ends : w.1.val=s(a,b)) :
    o.initialPins (o.midVertex w)=(1/2:ℝ) • (s.vertexMatrix a+s.vertexMatrix b) := by
  have inF : o.midVertex w ∈ markedSet G o.marks.skeleton := Or.inr (o.middle_at (polyhedral_marks s k o) w)
  funext j
  rw [←show (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.midVertex w)) j=o.initialPins (o.midVertex w) j from
    cloud_at_pin o false 0 inF j]
  have mid := o.cloud_incidence_midpoint 0 w ends
  fin_cases j <;> simp [coordinateMatrix,Solid.vertexMatrix,mid,point]

/-- El hiperplano del núcleo determina exactamente los clavos del dibujo
inicial, también cuando dos o más intermedios comparten punto medio. -/
theorem supporting_initial (o : Occurrence G K) {C : Set (Fin s.order)} (face : CornerSupport s C) :
    ∃ h : SupportingFace (markedSet G o.marks.skeleton) o.initialPins, h.pins=o.pinsOver C := by
  let L : Lens.Vec →ₗ[ℝ] ℝ := {
    toFun x := dotProduct x face.normal
    map_add' _ _ := add_dotProduct _ _ _
    map_smul' _ _ := smul_dotProduct _ _ _ }
  have bound (v) : L (s.vertexMatrix v)≤face.level := by
    by_cases h : v ∈ C
    · exact (face.onFace _ h).le
    · exact (face.offFace _ h).le
  have atLevel (v) : L (s.vertexMatrix v)=face.level ↔ v ∈ C :=
    ⟨fun eq => Classical.byContradiction (fun no => (face.offFace _ no).ne eq),face.onFace _⟩
  have score (z : Node) : L (o.initialPins (o.vertex z))≤face.level ∧
      (L (o.initialPins (o.vertex z))=face.level ↔ OriginalEndsIn C z) := by
    obtain v|⟨e,k⟩ := z
    · change L (o.initialPins (o.corners v))≤_ ∧ (L (o.initialPins (o.corners v))=_ ↔ v∈C)
      rw [initial_corner]
      exact ⟨bound _,atLevel _⟩
    · obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
      have ea : a ∈ e.val := ends ▸ Sym2.mem_mk_left ..
      have eb : b ∈ e.val := ends ▸ Sym2.mem_mk_right ..
      change L (o.initialPins (o.midVertex (e,k)))≤_ ∧ (L (o.initialPins (o.midVertex (e,k)))=_ ↔ ∀ v ∈ e.val, v∈C)
      rw [initial_middle o (e,k) ends,map_smul,map_add,smul_eq_mul]
      refine ⟨by linarith [bound a,bound b],?_⟩
      constructor
      · intro avg i inc
        rw [ends,Sym2.mem_iff] at inc
        rcases inc with one|two
        · rw [one]; apply (atLevel a).mp; linarith [bound a,bound b]
        · rw [two]; apply (atLevel b).mp; linarith [bound a,bound b]
      · intro on
        rw [(atLevel a).mpr (on a ea),(atLevel b).mpr (on b eb)]
        ring
  have mark := o.subdivision_support (polyhedral_marks s k o)
  let h : SupportingFace (markedSet G o.marks.skeleton) o.initialPins := ⟨L,face.level,fun v hv => by
    obtain ⟨z,rfl⟩ := mark ▸ hv
    exact (score z).1⟩
  refine ⟨h,Set.ext (fun v => ⟨?_,?_⟩)⟩
  · rintro ⟨hv,level⟩
    obtain ⟨z,rfl⟩ := mark ▸ hv
    exact ⟨z,(score z).2.mp level,rfl⟩
  · rintro ⟨z,inside,rfl⟩
    exact ⟨mark ▸ ⟨z,rfl⟩,(score z).2.mpr inside⟩

theorem subset_edge_eq (e w : s.graph.edgeSet) (included : ∀ v ∈ w.val, v ∈ e.val) : w=e := by
  obtain ⟨a,b,we⟩ : ∃ a b, w.val=s(a,b) := Sym2.inductionOn w.val fun a b => ⟨a,b,rfl⟩
  obtain ⟨c,d,ee⟩ : ∃ c d, e.val=s(c,d) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  have ne := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from we ▸ w.property)).ne
  have ha := included a (we ▸ Sym2.mem_mk_left ..)
  have hb := included b (we ▸ Sym2.mem_mk_right ..)
  rw [ee,Sym2.mem_iff] at ha hb
  apply Subtype.ext
  rw [we,ee,Sym2.eq_iff]
  rcases ha with h|h <;> rcases hb with g|g <;> first | exact Or.inl ⟨h,g⟩ | exact Or.inr ⟨h,g⟩ | exact (ne (h.trans g.symm)).elim

theorem pinsOver_inter (o : Occurrence G K) (C D : Set (Fin s.order)) (e : s.graph.edgeSet)
    (sub : ∀ v, v ∈ C → v ∈ D → v ∈ e.val) : o.pinsOver C ∩ o.pinsOver D ⊆ o.edgePins e := by
  rintro v ⟨⟨z,hz,rfl⟩,⟨u,hu,same⟩⟩
  obtain rfl := o.vertex.injective same
  exact ⟨u,by
    obtain a|⟨w,j⟩ := u
    · exact sub _ hz hu
    · exact subset_edge_eq e w (fun b on => sub b (hz b on) (hu b on)),rfl⟩

/-- Si dos facetas expuestas tienen a lo sumo dos esquinas comunes,
sus clavos comunes están sobre una arista original. En el caso de dos
esquinas la suma de las formas soporte expone exactamente esa arista. -/
theorem edge_of_intersection (s : Solid) {C D : Set (Fin s.order)} (first : CornerSupport s C) (last : CornerSupport s D)
    (two : ∀ a b, a≠b → a ∈ C ∩ D → b ∈ C ∩ D → ∀ i ∈ C ∩ D, i=a ∨ i=b) :
    ∃ e : s.graph.edgeSet, ∀ i, i ∈ C → i ∈ D → i ∈ e.val := by
  have neighbor (v : Fin s.order) : ∃ e : s.graph.edgeSet, v ∈ e.val := by
    obtain ⟨j,ij,_,_,_⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 v)
    exact ⟨⟨s(v,j),ij⟩,Sym2.mem_mk_left ..⟩
  by_cases nonempty : ∃ a, a ∈ C ∩ D
  swap
  · obtain ⟨e,_⟩ := neighbor 0
    exact ⟨e,fun i h g => (nonempty ⟨i,h,g⟩).elim⟩
  obtain ⟨a,ha⟩ := nonempty
  by_cases pair : ∃ b, b ∈ C ∩ D ∧ b≠a
  swap
  · obtain ⟨e,on⟩ := neighbor a
    exact ⟨e,fun i h g => (show i=a from Classical.byContradiction (fun off => pair ⟨i,⟨h,g⟩,off⟩)) ▸ on⟩
  obtain ⟨b,hb,ne⟩ := pair
  have eq (v) (hv : v ∈ C ∩ D) :
      dotProduct (s.vertexMatrix v) (first.normal+last.normal)=first.level+last.level := by
    rw [dotProduct_add,first.onFace v hv.1,last.onFace v hv.2]
  have adj : s.graph.Adj a b := (s.polytopeModel.edges a b ne.symm).mpr ⟨first.normal+last.normal,(eq a ha).trans (eq b hb).symm,by
    intro i ia ib
    change dotProduct _ _ < dotProduct _ _
    rw [eq a ha,dotProduct_add]
    by_cases c : i∈C
    · have off : i∉D := fun d => (two a b ne.symm ha hb i ⟨c,d⟩).elim ia ib
      rw [first.onFace i c]; exact add_lt_add_left (last.offFace i off) _
    · have le : dotProduct (s.vertexMatrix i) last.normal≤last.level := by
        by_cases d : i∈D
        · exact (last.onFace _ d).le
        · exact (last.offFace _ d).le
      exact add_lt_add_of_lt_of_le (first.offFace i c) le⟩
  exact ⟨⟨s(a,b),adj⟩,fun i h g => Sym2.mem_iff.mpr (two a b ne.symm ha hb i ⟨h,g⟩)⟩

def Occurrence.SupportedOver (o : Occurrence G K) (C : Set (Fin s.order)) (x : V) : Prop :=
  ∀ u, 0 < boundaryWeights G (markedSet G o.marks.skeleton) x u → u ∈ o.pinsOver C

theorem Occurrence.equal_support_face (o : Occurrence G K) (three : ThreeConnected G.graph) (double : Bool)
    {C : Set (Fin s.order)} (face : CornerSupport s C) {x y : V}
    (same : s.cloud G o.corners o.marks double 0 x=s.cloud G o.corners o.marks double 0 y)
    (source : o.SupportedOver C x) : o.SupportedOver C y := by
  obtain ⟨h,pins⟩ := supporting_initial o face
  let F := markedSet G o.marks.skeleton
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have marked : o.corners 0 ∈ F := Or.inl ((polyhedral_marks s k o).1 _ |>.mpr ⟨0,rfl⟩)
  have reaches (v : V) : ∃ u ∈ F, G.graph.Reachable v u := ⟨_,marked,G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  have value : coordinateMatrix (s.cloud G o.corners o.marks double 0) x =
      coordinateMatrix (s.cloud G o.corners o.marks double 0) y :=
    congrArg (fun v : Point3 => ![v.1,v.2.1,v.2.2]) same
  rw [initial_cloud_placement,initial_cloud_placement] at value
  have on := (h.placement_eq_iff reaches x).mpr (fun u positive => pins ▸ source u positive)
  rw [value] at on
  exact fun u positive => pins ▸ (h.placement_eq_iff reaches y).mp on u positive

def FaceContains {p : V → ℝ × ℝ} (o : Occurrence G K) {m : ℕ} (map : SubdivisionFaceMap K (p ∘ o.vertex) m)
    (i : Fin m) (x : V) : Prop := x ∈ Set.range ((map.face i).rim.trans o.vertex) ∨ p x ∈ map.region i

/-- Todo vértice pertenece a un disco facial y sus clavos de peso positivo
pertenecen al mismo borde. Se aplica a cualquier subdivisión no vacía. -/
theorem covers_by_faces (o : Occurrence G K) (positive : 0<k) {p : V → ℝ × ℝ} (draw : Drawing G.graph p)
    {m : ℕ} (map : SubdivisionFaceMap K (p ∘ o.vertex) m) (x : V) :
    ∃ i, FaceContains o map i x ∧ o.SupportedOver (Set.range (map.face i).corner) x := by
  let F := markedSet G o.marks.skeleton
  have sub : DrawnSkeleton G.graph K p o.vertex := ⟨draw,fun h => (o.iso.map_rel_iff.mpr h).1⟩
  have mark : F=Set.range o.vertex := o.subdivision_support (polyhedral_marks s k o)
  have mid (w : s.graph.edgeSet × Fin k) : ∃ i, (map.face i).OnRim (.inr w) := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter fun i => (map.face i).OnRim (.inr w)).card by rw [map.twice]; decide)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  have anyPin (z : Node) : ∃ i, (map.face i).OnRim z := by
    obtain v|w := z
    · obtain ⟨j,edge,_,_,_⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 v)
      let e : s.graph.edgeSet := ⟨s(v,j),edge⟩
      obtain ⟨i,on⟩ := mid (e,⟨0,positive⟩)
      exact ⟨i,ends_on_rim _ e on v (Sym2.mem_mk_left ..)⟩
    · exact mid w
  by_cases marked : x ∈ F
  · obtain ⟨z,rfl⟩ := mark ▸ marked
    obtain ⟨i,on⟩ := anyPin z
    obtain ⟨j,atJ⟩ := ((map.face i).rim_range z).mpr on
    refine ⟨i,Or.inl ⟨j,congrArg o.vertex atJ⟩,?_⟩
    intro u weight
    have eq : u=o.vertex z := by
      by_contra bad
      rw [boundaryWeights,hitLimit_boundary_value G _ _ _ (Or.inl marked)] at weight
      simp [indicator,Ne.symm bad] at weight
    exact eq ▸ ⟨z,on_rim_over _ z on,rfl⟩
  · obtain ⟨i,region⟩ := map.complete (p x) (sub.off (by rw [←mark]; exact marked))
    refine ⟨i,Or.inr (region ▸ mem_connectedComponentIn (sub.off (by rw [←mark]; exact marked))),?_⟩
    intro u weight
    let outside : {v // v ∉ F} := ⟨x,marked⟩
    have hit := (hit_pos_iff_patch_contact G outside u).mp weight
    obtain ⟨z,rfl⟩ := mark ▸ patch_contacts_subset outside hit
    have front := sub.contact_of_range mark outside hit
    change p (o.vertex z) ∈ frontier (connectedComponentIn _ (p x)) at front
    rw [region] at front
    exact ⟨z,on_rim_over _ z ((map.boundary i _).mp front),rfl⟩

end PlanarWL.Article
