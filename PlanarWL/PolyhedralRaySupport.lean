import PlanarWL.OriginalGluing
import PlanarWL.SingleGluing

/-! Primera reducción de la sección 7. Sin subdividir o con subdivisión
simple, los clavos de una cara están a altura positiva en su normal y
toda la extensión armónica queda en el mismo semiespacio abierto. -/

namespace PlanarWL.Article

open Core Tutte Matrix PolyhedralPins
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
local notation "K" => subdivision s.graph k

theorem positive_face_height (o : Occurrence G K) (three : ThreeConnected G.graph) {x : V}
    {C : Set (Fin s.order)} (source : o.SupportedOver C x) {w : Lens.Vec}
    (level : ∀ i ∈ C, dotProduct (s.vertexMatrix i) w=1) {t : ℝ} (nonnegative : 0≤t) :
    1≤dotProduct (coordinateMatrix (s.cloud G o.corners o.marks false t) x) w := by
  let F := markedSet G o.marks.skeleton
  let W := boundaryWeights G F x
  let L : Lens.Vec →ₗ[ℝ] ℝ := {
    toFun z := dotProduct z w
    map_add' _ _ := add_dotProduct _ _ _
    map_smul' _ _ := smul_dotProduct _ _ _ }
  let raw := coefficients G o.marks false t * coordinateMatrix (s.cornerPoint o.corners)
  let P := coordinateMatrix (s.cloud G o.corners o.marks false t)
  have mark : F=Set.range o.vertex := o.subdivision_support (polyhedral_marks s k o)
  have atPin (z) : raw (o.vertex z)=P (o.vertex z) :=
    funext (fun c => (cloud_at_pin o false t (show o.vertex z ∈ F from mark ▸ ⟨z,rfl⟩) c).symm)
  have atCorner (j) : P (o.corners j)=s.vertexMatrix j := by
    funext l; fin_cases l <;> simp [P,coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]
  have bound (u) (hu : 0<W u) : 1≤L (raw u) := by
    obtain ⟨z,on,rfl⟩ := source u hu
    rw [atPin]
    obtain a|⟨e,j⟩ := z
    · change 1≤L (P (o.corners a))
      rw [atCorner]; exact (level a on).ge
    · obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
      have mid := o.cloud_incidence_midpoint t (e,j) ends
      have vec : P (o.midVertex (e,j))=((1+t)/2) • (s.vertexMatrix a+s.vertexMatrix b) := by
        funext c; fin_cases c <;> simp [P,coordinateMatrix,mid,Solid.vertexMatrix,point]
      change 1≤L (P (o.midVertex (e,j)))
      rw [vec,map_smul,map_add,smul_eq_mul,show L (s.vertexMatrix a)=1 from level a (on a (ends ▸ Sym2.mem_mk_left ..)),
        show L (s.vertexMatrix b)=1 from level b (on b (ends ▸ Sym2.mem_mk_right ..))]
      linarith
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have hits (v : V) : ∃ u ∈ F, G.graph.Reachable v u := ⟨o.corners 0,mark ▸ ⟨.inl 0,rfl⟩,G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  have sum : ∑ u, W u=1 := hitLimit_row_sum G _ hits x
  have nn (u) : 0≤W u := hitLimit_nonneg (transition_stochastic G) _ _ x u
  have le (u) : W u≤W u*L (raw u) := by
    rcases (nn u).eq_or_lt with zero|pos
    · rw [←zero,zero_mul]
    · exact le_mul_of_one_le_right pos.le (bound u pos)
  change 1≤L (P x)
  rw [show P x=harmonicPlacement G F raw x from cloud_as_harmonic o false t x]
  simp only [harmonicPlacement,map_sum,map_smul,smul_eq_mul]
  exact sum ▸ Finset.sum_le_sum (fun u _ => le u)

/-- El rayo del punto dibujado corta la cara original que contiene sus
pesos. Más allá de ese punto ya se ha salido del politopo. La afirmación
vale aunque los clavos de la subdivisión simple se hayan desplazado. -/
theorem ray_hits_original_face (o : Occurrence G K) (three : ThreeConnected G.graph) {x : V}
    {C : Set (Fin s.order)} (source : o.SupportedOver C x) (facet : ExposedCorners s.vertexMatrix C)
    {t : ℝ} (nonnegative : 0≤t) :
    let P := coordinateMatrix (s.cloud G o.corners o.marks false t) x
    ∃ r : ℝ, 0<r ∧ r • P ∈ convexHull ℝ (s.vertexMatrix '' C) ∧
      (∀ a : ℝ, r<a → a • P ∉ convexHull ℝ (Set.range s.vertexMatrix)) := by
  intro P
  obtain ⟨w,on,off⟩ := facet
  let F := markedSet G o.marks.skeleton
  let W := boundaryWeights G F x
  let S := {u : V | 0<W u}
  let raw := coefficients G o.marks false t * coordinateMatrix (s.cornerPoint o.corners)
  let H := convexHull ℝ (s.vertexMatrix '' C)
  let L : Lens.Vec →ₗ[ℝ] ℝ := {
    toFun z := dotProduct z w
    map_add' _ _ := add_dotProduct _ _ _
    map_smul' _ _ := smul_dotProduct _ _ _ }
  have mark : F=Set.range o.vertex := o.subdivision_support (polyhedral_marks s k o)
  have atPin (z) : raw (o.vertex z)=coordinateMatrix (s.cloud G o.corners o.marks false t) (o.vertex z) :=
    funext (fun c => (cloud_at_pin o false t (show o.vertex z ∈ F from mark ▸ ⟨z,rfl⟩) c).symm)
  have vertex (a) (h : a∈C) : s.vertexMatrix a∈H := subset_convexHull ℝ _ ⟨a,h,rfl⟩
  have decompose (u : S) : ∃ z ∈ H, ∃ h : ℝ, 0<h ∧ L z=1 ∧ raw u.val=h • z := by
    obtain ⟨z,within,eq⟩ := source u.val u.property
    rw [←eq,atPin]
    obtain a|⟨e,j⟩ := z
    · refine ⟨s.vertexMatrix a,vertex a within,1,zero_lt_one,on a within,?_⟩
      change coordinateMatrix (s.cloud G o.corners o.marks false t) (o.corners a)=_
      funext c; fin_cases c <;> simp [coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]
    · obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
      have ha := within a (ends ▸ Sym2.mem_mk_left ..)
      have hb := within b (ends ▸ Sym2.mem_mk_right ..)
      let m := (1/2:ℝ) • s.vertexMatrix a + (1/2:ℝ) • s.vertexMatrix b
      have middle : m∈H := (convex_convexHull ℝ _) (vertex a ha) (vertex b hb)
        (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
      refine ⟨m,middle,1+t,by linarith,?_,?_⟩
      · change L ((1/2:ℝ) • _+(1/2:ℝ) • _)=1
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show L (s.vertexMatrix a)=1 from on a ha,show L (s.vertexMatrix b)=1 from on b hb]
        norm_num
      · have mid := o.cloud_incidence_midpoint t (e,j) ends
        change coordinateMatrix (s.cloud G o.corners o.marks false t) (o.midVertex (e,j))=_
        funext c; fin_cases c <;> simp [coordinateMatrix,Solid.vertexMatrix,mid,point,m] <;> ring
  choose z member h positive level coords using decompose
  let weight (u : S) := W u.val*h u
  have vanish (u : V) (hu : u ∉ S) : W u=0 :=
    le_antisymm (le_of_not_gt hu) (hitLimit_nonneg (transition_stochastic G) _ _ x u)
  have expansion : P=∑ u : S, weight u • z u := by
    rw [show P=harmonicPlacement G F raw x from cloud_as_harmonic o false t x]
    change ∑ u : V, W u • raw u=_
    rw [←sum_restrict_to_pins S (fun u => W u • raw u) (fun u outside => by simp [vanish u outside])]
    exact Finset.sum_congr rfl (fun u _ => by rw [coords,smul_smul])
  let total := ∑ u, weight u
  have mass : L P=total := by
    rw [expansion,map_sum]
    simp only [map_smul,smul_eq_mul,level,mul_one,total]
  have pos : 0<total := (show (0:ℝ)<1 by norm_num).trans_le (mass ▸ positive_face_height o three source on nonnegative)
  have center : Finset.univ.centerMass weight z∈H := (convex_convexHull ℝ _).centerMass_mem
    (fun u _ => (mul_pos u.property (positive u)).le) pos (fun u _ => member u)
  refine ⟨total⁻¹,inv_pos.mpr pos,?_,?_⟩
  · rw [expansion]
    exact center
  · have bound : convexHull ℝ (Set.range s.vertexMatrix) ⊆ {v | L v≤1} := by
      apply convexHull_min _ (convex_halfSpace_le L.isLinear 1)
      rintro _ ⟨i,rfl⟩
      by_cases hi : i∈C
      · exact (on i hi).le
      · exact (off i hi).le
    intro a greater inside
    have upper := bound inside
    change L (a • P)≤1 at upper
    rw [map_smul,smul_eq_mul,mass] at upper
    have strict := mul_lt_mul_of_pos_right greater pos
    rw [inv_mul_cancel₀ pos.ne'] at strict
    exact (not_lt_of_ge upper) strict

theorem supported_on_some_facet (o : Occurrence G K) (small : k≤1)
    (faces : PlaneSubdivisionFaces) (whitney : WhitneyPolyhedralFaces) (original : WhitneyOriginalFaces)
    (planar : Planar G.graph) (x : V) : ∃ C, o.SupportedOver C x ∧ ExposedCorners s.vertexMatrix C := by
  obtain ⟨p,draw⟩ := planar
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · have sub := original_skeleton o draw
    have embed : Drawing s.graph (p ∘ o.corners) := restrict_drawing o.corners (fun h => sub.edges h) draw
    obtain ⟨m,⟨map⟩⟩ := original s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges _ embed
    obtain ⟨i,_,support⟩ := covers_original o draw map x
    exact ⟨_,support,map.exposed i⟩
  · obtain ⟨m,⟨map⟩⟩ := single_face_map o faces draw
    obtain ⟨i,_,support⟩ := covers_by_faces o (by decide) draw map x
    have sub : Drawing (subdivision s.graph 1) (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
    exact ⟨_,support,single_exposed sub map whitney i⟩

theorem small_cloud_nonzero (o : Occurrence G K) (small : k≤1) (three : ThreeConnected G.graph)
    (faces : PlaneSubdivisionFaces) (whitney : WhitneyPolyhedralFaces) (original : WhitneyOriginalFaces)
    (planar : Planar G.graph) {t : ℝ} (nonnegative : 0≤t) (x : V) :
    s.cloud G o.corners o.marks false t x≠0 := by
  obtain ⟨C,source,w,level,_⟩ := supported_on_some_facet o small faces whitney original planar x
  have pos := positive_face_height o three source level nonnegative
  intro zero
  have flat : coordinateMatrix (s.cloud G o.corners o.marks false t) x=0 := by
    funext j; fin_cases j <;> simp [coordinateMatrix,zero]
  rw [flat,zero_dotProduct] at pos
  exact (by norm_num : ¬(1:ℝ)≤0) pos

end PlanarWL.Article
