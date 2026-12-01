import PlanarWL.PolyhedralAxisModels

/-! Identificación de las caras del mapa de Whitney con las caras de
las tablas. Las dos normales tabuladas en una arista generan el plano
ortogonal a ella. La condición de soporte selecciona una de las dos
cuando la cara expuesta tiene al menos tres esquinas. -/

namespace PlanarWL.Article

open Core Core.AxisData Submodule Module
open scoped Classical InnerProductSpace

private structure FaceSupport {B : Type} (P : B → Euclidean3) (F : Finset B) (n : Euclidean3) (h : ℝ) : Prop where
  on : ∀ i∈F, ⟪n,P i⟫_ℝ=h
  off : ∀ i∉F, ⟪n,P i⟫_ℝ<h

private theorem FaceSupport.bound {B : Type} {P : B → Euclidean3} {F : Finset B} {n h}
    (s : FaceSupport P F n h) (i : B) : ⟪n,P i⟫_ℝ≤h := by
  by_cases hi : i∈F
  · exact (s.on i hi).le
  · exact (s.off i hi).le

private theorem table_support {s : Solid} (f : Facet s) (checked : supports s f = true) :
    let n := exactSpatial f.normal
    let h := eval (exactDot f.normal (s.coords f.pivot))
    2<f.corners.card ∧ 0<h ∧ FaceSupport (spatialVertex s) f.corners n h := by
  intro n h
  obtain ⟨_,card,pos,check⟩ := of_decide_eq_true checked
  refine ⟨card,positive_real pos,⟨?_,?_⟩⟩
  · intro j hj
    change ⟪exactSpatial f.normal,exactSpatial (s.coords j)⟫_ℝ=h
    rw [exact_inner]
    apply congrArg eval
    simpa only [if_pos hj] using (show (if j∈f.corners then _ else _) from check j)
  · intro j hj
    change ⟪exactSpatial f.normal,exactSpatial (s.coords j)⟫_ℝ<h
    rw [exact_inner]
    apply sub_pos.mp
    rw [←eval_sub]
    apply positive_real
    simpa only [if_neg hj] using (show (if j∈f.corners then _ else _) from check j)

private theorem incident_normals_span {v u n w : Euclidean3} (v0 : v≠0) (un : u≠0) (ind : n∉span ℝ {u})
    (orthU : ⟪u,v⟫_ℝ=0) (orthN : ⟪n,v⟫_ℝ=0) (orthW : ⟪w,v⟫_ℝ=0) :
    ∃ α β : ℝ, w=α • u+β • n := by
  let D := (span ℝ {v})ᗮ
  let J := span ℝ {u} ⊔ span ℝ {n}
  have subset : J≤D := sup_le
    (span_le.mpr (Set.singleton_subset_iff.mpr (mem_orthogonal_singleton_iff_inner_left.mpr orthU)))
    (span_le.mpr (Set.singleton_subset_iff.mpr (mem_orthogonal_singleton_iff_inner_left.mpr orthN)))
  have strict : span ℝ {u}<J := lt_of_le_of_ne le_sup_left (fun eq => ind (eq ▸
    (show n∈J from (show span ℝ {n}≤J from le_sup_right) (mem_span_singleton_self n))))
  have lower := Submodule.finrank_lt_finrank_of_lt strict
  rw [finrank_span_singleton un] at lower
  have size := (span ℝ {v}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton v0,show finrank ℝ Euclidean3=3 by simp] at size
  change 1+finrank ℝ D=3 at size
  have eq := Submodule.eq_of_le_of_finrank_le subset (by omega)
  have mem : w∈J := eq ▸ (mem_orthogonal_singleton_iff_inner_left.mpr orthW : w∈D)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp mem
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp ha
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hb
  exact ⟨α,β,e.symm⟩

private theorem choose_incident_face {B : Type} [DecidableEq B] {P : B → Euclidean3}
    {C F H : Finset B} {a b : B} (sep : P a≠P b)
    (af : a∈F) (bf : b∈F) (ah : a∈H) (bh : b∈H) (ac : a∈C) (bc : b∈C)
    (many : 2<C.card) (few : (F∩H).card≤2) (manyF : 2<F.card) (manyH : 2<H.card)
    {u n w : Euclidean3} {l m : ℝ} (pl : 0<l)
    (f : FaceSupport P F u l) (g : FaceSupport P H n m) (c : FaceSupport P C w 1) :
    (C=F ∧ ∃ r : ℝ, r≠0 ∧ w=r • u) ∨ (C=H ∧ ∃ r : ℝ, r≠0 ∧ w=r • n) := by
  obtain ⟨d,df,dout⟩ := Finset.exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt few manyF)
  obtain ⟨e,eh,eout⟩ := Finset.exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt few manyH)
  have dh : d∉H := fun h => dout (Finset.mem_inter.mpr ⟨df,h⟩)
  have ef : e∉F := fun h => eout (Finset.mem_inter.mpr ⟨h,eh⟩)
  have ind : n∉span ℝ {u} := by
    rintro fixed
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp fixed
    have first := g.on a ah
    have last := g.off d dh
    rw [real_inner_smul_left,f.on a af] at first
    rw [real_inner_smul_left,f.on d df] at last
    linarith
  have un : u≠0 := by
    intro z
    have v := f.on a af
    simp [z] at v
    linarith
  obtain ⟨α,β,comb⟩ := incident_normals_span (sub_ne_zero.mpr sep) un ind
    (by rw [inner_sub_right,f.on a af,f.on b bf,sub_self])
    (by rw [inner_sub_right,g.on a ah,g.on b bh,sub_self])
    (by rw [inner_sub_right,c.on a ac,c.on b bc,sub_self])
  let U (i : B) := ⟪u,P i⟫_ℝ
  let N (i : B) := ⟪n,P i⟫_ℝ
  let W (i : B) := ⟪w,P i⟫_ℝ
  have linear (i) : W i = α*U i+β*N i := by simp only [W,U,N,comb,inner_add_left,real_inner_smul_left]
  have atA := linear a
  change ⟪w,P a⟫_ℝ=α*⟪u,P a⟫_ℝ+β*⟪n,P a⟫_ℝ at atA
  rw [c.on a ac,f.on a af,g.on a ah] at atA
  have nonnegA : 0≤α := by
    have le := c.bound e
    change W e≤1 at le
    rw [linear,show N e=m from g.on e eh] at le
    apply nonneg_of_mul_nonneg_left (b:=l-U e) _ (sub_pos.mpr (f.off e ef))
    linarith only [le,atA]
  have nonnegB : 0≤β := by
    have le := c.bound d
    change W d≤1 at le
    rw [linear,show U d=l from f.on d df] at le
    apply nonneg_of_mul_nonneg_left (b:=m-N d) _ (sub_pos.mpr (g.off d dh))
    linarith only [le,atA]
  have same {S : Finset B} {v : Euclidean3} {h r : ℝ} (pos : 0<r) (eq : w=r • v) (sh : FaceSupport P S v h)
      (ha : a∈S) : C=S := by
    have pivot := c.on a ac
    rw [eq,real_inner_smul_left,sh.on a ha] at pivot
    ext i
    constructor
    · intro hi
      apply Classical.byContradiction
      intro off
      have this := c.on i hi
      rw [eq,real_inner_smul_left] at this
      linarith only [mul_lt_mul_of_pos_left (sh.off i off) pos,this,pivot]
    · intro hi
      apply Classical.byContradiction
      intro off
      have this := c.off i off
      rw [eq,real_inner_smul_left,sh.on i hi] at this
      linarith
  rcases nonnegA.eq_or_lt with za|pa
  · have pw : w=β • n := by simpa only [←za,zero_smul,zero_add] using comb
    have pb : 0<β := lt_of_le_of_ne nonnegB (by intro zb; simp [←za,←zb] at atA)
    exact Or.inr ⟨same pb pw g ah,β,pb.ne',pw⟩
  rcases nonnegB.eq_or_lt with zb|pb
  · have pw : w=α • u := by simpa only [←zb,zero_smul,add_zero] using comb
    exact Or.inl ⟨same pa pw f af,α,pa.ne',pw⟩
  have incl : C⊆F∩H := by
    intro i hi
    have val := linear i
    rw [show W i=1 from c.on i hi] at val
    apply Finset.mem_inter.mpr
    constructor
    · apply Classical.byContradiction
      intro bad
      have h₁ : α*U i < α*l := mul_lt_mul_of_pos_left (f.off i bad) pa
      have h₂ : β*N i ≤ β*m := mul_le_mul_of_nonneg_left (g.bound i) nonnegB
      linarith
    · apply Classical.byContradiction
      intro bad
      have h₁ : α*U i ≤ α*l := mul_le_mul_of_nonneg_left (f.bound i) nonnegA
      have h₂ : β*N i < β*m := mul_lt_mul_of_pos_left (g.off i bad) pb
      linarith
  exact (not_lt_of_ge (Finset.card_le_card incl) (lt_of_le_of_lt few many)).elim

/-- Dos caras certificadas que comparten una arista agotan las caras expuestas
de al menos tres vértices incidentes con esa arista. -/
theorem exposed_at_certified_edge {s : Solid} (F H : Facet s)
    (first : supports s F = true) (second : supports s H = true)
    (few : (F.corners ∩ H.corners).card ≤ 2) {a b : Fin s.order} (ab : a ≠ b)
    (af : a ∈ F.corners) (bf : b ∈ F.corners) (ah : a ∈ H.corners) (bh : b ∈ H.corners)
    {C : Finset (Fin s.order)} (ac : a ∈ C) (bc : b ∈ C) (many : 2 < C.card)
    {w : Lens.Vec} (on : ∀ i ∈ C, dotProduct (s.vertexMatrix i) w = 1)
    (off : ∀ i ∉ C, dotProduct (s.vertexMatrix i) w < 1) : C = F.corners ∨ C = H.corners := by
  obtain ⟨nf,pos,f⟩ := table_support F first
  obtain ⟨nh,_,h⟩ := table_support H second
  have c : FaceSupport (spatialVertex s) C (spatialNormal w) 1 := ⟨
    fun i hi => (spatialNormal_score w i).trans (on i hi),
    fun i hi => (spatialNormal_score w i).trans_lt (off i hi)⟩
  exact (choose_incident_face ((spatialVertex_injective s).ne ab) af bf ah bh ac bc many few
    nf nh pos f h c).imp And.left And.left

theorem listed_whitney_facet {s : Solid} (active : s.usesCornerPaths=false) (cycle : FacetCycle s.graph)
    {w : Lens.Vec} (on : ∀ i∈Set.range cycle.corner, dotProduct (s.vertexMatrix i) w=1)
    (off : ∀ i∉Set.range cycle.corner, dotProduct (s.vertexMatrix i) w<1) :
    ∃ j : Fin (faceCount s), Set.range cycle.corner=↑(facet s j).corners ∧
      ∃ r : ℝ, r≠0 ∧ spatialNormal w=r • exactSpatial (facet s j).normal := by
  let C := Finset.univ.map cycle.corner
  have range : (↑C : Set (Fin s.order))=Set.range cycle.corner := by simp [C]
  let a := cycle.corner 0
  let b := cycle.corner (0+1)
  have edge : s.graph.Adj a b := cycle.step 0
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp ((checked_faces s active).2.2 a b edge)
  obtain ⟨ai,bi⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨aj,bj⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨ci,pi,fi⟩ := table_support _ ((checked_faces s active).1 i)
  obtain ⟨cj,_,fj⟩ := table_support _ ((checked_faces s active).1 j)
  have contains (k) : cycle.corner k∈C := Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have card : 2<C.card := by simpa only [C,Finset.card_map,Finset.card_univ,ZMod.card] using cycle.size
  have supp : FaceSupport (spatialVertex s) C (spatialNormal w) 1 := ⟨
    fun k hk => (spatialNormal_score w k).trans (on k (range ▸ hk)),
    fun k hk => (spatialNormal_score w k).trans_lt (off k (fun h => hk (show k∈(↑C : Set _) by rw [range]; exact h)))⟩
  rcases choose_incident_face ((spatialVertex_injective s).ne edge.ne) ai bi aj bj (contains 0) (contains (0+1))
    card ((checked_faces s active).2.1 i j diff) ci cj pi fi fj supp with ⟨eq,r,nz,dir⟩|⟨eq,r,nz,dir⟩
  · exact ⟨i,range.symm.trans (congrArg _ eq),r,nz,dir⟩
  · exact ⟨j,range.symm.trans (congrArg _ eq),r,nz,dir⟩

end PlanarWL.Article
