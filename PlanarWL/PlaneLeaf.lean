import PlanarWL.PlaneEdgeDeletion

/-! En el extremo libre de un segmento, sus dos lados se comunican en
un cuadrado abierto cortado por el segmento. -/

namespace PlanarWL.Tutte.PlaneEuler

open Set Filter Metric PolygonSeparation
open scoped Topology Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

private theorem leaf_model (draw : Drawing G p) {a b : V} (edge : G.Adj a b)
    (leaf : ∀ i, G.Adj a i → i=b) :
    ∀ᶠ y in 𝓝 (p a), y ∈ drawingTrace G p ↔ y ∈ segment ℝ (p a) (p b) := by
  let S := {v : V | v ≠ a}
  let H := G.induce S
  let q (v : S) := p v
  have miss : p a ∉ drawingTrace H q := by
    rintro (⟨v,h⟩|⟨u,v,h,on⟩)
    · exact v.property (draw.1 h)
    · exact no_vertex_in_edge draw (show G.Adj u.1 v.1 from h) _
        (mem_openSegment_of_ne_left_right (draw.1.ne u.property) (draw.1.ne v.property) on)
  filter_upwards [(Fary.trace_closed H q).isOpen_compl.mem_nhds miss] with z hz
  refine ⟨?_,fun h => Or.inr ⟨_,_,edge,h⟩⟩
  rintro (⟨v,rfl⟩|⟨u,v,h,on⟩)
  · by_cases eq : v=a
    · rw [eq]; exact left_mem_segment ℝ _ _
    · exact (hz (Or.inl ⟨⟨v,eq⟩,rfl⟩)).elim
  · by_cases ua : u=a
    · subst u; rwa [←leaf v h]
    by_cases va : v=a
    · subst v; rwa [segment_symm,←leaf u h.symm]
    · exact (hz (Or.inr ⟨⟨u,ua⟩,⟨v,va⟩,h,on⟩)).elim

theorem slit_neighborhood {F : Set Plane} {a b : Plane} (ne : a ≠ b)
    (model : ∀ᶠ z in 𝓝 a, z ∈ F ↔ z ∈ segment ℝ a b) :
    ∃ N : Set Plane, IsOpen N ∧ a ∈ N ∧ IsPreconnected (N \ F) := by
  obtain ⟨v,hv⟩ : ∃ v, Fary.Wood.orient a b v ≠ 0 := by
    by_cases dx : a.1=b.1
    · refine ⟨(a.1+1,a.2),?_⟩
      have dy : a.2 ≠ b.2 := fun h => ne (Prod.ext dx h)
      unfold Fary.Wood.orient; dsimp; intro eq; apply dy; linarith
    · refine ⟨(a.1,a.2+1),?_⟩
      unfold Fary.Wood.orient; dsimp; intro eq; apply dx; linarith
  obtain ⟨chart,ca,cb,_,_⟩ := Fary.Wood.sector_chart hv
  let e := chart.toHomeomorphOfFiniteDimensional
  have ea : e a=0 := ca
  have mapSeg : e '' segment ℝ a b=segment ℝ 0 (1,0) := by
    change chart '' _ = _
    exact (image_segment ℝ chart.toAffineMap a b).trans (by change segment ℝ (chart a) (chart b) = _; rw [ca,cb])
  have localModel : ∀ᶠ y in 𝓝 (0 : Plane), e.symm y ∈ F ↔ y ∈ segment ℝ (0 : Plane) (1,0) := by
    have center : 𝓝 (0 : Plane) = 𝓝 (e a) := congrArg nhds ea.symm
    rw [center]
    have m := e.symm.continuous.continuousAt.tendsto.eventually (show ∀ᶠ z in 𝓝 (e.symm (e a)),
      z ∈ F ↔ z ∈ segment ℝ a b by simpa using model)
    filter_upwards [m] with y hy
    rw [hy,←mapSeg]
    exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩,fun ⟨v,h,eq⟩ => by simpa [←eq] using h⟩
  obtain ⟨r,hr,box⟩ := Metric.mem_nhds_iff.mp localModel
  let t := min r 1
  have ht : 0<t := lt_min hr zero_lt_one
  let W : Set Plane := Ioo (-t) t ×ˢ Ioo (-t) t
  have win : W ⊆ ball 0 r := by
    have eq : W = ball (0 : Plane) t := by
      change W = ball ((0,0) : Plane) t
      rw [←ball_prod_same]; simp [W,Real.ball_eq_Ioo]
    rw [eq]; exact ball_subset_ball (min_le_left _ _)
  let D := {y ∈ W | y.1<0 ∨ y.2≠0}
  have slit {y : Plane} (hy : y ∈ W) : e.symm y ∉ F ↔ y.1<0 ∨ y.2≠0 := by
    have m : e.symm y ∈ F ↔ y ∈ segment ℝ (0:Plane) (1,0) := box (win hy)
    rw [m,segment_iff_height (by norm_num : (0 : Plane).1≠((1,0) : Plane).1)]
    have lt : y.1 ≤ 1 := hy.1.2.le.trans (min_le_right _ _)
    by_cases neg : y.1<0 <;> simp_all [lineHeight,uIcc_of_le (zero_le_one : (0:ℝ)≤1),not_le.mpr]
  have convexW : Convex ℝ W := (convex_Ioo ..).prod (convex_Ioo ..)
  let w : Plane := (-t/2,0)
  have hw : w ∈ D := ⟨⟨⟨by dsimp [w]; linarith,by dsimp [w]; linarith⟩,by exact ⟨neg_lt_zero.mpr ht,ht⟩⟩,
    Or.inl (by dsimp [w]; linarith)⟩
  have star : StarConvex ℝ w D := by
    apply (starConvex_iff_forall_pos hw).mpr
    intro y hy l r hl hr h
    refine ⟨convexW hw.1 hy.1 hl.le hr.le h,?_⟩
    rcases hy.2 with neg|nz
    · left; change l*(-t/2)+r*y.1<0
      exact add_neg (mul_neg_of_pos_of_neg hl (by linarith)) (mul_neg_of_pos_of_neg hr neg)
    · right; change l*0+r*y.2≠0; simpa using mul_ne_zero hr.ne' nz
  refine ⟨e ⁻¹' W,(isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous,?_,?_⟩
  · change e a ∈ W
    rw [ea]; exact ⟨⟨neg_lt_zero.mpr ht,ht⟩,⟨neg_lt_zero.mpr ht,ht⟩⟩
  · have eq : (e ⁻¹' W) \ F = e ⁻¹' D := by
      ext y
      change (e y ∈ W ∧ y ∉ F) ↔ e y ∈ W ∧ _
      exact and_congr_right (fun h => by simpa using slit h)
    rw [eq]
    have path : IsPathConnected D := ⟨w,hw,fun hy => JoinedIn.of_segment_subset (star.segment_subset hy)⟩
    exact e.isPreconnected_preimage.mpr path.isConnected.isPreconnected

/-- Dos caras que alcanzan el interior de una arista con extremo libre
son la misma componente del complemento. -/
theorem same_face_at_leaf (draw : Drawing G p) {a b : V} (edge : G.Adj a b)
    (leaf : ∀ i, G.Adj a i → i=b) {x u v : Plane} (inside : x ∈ openSegment ℝ (p a) (p b))
    (hu : x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ u))
    (hv : x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ v)) :
    connectedComponentIn (drawingTrace G p)ᶜ u = connectedComponentIn (drawingTrace G p)ᶜ v := by
  let F := drawingTrace G p
  let A := openSegment ℝ (p a) (p b)
  have atTip (w) (h : x ∈ frontier (connectedComponentIn Fᶜ w)) : p a ∈ closure (connectedComponentIn Fᶜ w) := by
    have all : A ⊆ frontier (connectedComponentIn Fᶜ w) := fun y hy =>
      (frontier_along_flat (F:=F) (A:=A) (fun _ k => Or.inr ⟨a,b,edge,openSegment_subset_segment _ _ _ k⟩)
        (convex_openSegment (𝕜:=ℝ) _ _).isPreconnected (fun _ k => flat_edge draw edge k) inside hy w).mp h
    exact closure_minimal (all.trans frontier_subset_closure) isClosed_closure
      (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
  obtain ⟨N,op,hn,pre⟩ := slit_neighborhood (draw.1.ne edge.ne) (leaf_model draw edge leaf)
  obtain ⟨y,yn,yu⟩ := mem_closure_iff.mp (atTip u hu) N op hn
  obtain ⟨z,zn,zv⟩ := mem_closure_iff.mp (atTip v hv) N op hn
  have both := pre.subset_connectedComponentIn (show y ∈ N \ F from ⟨yn,connectedComponentIn_subset _ _ yu⟩)
    (show N \ F ⊆ Fᶜ from fun _ h => h.2) (show z ∈ N \ F from ⟨zn,connectedComponentIn_subset _ _ zv⟩)
  exact (connectedComponentIn_eq yu).trans ((connectedComponentIn_eq both).trans (connectedComponentIn_eq zv).symm)

end PlanarWL.Tutte.PlaneEuler
