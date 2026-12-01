import PlanarWL.PolyhedralAlignments
import Mathlib.Analysis.Convex.Between

/-! Las direcciones de los vértices adicionales, secciones 6 y 7. La
fila de primer impacto reconoce las esquinas de su soporte facial,
incluidos los extremos de cada intermedio con peso positivo. -/

namespace PlanarWL.Article

open Core Matrix PolyhedralPins Tutte
open scoped Classical InnerProductSpace
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
local notation "K" => subdivision s.graph k

private theorem weight_agrees (m : Marks) : Agrees G G
    (boundaryWeights G (markedSet G m.skeleton)) (boundaryWeights G (markedSet G m.skeleton)) := by
  apply hitLimit_agrees (transition_agrees G G)
  · intro x y u v h; exact congrArg m.skeleton (profile_right_endpoint h)
  · intro x y u v h; exact congrArg m.skeleton (profile_right_endpoint (profile_reverse h))

def Occurrence.contactCorners (o : Occurrence G K) (x : V) : Set (Fin s.order) :=
  {i | ∃ u, 0<boundaryWeights G (markedSet G o.marks.skeleton) x u ∧
    (u=o.corners i ∨ 0 < incidence G o.marks u (o.corners i))}

private theorem contact_color (o : Occurrence G K) {x : V} {i j : Fin s.order}
    (same : profile G x (o.corners i)=profile G x (o.corners j))
    (member : i∈o.contactCorners x) : j∈o.contactCorners x := by
  obtain ⟨u,pos,ends⟩ := member
  obtain ⟨e,pairs⟩ := match_witnesses same
  obtain ⟨one,two⟩ := pairs u
  exact ⟨e u,(weight_agrees o.marks one) ▸ pos,ends.imp (profile_diagonal two).mp
    (fun h => (incidence_agrees G G o.marks two) ▸ h)⟩

theorem contactCorners_on_face (o : Occurrence G K) {x : V} {C : Set (Fin s.order)}
    (source : o.SupportedOver C x) : o.contactCorners x ⊆ C := by
  rintro i ⟨u,pos,ends⟩
  obtain ⟨z,on,rfl⟩ := source u pos
  obtain a|mid := z
  · rcases ends with eq|positive
    · exact o.corners.injective eq ▸ on
    · have off := o.middle_off_corner (polyhedral_marks s k o) a
      change 0 < incidence G o.marks (o.corners a) (o.corners i) at positive
      simp [incidence,indicator,off] at positive
  · rcases ends with eq|positive
    · exact (o.mid_off mid i eq).elim
    · have inc : o.marks.incident (profile G (o.midVertex mid) (o.corners i)) := by
        by_contra h
        change 0 < incidence G o.marks (o.midVertex mid) (o.corners i) at positive
        simp [incidence,indicator,h] at positive
      exact on i (((polyhedral_marks s k o).2.2 mid i).mp inc)

/-- Un soporte facial de un vértice adicional contiene tres esquinas, o
contiene exactamente los extremos de una arista con intermedio. -/
theorem contactCorners_three_or_edge (o : Occurrence G K) (three : ThreeConnected G.graph)
    {x : V} (off : x∉markedSet G o.marks.skeleton) {C : Set (Fin s.order)}
    (source : o.SupportedOver C x) (facet : ExposedCorners s.vertexMatrix C) :
    (∃ a b c, a∈o.contactCorners x ∧ b∈o.contactCorners x ∧ c∈o.contactCorners x ∧ a≠b ∧ a≠c ∧ b≠c) ∨
    ∃ (w : s.graph.edgeSet × Fin k) (a b : Fin s.order), w.1.val=s(a,b) ∧ o.contactCorners x={a,b} := by
  let F := markedSet G o.marks.skeleton
  let v : {i // i∉F} := ⟨x,off⟩
  let T := contacts G.graph (patchSet G.graph F v)
  let m := polyhedral_marks s k o
  have pos (u : V) : 0<boundaryWeights G F x u ↔ u∈T := hit_pos_iff_patch_contact G v u
  have corner (i) (h : o.corners i∈T) : i∈o.contactCorners x := ⟨_,(pos _).mpr h,Or.inl rfl⟩
  obtain ⟨i,miss⟩ := facet_misses_corner facet
  have pin : o.corners i∈F := Or.inl ((m.1 _).mpr ⟨i,rfl⟩)
  have count := three_contacts three (A:=patchSet G.graph F v)
    ⟨x,off,.refl _⟩ (y:=o.corners i) (fun h => h.choose pin)
    (fun hit => miss (contactCorners_on_face o source (corner i hit)))
  obtain ⟨u,v',w,hu,hv,hw,uv,uw,vw⟩ := Finset.two_lt_card_iff.mp count
  have inT (b : V) (h : b∈T.toFinite.toFinset) : b∈T := (Set.Finite.mem_toFinset _).mp h
  by_cases middle : ∃ mid, o.midVertex mid∈T
  · obtain ⟨mid,hit⟩ := middle
    obtain ⟨a,b,ends⟩ : ∃ a b, mid.1.val=s(a,b) := Sym2.inductionOn mid.1.val fun a b => ⟨a,b,rfl⟩
    have ab : a≠b := (show s.graph.Adj a b from (show s(a,b)∈s.graph.edgeSet from ends ▸ mid.1.property)).ne
    have included (i) (hi : i=a ∨ i=b) : i∈o.contactCorners x := by
      refine ⟨o.midVertex mid,(pos _).mpr hit,Or.inr ?_⟩
      rw [o.incidence_ends m mid ends]
      rcases hi with rfl|rfl <;> simp [indicator]
    have ha := included a (Or.inl rfl)
    have hb := included b (Or.inr rfl)
    by_cases extra : ∃ c∈o.contactCorners x, c≠a ∧ c≠b
    · obtain ⟨c,hc,ca,cb⟩ := extra
      exact Or.inl ⟨a,b,c,ha,hb,hc,ab,ca.symm,cb.symm⟩
    · refine Or.inr ⟨mid,a,b,ends,?_⟩
      ext i
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨fun h => Classical.byContradiction (fun ne => extra ⟨i,h,not_or.mp ne⟩),included i⟩
  · have orig (z) (hz : z∈T) : ∃ i, o.corners i=z := by
      have marked : z∈markedSet G o.marks.skeleton := patch_contacts_subset v hz
      obtain ⟨i|mid,h⟩ := (o.subdivision_support m) ▸ marked
      · exact ⟨i,h⟩
      · change o.midVertex mid=z at h
        exact (middle ⟨mid,by rwa [h]⟩).elim
    obtain ⟨a,rfl⟩ := orig u (inT _ hu)
    obtain ⟨b,rfl⟩ := orig v' (inT _ hv)
    obtain ⟨c,rfl⟩ := orig w (inT _ hw)
    exact Or.inl ⟨a,b,c,corner _ (inT _ hu),corner _ (inT _ hv),corner _ (inT _ hw),
      fun h => uv (congrArg o.corners h),fun h => uw (congrArg o.corners h),fun h => vw (congrArg o.corners h)⟩

noncomputable def spatialNormal (w : Lens.Vec) : Euclidean3 := (WithLp.equiv 2 _).symm w

theorem spatialNormal_score (w : Lens.Vec) (i : Fin s.order) :
    ⟪spatialNormal w,spatialVertex s i⟫_ℝ=dotProduct (s.vertexMatrix i) w := by
  rw [PiLp.inner_apply]
  simp [spatialVertex,euclideanPoint,Solid.vertexMatrix,coordinateMatrix,point,spatialNormal,dotProduct,Fin.sum_univ_three]

private theorem corner_not_between {a b c : Fin s.order} (ab : a≠b) (cb : c≠b) :
    ¬ Wbtw ℝ (spatialVertex s a) (spatialVertex s b) (spatialVertex s c) := by
  obtain ⟨w,strict⟩ := s.polytopeModel.vertices b
  let L := innerSL ℝ (spatialNormal w)
  let h := dotProduct (s.vertexMatrix b) w
  have lv (j) : L (spatialVertex s j)=dotProduct (s.vertexMatrix j) w := spatialNormal_score w j
  have openSide := convex_halfSpace_lt (f:=L.toLinearMap) L.toLinearMap.isLinear h
  intro between
  have bad := openSide.segment_subset (show L (spatialVertex s a)<h from (lv a) ▸ strict a ab)
    (show L (spatialVertex s c)<h from (lv c) ▸ strict c cb) between.mem_segment
  change L (spatialVertex s b)<h at bad
  rw [lv b] at bad
  exact (lt_irrefl h) bad

/-- Tres esquinas distintas de una faceta generan el espacio lineal.
Ninguna puede estar entre las otras dos y la forma de la cara vale uno. -/
private theorem face_triple_span {a b c : Fin s.order} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (n : Euclidean3) (on : ∀ i∈({a,b,c} : Finset _), ⟪n,spatialVertex s i⟫_ℝ=1) :
    Submodule.span ℝ (Set.range ![spatialVertex s a,spatialVertex s b,spatialVertex s c])=⊤ := by
  let p := ![spatialVertex s a,spatialVertex s b,spatialVertex s c]
  have aff : AffineIndependent ℝ p := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro line
    rcases line.wbtw_or_wbtw_or_wbtw with h|h|h
    · exact corner_not_between ab bc.symm h
    · exact corner_not_between bc ac h
    · exact corner_not_between ac.symm ab.symm h
  have ones (i : Fin 3) : ⟪n,p i⟫_ℝ=1 := by
    fin_cases i <;> first | exact on a (by simp) | exact on b (by simp) | exact on c (by simp)
  have lin : LinearIndependent ℝ p := by
    apply Fintype.linearIndependent_iff.mpr
    intro w sum i
    have zero : ∑ j, w j=0 := by
      simpa only [inner_sum,real_inner_smul_right,ones,mul_one,inner_zero_right] using
        congrArg (fun v => ⟪n,v⟫_ℝ) sum
    apply (affineIndependent_iff_of_fintype ℝ p).mp aff w zero _ i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ zero (0 : Euclidean3),
      Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub,sub_zero] using sum
  exact lin.span_eq_top_of_card_eq_finrank' (by simp)

private theorem contact_fixed_direction (o : Occurrence G K) (izm : IzmestievPolarVolume) (t : ℝ)
    (inject : Function.Injective (s.cloud G o.corners o.marks false t)) (x : V)
    (nz : s.cloud G o.corners o.marks false t x≠0) (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false t))
    (n : Euclidean3) (fixed : ∀ g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3,
      (∀ i∈o.contactCorners x, ∃ j∈o.contactCorners x, g (spatialVertex s i)=spatialVertex s j) → g n=n) :
    ∃ r : ℝ, r • euclideanPoint (s.cloud G o.corners o.marks false t x)=n := by
  let P := s.cloud G o.corners o.marks false t
  have m := polyhedral_marks s k o
  obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
  apply fixed_direction_on_root_axis x nz (s.cloud_gram o.corners o.marks false t hess o.cornerEdge m.1 (o.cornerEdge_iff m)) noMirror
  intro y z same
  obtain ⟨σ,g,_,sends,row,act,_,_⟩ := polyhedral_row_alignment o izm false t inject nz (profile_reverse same)
  have stays : g n=n := by
    apply fixed g
    intro i hi
    have diag := profile_right_endpoint (row (o.corners i))
    have marked := (m.1 _).mpr (Set.mem_range_self i)
    obtain ⟨j,atCorner⟩ := (m.1 _).mp (diag ▸ marked)
    change o.corners j=σ (o.corners i) at atCorner
    refine ⟨j,contact_color o (atCorner ▸ row (o.corners i)) hi,?_⟩
    have effect := act (o.corners i)
    rw [←atCorner,o.cloud_corner,o.cloud_corner] at effect
    exact effect
  have eq := g.inner_map_map n (euclideanPoint (P y))
  dsimp only [P] at eq
  rw [stays,act,sends] at eq
  exact eq.symm

theorem minor_of_scaled {x y : Point3} {r : ℝ} (eq : r • euclideanPoint x=euclideanPoint y) :
    RowFrame.minor x y=0 ∧ RowFrame.minor y x=0 := by
  simp only [RowFrame.minor,←euclideanPoint_inner,←eq,real_inner_smul_left,real_inner_smul_right]
  constructor <;> ring

/-- Si la fila admite más de una ambigüedad especular, el vértice
adicional está en la recta de un intermedio de su arista, o en la normal
de su propia cara. En el núcleo sin subdividir solo queda la normal. -/
theorem extra_on_mid_or_face_normal (o : Occurrence G K) (three : ThreeConnected G.graph)
    (izm : IzmestievPolarVolume) (t : ℝ) (inject : Function.Injective (s.cloud G o.corners o.marks false t))
    {x : V} (off : x∉markedSet G o.marks.skeleton) (nz : s.cloud G o.corners o.marks false t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false t)) {C : Set (Fin s.order)}
    (source : o.SupportedOver C x) (facet : ExposedCorners s.vertexMatrix C)
    {w : Lens.Vec} (height : ∀ i∈C, dotProduct (s.vertexMatrix i) w=1) :
    let P := s.cloud G o.corners o.marks false t
    (∃ mid : s.graph.edgeSet × Fin k, RowFrame.minor (P (o.midVertex mid)) (P x)=0) ∨
      (∃ r : ℝ, r • euclideanPoint (P x)=spatialNormal w) := by
  intro P
  have within := contactCorners_on_face o source
  have on (i) (hi : i∈o.contactCorners x) : ⟪spatialNormal w,spatialVertex s i⟫_ℝ=1 :=
    (spatialNormal_score w i).trans (height i (within hi))
  rcases contactCorners_three_or_edge o three off source facet with ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩|⟨mid,a,b,ends,pair⟩
  · apply Or.inr
    apply contact_fixed_direction o izm t inject x nz noMirror
    intro g maps
    let n := spatialNormal w
    let A := ![spatialVertex s a,spatialVertex s b,spatialVertex s c]
    have selected (i) (h : i∈({a,b,c} : Finset _)) : i∈o.contactCorners x := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    have basis := face_triple_span ab ac bc n (fun i hi => on i (selected i hi))
    have images (i) (hi : i∈o.contactCorners x) : ⟪g.symm n,spatialVertex s i⟫_ℝ=⟪n,spatialVertex s i⟫_ℝ := by
      obtain ⟨j,hj,eq⟩ := maps i hi
      have gr := g.inner_map_map (g.symm n) (spatialVertex s i)
      rw [g.apply_symm_apply,eq] at gr
      exact gr.symm.trans ((on j hj).trans (on i hi).symm)
    let M := (innerSL ℝ (g.symm n)).toLinearMap-(innerSL ℝ n).toLinearMap
    have atA (i : Fin 3) : M (A i)=0 := by
      change ⟪g.symm n,A i⟫_ℝ-⟪n,A i⟫_ℝ=0
      apply sub_eq_zero.mpr
      fin_cases i <;> first | exact images a ha | exact images b hb | exact images c hc
    have all : (⊤ : Submodule ℝ Euclidean3)≤LinearMap.ker M := by
      rw [←basis]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact atA i
    have eq : g.symm n=n := by
      apply ext_inner_right ℝ
      intro v
      exact sub_eq_zero.mp (show M v=0 from all (Submodule.mem_top : v∈(⊤ : Submodule ℝ Euclidean3)))
    exact (congrArg g eq).symm.trans (g.apply_symm_apply n)
  · let A := spatialVertex s a
    let B := spatialVertex s b
    have ab : a≠b := (show s.graph.Adj a b from (show s(a,b)∈s.graph.edgeSet from ends ▸ mid.1.property)).ne
    have different : A≠B := by
      intro eq
      obtain ⟨n,strict⟩ := s.polytopeModel.vertices a
      have same := congrArg (fun v => ⟪spatialNormal n,v⟫_ℝ) eq
      change ⟪spatialNormal n,spatialVertex s a⟫_ℝ=⟪spatialNormal n,spatialVertex s b⟫_ℝ at same
      rw [spatialNormal_score,spatialNormal_score] at same
      exact (strict b ab.symm).ne same.symm
    obtain ⟨r,fix⟩ := contact_fixed_direction o izm t inject x nz noMirror (A+B) (by
      intro g maps
      have image (i) (hi : i∈o.contactCorners x) : g (spatialVertex s i)=A ∨ g (spatialVertex s i)=B := by
        obtain ⟨j,hj,h⟩ := maps i hi
        rw [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
        rcases hj with rfl|rfl
        · exact Or.inl h
        · exact Or.inr h
      have first := image a (by rw [pair]; simp)
      have last := image b (by rw [pair]; simp)
      change g A=A ∨ g A=B at first
      change g B=A ∨ g B=B at last
      rw [map_add]
      rcases first with f|f <;> rcases last with l|l
      · exact (different (g.injective (f.trans l.symm))).elim
      · rw [f,l]
      · rw [f,l,add_comm]
      · exact (different (g.injective (f.trans l.symm))).elim)
    have midEq : euclideanPoint (P (o.midVertex mid))=((1+t)/2) • (A+B) := by
      rw [show P (o.midVertex mid)=_ from o.cloud_incidence_midpoint t mid ends]
      ext j; fin_cases j <;> rfl
    apply Or.inl
    exact ⟨mid,(minor_of_scaled (x:=P x) (y:=P (o.midVertex mid)) (r:=((1+t)/2)*r) (by
      rw [MulAction.mul_smul,midEq]
      exact congrArg (((1+t)/2) • ·) fix)).2⟩

/-- En una subdivisión simple o en el núcleo original, toda arista sin
extremo en una recta de clavo tiene sus dos extremos sobre la normal de
la misma cara, salvo que ya haya una raíz especular. -/
theorem polyhedral_pin_ray_cover (o : Occurrence G K) (small : k≤1) (three : ThreeConnected G.graph)
    (faces : PlaneSubdivisionFaces) (whitney : WhitneyPolyhedralFaces) (original : WhitneyOriginalFaces)
    (izm : IzmestievPolarVolume) (planar : Planar G.graph) {t : ℝ} (positive : 0<t)
    (inject : Function.Injective (s.cloud G o.corners o.marks false t)) :
    let P := s.cloud G o.corners o.marks false t
    MirrorPatch G P ∨ PinRayArcCover G (markedSet G o.marks.skeleton) P := by
  intro P
  by_cases mirror : MirrorPatch G P
  · exact Or.inl mirror
  apply Or.inr
  intro x y edge
  let F := markedSet G o.marks.skeleton
  have self (z : V) : RowFrame.minor (P z) (P z)=0 := by unfold RowFrame.minor; ring
  by_cases hx : x∈F
  · exact Or.inl ⟨x,hx,self x⟩
  by_cases hy : y∈F
  · exact Or.inr (Or.inl ⟨y,hy,self y⟩)
  let u : {i // i∉F} := ⟨x,hx⟩
  let v : {i // i∉F} := ⟨y,hy⟩
  have same := patch_of_reachable (SimpleGraph.Adj.reachable (show (G.graph.induce Fᶜ).Adj u v from edge))
  obtain ⟨C,sx,facet⟩ := supported_on_some_facet o small faces whitney original planar x
  have sy : o.SupportedOver C y := by
    intro z pos
    apply sx z
    exact (hit_pos_iff_patch_contact G u z).mpr (same ▸ (hit_pos_iff_patch_contact G v z).mp pos)
  obtain ⟨w,height,less⟩ := facet
  have nz := small_cloud_nonzero o small three faces whitney original planar positive.le
  have classify (z : V) (off : z∉F) (over : o.SupportedOver C z) :=
    extra_on_mid_or_face_normal o three izm t inject off (nz z) mirror over ⟨w,height,less⟩ height
  have pin (m : s.graph.edgeSet × Fin k) : o.midVertex m∈F :=
    Or.inr (o.middle_at (polyhedral_marks s k o) m)
  rcases classify x hx sx with ⟨m,line⟩|⟨r,rx⟩
  · exact Or.inl ⟨_,pin m,line⟩
  rcases classify y hy sy with ⟨m,line⟩|⟨q,qy⟩
  · exact Or.inr (Or.inl ⟨_,pin m,line⟩)
  have wn : spatialNormal w≠0 := by
    intro zero
    have flat : w=0 := (WithLp.equiv 2 _).symm.injective zero
    have bound := positive_face_height o three sx height positive.le
    norm_num [flat] at bound
  have qnz : q≠0 := fun zero => wn (qy.symm.trans (by rw [zero,zero_smul]))
  apply Or.inr ∘ Or.inr
  apply (minor_of_scaled (r:=q⁻¹*r) ?_).1
  change (q⁻¹*r) • euclideanPoint (P x)=euclideanPoint (P y)
  rw [MulAction.mul_smul,rx,←qy,inv_smul_smul₀ qnz]

end PlanarWL.Article
