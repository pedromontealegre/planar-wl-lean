import PlanarWL.ConvexCertificates
import PlanarWL.CoreSymmetry
import PlanarWL.PolarModel
import Mathlib.Analysis.Convex.Combination

/-! Verificación de las hipótesis de Izmestiev para los nueve conjuntos
de coordenadas del artículo. Se comprueba tanto la exposición de las
aristas tabuladas como la exclusión de todos los pares no adyacentes. -/

namespace PlanarWL.Core

open Matrix Filter
open scoped Classical Topology

theorem eval_sub (a b : Coeff) : eval (a-b) = eval a - eval b := by
  simp [eval,sub_mul]
  ring

theorem positive_real {z : Coeff} (h : ConvexCertificate.Positive z) : 0 < eval z := by
  have lo : (223606 : ℝ) ≤ 100000 * Real.sqrt 5 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have hi : 100000 * Real.sqrt 5 ≤ (223607 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  change 0 < 100000 * z.1 + min (223606*z.2) (223607*z.2) at h
  have h₁ : (0:ℝ) < 100000*z.1 + 223606*z.2 := by exact_mod_cast (lt_of_lt_of_le h (add_le_add_left (min_le_left ..) _))
  have h₂ : (0:ℝ) < 100000*z.1 + 223607*z.2 := by exact_mod_cast (lt_of_lt_of_le h (add_le_add_left (min_le_right ..) _))
  unfold eval
  rcases le_or_gt (0 : ℝ) z.2 with sign | sign
  · nlinarith only [h₁,mul_le_mul_of_nonneg_right lo sign]
  · nlinarith only [h₂,mul_le_mul_of_nonpos_right hi sign.le]

private theorem nonnegative_real {z : Coeff} (h : ConvexCertificate.Nonnegative z) : 0 ≤ eval z := by
  rcases h with rfl | pos
  · simp [eval]
  · exact (positive_real pos).le

private def functional (w : Fin 3 → ℝ) (p : Point3) : ℝ :=
  p.1 * w 0 + p.2.1 * w 1 + p.2.2 * w 2

private def determinant (a b c : Point3) : ℝ :=
  a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) + a.2.1 * (b.2.2*c.1-b.1*c.2.2) + a.2.2 * (b.1*c.2.1-b.2.1*c.1)

private theorem eval_det (a b c : ExactPoint) :
    eval (ConvexCertificate.det a b c) = determinant (point a) (point b) (point c) := by
  simp [ConvexCertificate.det,eval_exactDot,ConvexCertificate.cross,determinant,dot3,point,eval_sub,eval_times]

theorem Solid.vertex_det (s : Solid) (a b c : Fin s.order) :
    eval (ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c)) =
      Matrix.det ![s.vertexMatrix a,s.vertexMatrix b,s.vertexMatrix c] := by
  rw [eval_det]
  simp [determinant,Matrix.det_fin_three,Solid.vertexMatrix,coordinateMatrix]
  ring

private theorem cramer (w : Fin 3 → ℝ) (a b c z : Point3) :
    determinant a b c * functional w z =
      determinant z b c * functional w a + determinant a z c * functional w b + determinant a b z * functional w c := by
  unfold determinant functional
  ring

private theorem vertex_apply (s : Solid) (i : Fin s.order) (w : Fin 3 → ℝ) :
    (s.vertexMatrix *ᵥ w) i = functional w (point (s.coords i)) := by
  simp [Solid.vertexMatrix,coordinateMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,functional]

private theorem functional_sub (w : Fin 3 → ℝ) (a b : ExactPoint) :
    functional w (point (a-b)) = functional w (point a) - functional w (point b) := by
  simp [functional,point,eval_sub,sub_mul]
  ring

private def ExposedPair (s : Solid) (i j : Fin s.order) : Prop := ∃ w,
  (s.vertexMatrix *ᵥ w) i = (s.vertexMatrix *ᵥ w) j ∧
  ∀ k, k ≠ i → k ≠ j → (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) i

private theorem ExposedPair.swap {s : Solid} {i j : Fin s.order} (h : ExposedPair s i j) : ExposedPair s j i := by
  obtain ⟨w,eq,less⟩ := h
  exact ⟨w,eq.symm,fun k kj ki => (less k ki kj).trans_eq eq⟩

private theorem ExposedPair.map {s : Solid} {e : Equiv.Perm (Fin s.order)} (sym : s.PolarSymmetry e)
    {i j : Fin s.order} (h : ExposedPair s i j) : ExposedPair s (e i) (e j) := by
  obtain ⟨M,_,perm⟩ := sym
  obtain ⟨w,eq,less⟩ := h
  refine ⟨M *ᵥ w,by simpa only [perm] using eq,?_⟩
  intro k ki kj
  obtain ⟨v,rfl⟩ := e.surjective k
  simpa only [perm] using less v (mt (congrArg e) ki) (mt (congrArg e) kj)

private theorem exposed_of_edge (s : Solid) {i j : Fin s.order} (edge : s.graph.Adj i j) : ExposedPair s i j := by
  let ab := OrbitCertificate.edgeBase s
  let normal := ConvexCertificate.edgeNormal s
  let p := point normal
  let w : Fin 3 → ℝ := ![p.1,p.2.1,p.2.2]
  have test (v) : (s.vertexMatrix *ᵥ w) v = eval (exactDot (s.coords v) normal) := by
    rw [vertex_apply,eval_exactDot]
    rfl
  obtain ⟨seed,eq,strict⟩ := (ConvexCertificate.checked s).2.2.2.1
  have base : ExposedPair s ab.1 ab.2 := by
    refine ⟨w,(test _).trans ((congrArg eval eq).trans (test _).symm),?_⟩
    intro k ki kj
    rw [test,test,← sub_pos,← eval_sub]
    exact positive_real (strict k ki kj)
  obtain ⟨e,sym,eq | eq⟩ := s.coreOrbits.edges ab.1 ab.2 i j seed edge
  · exact eq.1 ▸ eq.2 ▸ base.map sym
  · exact eq.1 ▸ eq.2 ▸ (base.map sym).swap

private theorem no_extra_at_base (s : Solid) (b : Bool) {j : Fin s.order}
    (ne : j ≠ ConvexCertificate.representative s b) (nonedge : j ∉ s.neighbors (ConvexCertificate.representative s b)) :
    ¬ ExposedPair s (ConvexCertificate.representative s b) j := by
  let i := ConvexCertificate.representative s b
  let t := ConvexCertificate.triple s b j
  let d (k) := s.coords k - s.coords i
  let A := ConvexCertificate.det (d j) (d t.2.1) (d t.2.2)
  let B := ConvexCertificate.det (d t.1) (d j) (d t.2.2)
  let C := ConvexCertificate.det (d t.1) (d t.2.1) (d j)
  obtain ⟨ha,hb,hc,na,nb,nc,positive⟩ := (ConvexCertificate.checked s).2.2.2.2 b j ne nonedge
  obtain ⟨A₀,B₀,C₀⟩ : 0 ≤ eval A ∧ 0 ≤ eval B ∧ 0 ≤ eval C := ⟨nonnegative_real na,nonnegative_real nb,nonnegative_real nc⟩
  rintro ⟨w,eq,strict⟩
  have subtract (k) : functional w (point (d k)) = (s.vertexMatrix *ᵥ w) k - (s.vertexMatrix *ᵥ w) i := by
    rw [vertex_apply,vertex_apply,functional_sub]
  have lower {v} (hv : v ∈ s.neighbors i) : functional w (point (d v)) < 0 := by
    rw [subtract,sub_neg]
    exact strict v (show s.graph.Adj i v from hv).ne.symm (fun e => nonedge (e ▸ hv))
  have zero : functional w (point (d j)) = 0 := by rw [subtract,eq,sub_self]
  have balance := cramer w (point (d t.1)) (point (d t.2.1)) (point (d t.2.2)) (point (d j))
  rw [zero,mul_zero,← eval_det,← eval_det,← eval_det] at balance
  change 0 = eval A * _ + eval B * _ + eval C * _ at balance
  have aa := lower ha
  have bb := lower hb
  have cc := lower hc
  have a := mul_nonpos_of_nonneg_of_nonpos A₀ aa.le
  have b' := mul_nonpos_of_nonneg_of_nonpos B₀ bb.le
  have c := mul_nonpos_of_nonneg_of_nonpos C₀ cc.le
  rcases positive with h | h | h
  · linarith only [balance,mul_neg_of_pos_of_neg (show 0 < eval A from positive_real h) aa,b',c]
  · linarith only [balance,mul_neg_of_pos_of_neg (show 0 < eval B from positive_real h) bb,a,c]
  · linarith only [balance,mul_neg_of_pos_of_neg (show 0 < eval C from positive_real h) cc,a,b']

theorem Solid.edges_of_convexHull (s : Solid) (i j : Fin s.order) (ne : i ≠ j) :
    s.graph.Adj i j ↔ ∃ w, (s.vertexMatrix *ᵥ w) i = (s.vertexMatrix *ᵥ w) j ∧
      ∀ k, k ≠ i → k ≠ j → (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) i := by
  refine ⟨exposed_of_edge s,?_⟩
  intro h
  by_contra nonedge
  obtain ⟨e,sym,adj,base⟩ := s.toVertexBase i
  obtain ⟨b,hb⟩ := (ConvexCertificate.checked s).2.2.1 i
  have whereI := base.trans hb
  have no : ¬ s.graph.Adj (e i) (e j) := mt (adj i j).mp nonedge
  have distinct := e.injective.ne ne.symm
  have mapped := ExposedPair.map sym h
  rw [whereI] at no distinct mapped
  exact no_extra_at_base s b distinct no mapped

private theorem Solid.exposed_vertex (s : Solid) (i : Fin s.order) :
    ∃ w, ∀ j, j ≠ i → (s.vertexMatrix *ᵥ w) j < (s.vertexMatrix *ᵥ w) i := by
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 i)
  obtain ⟨u,ua,lessA⟩ := exposed_of_edge s (show s.graph.Adj i a from ha)
  obtain ⟨v,vb,lessB⟩ := exposed_of_edge s (show s.graph.Adj i b from hb)
  refine ⟨u+v,?_⟩
  intro j neq
  rw [Matrix.mulVec_add,Pi.add_apply,Pi.add_apply]
  by_cases ja : j = a
  · subst j
    rw [ua]
    exact add_lt_add_left (lessB a neq ab) _
  · have le : (s.vertexMatrix *ᵥ v) j ≤ (s.vertexMatrix *ᵥ v) i := by
      by_cases jb : j = b
      · exact jb ▸ vb.symm.le
      · exact (lessB j neq jb).le
    exact add_lt_add_of_lt_of_le (lessA j neq ja) le

private noncomputable def rowHom : ExactPoint →+ (Fin 3 → ℝ) where
  toFun v := ![(point v).1,(point v).2.1,(point v).2.2]
  map_zero' := by ext k; fin_cases k <;> simp [point,eval]
  map_add' a b := by ext k; fin_cases k <;> simp [point,eval,add_mul] <;> ring

theorem Solid.centered_on (s : Solid) (T : Finset (Fin s.order)) (balance : ∑ i ∈ T, s.coords i = 0) :
    ∑ i ∈ T, s.vertexMatrix i = 0 := by
  simpa only [map_sum,map_zero] using congrArg rowHom balance

private theorem Solid.centered (s : Solid) : ∑ i, s.vertexMatrix i = 0 :=
  s.centered_on Finset.univ (ConvexCertificate.checked s).1

theorem Solid.sum_mulVec_zero (s : Solid) (x : Fin 3 → ℝ) : ∑ i, (s.vertexMatrix *ᵥ x) i = 0 := by
  have col (j) : ∑ i, s.vertexMatrix i j = 0 := by
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun s.centered j
  simp only [Matrix.mulVec,dotProduct,Finset.sum_comm (s := (Finset.univ : Finset (Fin s.order)))
    (t := (Finset.univ : Finset (Fin 3))),← Finset.sum_mul,col,zero_mul,Finset.sum_const_zero]

/-- Cerca de cero, los pesos 1/N + ⟨vᵢ,x⟩/t son positivos y reconstruyen
x por la identidad VᵀV = tI. Así el origen es interior aun en los sólidos
con dos radios de vértice. -/
theorem Solid.origin_interior (s : Solid) :
    (0 : Fin 3 → ℝ) ∈ interior (convexHull ℝ (Set.range s.vertexMatrix)) := by
  let V := s.vertexMatrix
  let t := ∑ j, (point (s.coords j)).1 * (point (s.coords j)).1
  have tpos : 0 < t := s.coordinate_scale_pos
  have npos : 0 < (s.order : ℝ) := by exact_mod_cast (NeZero.pos s.order)
  have centered : ∑ i, V i = 0 := s.centered
  have sumZero (x) : ∑ i, (V *ᵥ x) i = 0 := s.sum_mulVec_zero x
  let w (x : Fin 3 → ℝ) (i : Fin s.order) := (s.order : ℝ)⁻¹ + t⁻¹ * (V *ᵥ x) i
  have normalized (x) : ∑ i, w x i = 1 := by
    simp [w,Finset.sum_add_distrib,← Finset.mul_sum,sumZero,npos.ne']
  have reconstruct (x) : ∑ i, w x i • V i = x := by
    have transpose : ∑ i, (V *ᵥ x) i • V i = Vᵀ *ᵥ (V *ᵥ x) := by
      ext j
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    simp only [w,add_smul,MulAction.mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,centered,smul_zero,zero_add,transpose]
    rw [Matrix.mulVec_mulVec,show Vᵀ*V = t • 1 from s.coordinate_tight,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
      smul_smul,inv_mul_cancel₀ tpos.ne',one_smul]
  have positive (i) : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), 0 < w x i := by
    have cont : Continuous (fun x => w x i) :=
      continuous_const.add (continuous_const.mul ((continuous_apply i).comp V.mulVecLin.continuous_of_finiteDimensional))
    apply (isOpen_lt continuous_const cont).mem_nhds
    simpa [w] using inv_pos.mpr npos
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_all.mpr positive] with x hx
  rw [← reconstruct x]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hx i).le) (normalized x)
    (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)

/-- Las coordenadas y las adyacencias tabuladas satisfacen las hipótesis
del teorema del volumen polar para cada uno de los nueve núcleos. -/
theorem Solid.polytopeModel (s : Solid) : s.PolytopeModel :=
  ⟨s.origin_interior,s.exposed_vertex,s.edges_of_convexHull⟩

/-- El punto medio de una arista determina sus dos extremos entre las
esquinas del núcleo. La forma soporte de la arista fuerza a ambos extremos. -/
theorem Solid.ends_of_sum (s : Solid) {a b i j : Fin s.order} (edge : s.graph.Adj a b)
    (same : point (s.coords i)+point (s.coords j)=point (s.coords a)+point (s.coords b)) :
    (i=a ∨ i=b) ∧ (j=a ∨ j=b) := by
  obtain ⟨w,equal,strict⟩ := exposed_of_edge s edge
  let h := s.vertexMatrix *ᵥ w
  have bound (i : Fin s.order) : h i ≤ h a := by
    by_cases outside : i=a ∨ i=b
    · rcases outside with rfl|rfl <;> first | rfl | exact equal.ge
    · exact (strict i (fun eq => outside (Or.inl eq)) (fun eq => outside (Or.inr eq))).le
  have sum : h i+h j=h a+h b := by
    have add (x y : Point3) : functional w (x+y)=functional w x+functional w y := by simp [functional]; ring
    simpa only [h,vertex_apply,add] using congrArg (functional w) same
  by_contra! fail
  by_cases yes : i=a ∨ i=b
  · obtain ⟨ja,jb⟩ := fail yes
    have lt : h j < h a := strict j ja jb
    change h a=h b at equal
    linarith [bound i]
  · have lt : h i < h a := strict i (fun eq => yes (Or.inl eq)) (fun eq => yes (Or.inr eq))
    change h a=h b at equal
    linarith [bound j]

/-- Tres esquinas que forman una base permiten recuperar cualquier punto
por sus tres productos escalares. El determinante se comprueba en ℤ[√5]. -/
theorem Solid.frame_separates (s : Solid) {a b c : Fin s.order}
    (basis : ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c) ≠ 0) {x y : Point3}
    (same : ∀ i ∈ ({a,b,c} : Finset _), dot3 x (point (s.coords i)) = dot3 y (point (s.coords i))) : x=y := by
  let A := point (s.coords a)
  let B := point (s.coords b)
  let C := point (s.coords c)
  let w : Fin 3 → ℝ := ![x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2]
  have nz : determinant A B C ≠ 0 := by
    intro h
    apply basis
    apply eval_injective
    calc
      _ = determinant A B C := eval_det _ _ _
      _ = 0 := h
      _ = eval (0 : Coeff) := by simp [eval]
  have zeros (i : Fin s.order) (hi : i ∈ ({a,b,c} : Finset _)) : functional w (point (s.coords i)) = 0 := by
    have e := same i hi
    change (point (s.coords i)).1*(x.1-y.1)+(point (s.coords i)).2.1*(x.2.1-y.2.1)+
      (point (s.coords i)).2.2*(x.2.2-y.2.2) = 0
    unfold dot3 at e
    linear_combination e
  have value (z : Point3) : functional w z = 0 := by
    have eq := cramer w A B C z
    rw [show functional w A=0 from zeros a (by simp),show functional w B=0 from zeros b (by simp),
      show functional w C=0 from zeros c (by simp)] at eq
    exact (mul_eq_zero.mp (eq.trans (by ring))).resolve_left nz
  exact Prod.ext (sub_eq_zero.mp (by simpa [functional,w] using value (1,0,0)))
    (Prod.ext (sub_eq_zero.mp (by simpa [functional,w] using value (0,1,0)))
      (sub_eq_zero.mp (by simpa [functional,w] using value (0,0,1))))

theorem Solid.corner_dots_vary (s : Solid) {x : Point3} (nonzero : x≠0) :
    ∃ a b, dot3 x (point (s.coords a)) ≠ dot3 x (point (s.coords b)) := by
  let V := s.vertexMatrix
  let z : Fin 3 → ℝ := ![x.1,x.2.1,x.2.2]
  let t := ∑ j, (point (s.coords j)).1 * (point (s.coords j)).1
  have pos : 0<t := s.coordinate_scale_pos
  have value (j) : (V *ᵥ z) j = dot3 x (point (s.coords j)) := by rw [vertex_apply]; simp [functional,z,dot3]; ring
  by_contra! all
  let k := dot3 x (point (s.coords 0))
  have equal (i) : (V *ᵥ z) i=k := (value i).trans (all i 0)
  have sum : ∑ i, (V *ᵥ z) i=0 := s.sum_mulVec_zero z
  have zero : (s.order:ℝ)*k=0 := by simpa [equal] using sum
  have nk := (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast (NeZero.ne s.order))
  have col : V *ᵥ z = 0 := funext fun i => (equal i).trans nk
  have result := congrArg (Vᵀ *ᵥ ·) col
  change Vᵀ *ᵥ (V *ᵥ z) = Vᵀ *ᵥ 0 at result
  rw [Matrix.mulVec_mulVec,show Vᵀ*V = t • 1 from s.coordinate_tight,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Matrix.mulVec_zero] at result
  have annihilate : z=0 := (smul_eq_zero.mp result).resolve_left pos.ne'
  exact nonzero (Prod.ext (congrFun annihilate 0) (Prod.ext (congrFun annihilate 1) (congrFun annihilate 2)))

end PlanarWL.Core
