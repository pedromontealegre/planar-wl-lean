import PlanarWL.PolyhedralAxisChecks
import PlanarWL.PolyhedralAxisOrder

/-! Interpretación euclídea de los paralelos y espejos del núcleo.
La orientación y la acción de las matrices tabuladas se deducen de la
reflexión ortogonal en el plano perpendicular a su normal. -/

namespace PlanarWL.Article

open Core Core.AxisData Submodule Module
open scoped Classical InnerProductSpace

noncomputable def exactSpatial (v : ExactPoint) : Euclidean3 := euclideanPoint (point v)

theorem exact_inner (a b : ExactPoint) : ⟪exactSpatial a,exactSpatial b⟫_ℝ=eval (exactDot a b) :=
  (euclideanPoint_inner _ _).trans (eval_exactDot a b).symm

private theorem eval_zero_eq {a : Coeff} (zero : eval a=0) : a=0 := eval_injective (by simpa [eval] using zero)

private theorem exact_spatial_zero {a : ExactPoint} (zero : exactSpatial a=0) : a=0 :=
  Prod.ext (eval_zero_eq (congrArg (fun v : Euclidean3 => v 0) zero))
    (Prod.ext (eval_zero_eq (congrArg (fun v : Euclidean3 => v 1) zero))
      (eval_zero_eq (congrArg (fun v : Euclidean3 => v 2) zero)))

private theorem exact_scale (r : Coeff) (a : ExactPoint) :
    exactSpatial (scaleExact r a)=eval r • exactSpatial a := by
  ext j; fin_cases j <;> apply eval_times

private theorem exact_difference (a b : ExactPoint) : exactSpatial (a-b)=exactSpatial a-exactSpatial b := by
  ext j; fin_cases j <;> apply eval_sub

private theorem cross_off_axis {a b : ExactPoint} (off : ConvexCertificate.cross a b≠0) :
    exactSpatial b∉span ℝ {exactSpatial a} := by
  rintro member
  obtain ⟨r,eq⟩ := mem_span_singleton.mp member
  have e₀ : r*eval a.1=eval b.1 := congrArg (fun v : Euclidean3 => v 0) eq
  have e₁ : r*eval a.2.1=eval b.2.1 := congrArg (fun v : Euclidean3 => v 1) eq
  have e₂ : r*eval a.2.2=eval b.2.2 := congrArg (fun v : Euclidean3 => v 2) eq
  apply off
  refine Prod.ext (eval_zero_eq ?_) (Prod.ext (eval_zero_eq ?_) (eval_zero_eq ?_))
  all_goals simp only [ConvexCertificate.cross,eval_sub,eval_times,←e₀,←e₁,←e₂]; ring

theorem ring_of_parallel (s : Solid) (d : ExactPoint) (r : Fin s.order) (checked : offAxis s d r=true) :
    AxisRing s (exactSpatial d) (parallelCorners s d r).card := by
  let C := parallelCorners s d r
  let emb : Fin s.order ↪ Euclidean3 := ⟨spatialVertex s,spatialVertex_injective s⟩
  refine ⟨C.map emb,Finset.card_map _,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    exact cross_off_axis (of_decide_eq_true checked i hi)
  · intro g z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    have range := g.property.2
    have member : g.val (spatialVertex s i)∈Set.range (spatialVertex s) :=
      range ▸ Set.mem_image_of_mem _ (Set.mem_range_self i)
    obtain ⟨j,image⟩ := member
    have pair := (Finset.mem_filter.mp hi).2
    have root : ⟪exactSpatial d,spatialVertex s j⟫_ℝ=⟪exactSpatial d,spatialVertex s i⟫_ℝ := by
      have eq := g.val.inner_map_map (exactSpatial d) (spatialVertex s i)
      rw [g.property.1,←image] at eq
      exact eq
    have self : ⟪spatialVertex s j,spatialVertex s j⟫_ℝ=⟪spatialVertex s i,spatialVertex s i⟫_ℝ := by
      rw [image,g.val.inner_map_map]
    change ⟪exactSpatial d,exactSpatial (s.coords j)⟫_ℝ=⟪exactSpatial d,exactSpatial (s.coords i)⟫_ℝ at root
    change ⟪exactSpatial (s.coords j),exactSpatial (s.coords j)⟫_ℝ=⟪exactSpatial (s.coords i),exactSpatial (s.coords i)⟫_ℝ at self
    simp only [exact_inner] at root self
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (eval_injective root).trans pair.1,(eval_injective self).trans pair.2⟩,image⟩

def SharedMirror (s : Solid) (u v : Euclidean3) : Prop :=
  ∃ h : solidAxisGroup s u, axialOrientation s u h≠1 ∧ h.val v=v

private theorem mirror_data_spatial {s : Solid} (m : AxisData.Mirror s) (checked : reflects s m=true) :
    let n := exactSpatial m.normal
    let g := (span ℝ {n})ᗮ.reflection
    spatialOrientation g≠1 ∧ g '' Set.range (spatialVertex s)=Set.range (spatialVertex s) := by
  intro n g
  obtain ⟨nz,effects⟩ := of_decide_eq_true checked
  have nonzero : n≠0 := fun h => nz (exact_spatial_zero h)
  have rev : spatialOrientation g≠1 := by
    have det : (spatialDet g : ℝ)= -1 := by
      change (((span ℝ {n})ᗮ.reflection).toLinearEquiv.det : ℝ)=_
      rw [Submodule.linearEquiv_det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton nonzero]
      norm_num
    change (if 0<(spatialDet g : ℝ) then (1:Orientation) else Multiplicative.ofAdd 1)≠1
    rw [det,if_neg (by norm_num : ¬(0:ℝ)< -1)]
    decide
  have move (i) : g (spatialVertex s i)=spatialVertex s (m.image i) := by
    let A := spatialVertex s i
    let B := spatialVertex s (m.image i)
    let D := ⟪n,A⟫_ℝ
    let N := ⟪n,n⟫_ℝ
    have nn : N≠0 := fun h => nonzero (inner_self_eq_zero.mp h)
    have data := congrArg exactSpatial (effects i).2
    simp only [exact_scale,exact_difference,eval_plus,←exact_inner] at data
    change N • (A-B)=(D+D) • n at data
    have difference : A-B=(D/N+D/N) • n := by
      apply smul_right_injective Euclidean3 nn
      change N • (A-B)=N • ((D/N+D/N) • n)
      rw [data,smul_smul]
      congr 1
      field_simp
    change (span ℝ {n})ᗮ.reflection A=B
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    change -((2:ℕ) • ((D/‖n‖^2) • n)-A)=B
    rw [←real_inner_self_eq_norm_sq,two_smul,←add_smul]
    change -((D/N+D/N) • n-A)=B
    rw [←difference]
    abel
  refine ⟨rev,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨m.image i,(move i).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self (m.image i),(move _).trans (congrArg (spatialVertex s) (effects i).1)⟩

theorem shared_of_mirror_table {s : Solid} {x y : ExactPoint} (tab : inMirror s x y) :
    SharedMirror s (exactSpatial x) (exactSpatial y) := by
  obtain ⟨i,hx,hy⟩ := tab
  let m := AxisData.mirror s i
  let n := exactSpatial m.normal
  let g := (span ℝ {n})ᗮ.reflection
  obtain ⟨rev,perm⟩ := mirror_data_spatial m ((checked_mirrors s).1 i)
  have fixed (z : ExactPoint) (hz : exactDot m.normal z=0) : g (exactSpatial z)=exactSpatial z := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪exactSpatial m.normal,exactSpatial z⟫_ℝ=0
    rw [exact_inner,hz]; simp [eval]
  exact ⟨⟨g,fixed x hx,perm⟩,rev,fixed y hy⟩

end PlanarWL.Article
