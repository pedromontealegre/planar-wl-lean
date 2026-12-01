import PlanarWL.PolarPerturbation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Simetría, soporte y no anulación del hessiano del volumen polar.
Los incrementos de una no arista se diferencian desde el cuadrante positivo. -/

namespace PlanarWL.Core

open Filter Set Matrix
open scoped Topology Classical

private theorem line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)

private theorem eq_deriv_right {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (same : f =ᶠ[𝓝[≥] (0:ℝ)] g) : a = b := by
  have h := hg.hasDerivWithinAt.congr_of_eventuallyEq_of_mem same (Set.left_mem_Ici : (0:ℝ) ∈ Ici 0)
  exact (hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ Set.left_mem_Ici)).symm.trans
    (h.derivWithin (uniqueDiffOn_Ici _ _ Set.left_mem_Ici))

private theorem second_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (diff : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
  rw [fderiv_clm_apply diff (differentiableAt_const u)]
  simp

private theorem grad_diff {s : Solid} (reg : ContDiffAt ℝ 2 s.polarVolume 1) :
    DifferentiableAt ℝ (fderiv ℝ s.polarVolume) 1 :=
  (reg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private theorem hessian_entry {s : Solid} (reg : ContDiffAt ℝ 2 s.polarVolume 1) (i j : Fin s.order) :
    s.negativeVolumeHessian i j = -(fderiv ℝ (fderiv ℝ s.polarVolume) 1 (Pi.single j 1) (Pi.single i 1)) :=
  congrArg Neg.neg (second_apply (grad_diff reg) _ _)

theorem Solid.volumeHessian_symmetric (s : Solid) (reg : ContDiffAt ℝ 2 s.polarVolume 1) (i j : Fin s.order) :
    s.negativeVolumeHessian i j = s.negativeVolumeHessian j i := by
  rw [hessian_entry reg,hessian_entry reg,neg_inj]
  exact reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _

theorem Solid.volumeHessian_nonedge (s : Solid) (model : s.PolytopeModel) (reg : ContDiffAt ℝ 2 s.polarVolume 1)
    {i j : Fin s.order} (ne : i ≠ j) (off : ¬s.graph.Adj i j) : s.negativeVolumeHessian i j = 0 := by
  let e (k : Fin s.order) : Fin s.order → ℝ := Pi.single k 1
  have diff := reg.differentiableAt (by norm_num)
  have fixed {u : ℝ} (hu : 0 ≤ u) (du : DifferentiableAt ℝ s.polarVolume (1 + u • e j)) :
      s.volumePartial i (1 + u • e j) = s.volumePartial i 1 := by
    have a := (line_deriv du (e i)).add_const (s.polarVolume 1)
    have b := (line_deriv diff (e i)).add_const (s.polarVolume (1 + u • e j))
    apply eq_deriv_right a b
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [add_right_comm (1 : Fin s.order → ℝ) (u • e j),e] using s.polarVolume_nonedge_add model ne off ht hu
  have near : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ s.polarVolume (1 + u • e j) := by
    have lim : Tendsto (fun u : ℝ => 1 + u • e j) (𝓝 0) (𝓝 1) := by
      have cont : Continuous (fun u : ℝ => (1 : Fin s.order → ℝ) + u • e j) := by fun_prop
      simpa using (cont.continuousAt (x := (0:ℝ))).tendsto
    exact lim.eventually ((reg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
  have a := line_deriv ((grad_diff reg).clm_apply (differentiableAt_const (e i))) (e j)
  change - (fderiv ℝ (s.volumePartial i) 1 (e j)) = 0
  rw [neg_eq_zero]
  apply eq_deriv_right a (hasDerivAt_const (0:ℝ) (s.volumePartial i 1))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u du hu
  exact fixed hu du

private theorem radial_first (s : Solid) {c : ℝ} (pos : 0 < c)
    (diff : DifferentiableAt ℝ s.polarVolume (c • (1 : Fin s.order → ℝ))) :
    fderiv ℝ s.polarVolume (c • (1 : Fin s.order → ℝ)) 1 = 3 * c^2 * s.polarVolume 1 := by
  have a := line_deriv diff 1
  have b := (((hasDerivAt_const (0:ℝ) c).add (hasDerivAt_id' (0:ℝ))).pow 3).mul_const (s.polarVolume 1)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), 0 < c+t := by
    filter_upwards [lt_mem_nhds (show -c < 0 by linarith)] with t ht
    linarith
  have same := a.congr_of_eventuallyEq (f₁ := fun t : ℝ => (c+t)^3*s.polarVolume 1) (by
    filter_upwards [near] with t ht
    rw [← add_smul,s.polarVolume_scale ht])
  simpa using same.unique b

/-- La variación radial es la de un volumen tridimensional. En particular,
la forma bilineal en las dos direcciones de alturas constantes es positiva. -/
theorem Solid.volumeHessian_radial (s : Solid) (reg : ContDiffAt ℝ 2 s.polarVolume 1) :
    fderiv ℝ (fderiv ℝ s.polarVolume) 1 (1 : Fin s.order → ℝ) 1 = 6 * s.polarVolume 1 := by
  have a := line_deriv ((grad_diff reg).clm_apply (differentiableAt_const (1 : Fin s.order → ℝ))) (1 : Fin s.order → ℝ)
  rw [second_apply (grad_diff reg)] at a
  have b := ((((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' (0:ℝ))).pow 2).const_mul 3).mul_const (s.polarVolume 1)
  have lim : Tendsto (fun t : ℝ => (1+t) • (1 : Fin s.order → ℝ)) (𝓝 0) (𝓝 1) := by
    have cont : Continuous (fun t : ℝ => (1+t) • (1 : Fin s.order → ℝ)) := by fun_prop
    simpa using (cont.continuousAt (x := (0:ℝ))).tendsto
  have near := lim.eventually ((reg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    linarith
  have same := a.congr_of_eventuallyEq (f₁ := fun t : ℝ => 3*(1+t)^2*s.polarVolume 1) (by
    filter_upwards [near,pos] with t ht hp
    simpa only [add_smul,one_smul] using (radial_first s hp ht).symm)
  convert same.unique b using 1
  norm_num

theorem Solid.negativeVolumeHessian_ne_zero (s : Solid) (reg : ContDiffAt ℝ 2 s.polarVolume 1) :
    s.negativeVolumeHessian ≠ 0 := by
  let e (k : Fin s.order) : Fin s.order → ℝ := Pi.single k 1
  let B := fderiv ℝ (fderiv ℝ s.polarVolume) 1
  have sum : ∑ k, e k = (1 : Fin s.order → ℝ) := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply,eq_comm]
  intro zero
  have entries (i j) : B (e j) (e i) = 0 := by
    have eq := congrFun (congrFun zero i) j
    simpa only [B,e,hessian_entry reg,
      Matrix.zero_apply,neg_eq_zero] using eq
  have all : B (1 : Fin s.order → ℝ) 1 = 0 := by
    rw [← sum]
    simp only [map_sum,ContinuousLinearMap.sum_apply,entries,Finset.sum_const_zero]
  have radial := s.volumeHessian_radial reg
  change B (1 : Fin s.order → ℝ) 1 = _ at radial
  linarith [s.polarVolume_pos]

end PlanarWL.Core
