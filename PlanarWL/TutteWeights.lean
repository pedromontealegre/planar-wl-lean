import PlanarWL.TutteCollar
import Mathlib.Analysis.Convex.Combination

/-! Pesos estrictamente positivos en el polígono interior del anillo de Tutte. -/

namespace PlanarWL.Tutte

open Filter
open scoped Topology

/-- Las dos direcciones de los lados encierran estrictamente la dirección
del centro. Junto con la copia homotética dan tres coeficientes positivos
que colocan el vértice exactamente en su posición prescrita. -/
theorem homothetic_triangle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v left right center : E) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 1 < r)
    (inside : center-v = a • (left-v) + b • (right-v)) :
    let outer := center + r • (v-center)
    ∃ l h o : ℝ, 0 < l ∧ 0 < h ∧ 0 < o ∧ l+h+o = 1 ∧ l • left + h • right + o • outer = v := by
  let d := (r-1)*a + (r-1)*b + 1
  have rise : 0 < r-1 := sub_pos.mpr hr
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(r-1)*a/d,(r-1)*b/d,d⁻¹,by positivity,by positivity,inv_pos.mpr hd,?_,?_⟩
  · field_simp [hd.ne']
    simp [d]
  · dsimp only
    have center_eq : center = a • (left-v) + b • (right-v) + v := sub_eq_iff_eq_add.mp inside
    apply (smul_right_injective (M := E) hd.ne')
    change d • (((r-1)*a/d) • left + ((r-1)*b/d) • right + d⁻¹ • (center + r • (v-center))) = d • v
    have scale (l h o : ℝ) (x y z : E) :
        d • (l • x + h • y + o • z) = (d*l) • x + (d*h) • y + (d*o) • z := by
      simp only [smul_add,smul_smul]
    rw [scale]
    rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne',mul_inv_cancel₀ hd.ne',one_smul,center_eq]
    simp only [d,add_smul,sub_smul,smul_add,smul_sub,smul_smul,one_smul]
    module

/-- Se puede asignar el mismo peso t > 0 a todos los vecinos restantes.
Se compensan sus coordenadas afines en los tres clavos originales. Para
t suficientemente pequeño los pesos corregidos continúan siendo positivos. -/
theorem positive_weights_for_extra_neighbors {I J E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℝ E] (pins : I → E) (extra : J → E) (v : E)
    (base : I → ℝ) (positive : ∀ i, 0 < base i) (unit : ∑ i, base i = 1)
    (place : ∑ i, base i • pins i = v) (coords : J → I → ℝ)
    (mass : ∀ j, ∑ i, coords j i = 1) (affine : ∀ j, ∑ i, coords j i • pins i = extra j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ 0 < t ∧
      (∑ i, w i) + (∑ _ : J, t) = 1 ∧ (∑ i, w i • pins i) + (∑ j, t • extra j) = v := by
  classical
  let total := fun i => ∑ j, coords j i
  have stays (i : I) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < base i-t*total i := by
    have c : ContinuousAt (fun t : ℝ => base i - t*total i) 0 := by fun_prop
    exact c.eventually (lt_mem_nhds (by simpa using positive i))
  filter_upwards [(eventually_all.mpr stays).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)] with t small pos
  refine ⟨fun i => base i-t*total i,small,pos,?_,?_⟩
  · have sum : (∑ i, t*total i) = ∑ _ : J, t := by
      simp only [total,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,mass,mul_one]
    rw [Finset.sum_sub_distrib,sum,sub_add_cancel,unit]
  · have sum : (∑ i, (t*total i) • pins i) = ∑ j, t • extra j := by
      simp only [total,mul_smul,Finset.sum_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum,affine]
    simp only [sub_smul,Finset.sum_sub_distrib,sum,sub_add_cancel,place]

end PlanarWL.Tutte
