import PlanarWL.MovingSections
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Escritura de una intersección de semiespacios como intervalos medibles
en rectas paralelas y cálculo de su volumen por Fubini. -/

namespace PlanarWL.Sections

open Filter Set MeasureTheory
open scoped Topology Classical

variable {I H Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure System (I H Z : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  vertical : I → ℝ
  lateral : I → Z →L[ℝ] ℝ
  height : I → H →L[ℝ] ℝ
  positive : ∃ i, 0 < vertical i
  negative : ∃ i, vertical i < 0

namespace System

variable (p : System I H Z)

noncomputable def bounds : Bounds I H Z where
  upper := Finset.univ.filter (fun i => 0 < p.vertical i)
  lower := Finset.univ.filter (fun i => p.vertical i < 0)
  upper_nonempty := by obtain ⟨i,hi⟩ := p.positive; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  lower_nonempty := by obtain ⟨i,hi⟩ := p.negative; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  disjoint := Finset.disjoint_left.mpr (fun i hi hj => by simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj; linarith)
  slope i := (p.vertical i)⁻¹ • p.height i
  offset i z := -(p.lateral i z / p.vertical i)
  cont i := ((p.lateral i).continuous.div_const _).neg

@[simp] theorem upper (i : I) : i ∈ p.bounds.upper ↔ 0 < p.vertical i := by simp [bounds]
@[simp] theorem lower (i : I) : i ∈ p.bounds.lower ↔ p.vertical i < 0 := by simp [bounds]

theorem value (i : I) (h : H) (z : Z) :
    p.bounds.value i h z = (p.height i h - p.lateral i z) / p.vertical i := by
  simp [Bounds.value,bounds,sub_div,div_eq_mul_inv,mul_comm,sub_eq_add_neg]
  ring

def region (h : H) : Set (Z × ℝ) :=
  {x | ∀ i, p.vertical i ≠ 0 → p.vertical i * x.2 + p.lateral i x.1 ≤ p.height i h}

omit [Fintype I] [DecidableEq I] in
theorem region_closed (h : H) : IsClosed (p.region h) := by
  simp only [region,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le ((continuous_const.mul continuous_snd).add ((p.lateral i).continuous.comp continuous_fst)) continuous_const

theorem contains (h : H) (z : Z) (t : ℝ) : (z,t) ∈ p.region h ↔
    (∀ i ∈ p.bounds.upper, t ≤ p.bounds.value i h z) ∧
    (∀ i ∈ p.bounds.lower, p.bounds.value i h z ≤ t) := by
  simp only [region,mem_setOf_eq,p.upper,p.lower,p.value]
  constructor
  · intro cut
    exact ⟨fun i hi => (le_div_iff₀ hi).mpr (by linarith [cut i hi.ne']),
      fun i hi => (div_le_iff_of_neg hi).mpr (by linarith [cut i hi.ne])⟩
  · rintro ⟨u,l⟩ i hi
    rcases lt_or_gt_of_ne hi with hg | hg
    · have a := (div_le_iff_of_neg hg).mp (l i hg)
      linarith
    · have a := (le_div_iff₀ hg).mp (u i hg)
      linarith

theorem slice_eq (h : H) (z : Z) :
    Prod.mk z ⁻¹' p.region h = Icc (p.bounds.low h z) (p.bounds.high h z) := by
  ext t
  exact (p.contains h z t).trans (by simp only [Bounds.low,Bounds.high,mem_Icc,Finset.sup'_le_iff,Finset.le_inf'_iff,and_comm])

theorem mem_face (i : I) (h : H) (z : Z) :
    z ∈ p.bounds.face i h ↔ (z,p.bounds.value i h z) ∈ p.region h :=
  (p.contains ..).symm

variable [MeasureSpace Z] [BorelSpace Z]

theorem volume_width (h : H) {K : Set Z} (project : Prod.fst '' p.region h ⊆ K) :
    volume.real (p.region h) = ∫ z in K, p.bounds.width h z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_eq_lintegral_of_nonneg_ae (f := p.bounds.width h) (ae_of_all _ fun _ => le_max_right _ (0:ℝ)) (p.bounds.cont_width h).aestronglyMeasurable]
    unfold Measure.real
    rw [Measure.volume_eq_prod,Measure.prod_apply (p.region_closed h).measurableSet]
    congr 1
    apply lintegral_congr
    intro z
    rw [p.slice_eq,Real.volume_Icc]
    by_cases pos : 0 ≤ p.bounds.high h z - p.bounds.low h z
    · simp [Bounds.width,max_eq_left pos]
    · simp [Bounds.width,max_eq_right (le_of_not_ge pos),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge pos)]
  · intro z outside
    apply max_eq_right
    apply le_of_not_gt
    intro inside
    have le : p.bounds.low h z ≤ p.bounds.high h z := by linarith
    have mem : p.bounds.low h z ∈ Prod.mk z ⁻¹' p.region h := (p.slice_eq h z).symm ▸ left_mem_Icc.mpr le
    exact outside (project ⟨_,mem,rfl⟩)

end System
end PlanarWL.Sections
