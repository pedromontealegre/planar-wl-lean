import PlanarWL.LinearSections
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Dos cotas afines distintas coinciden en un conjunto de medida cero.
Un testigo por par mantiene esta propiedad al mover las alturas. -/

namespace PlanarWL.Sections.System

open Filter Set MeasureTheory
open scoped Topology Classical

variable {I H Z : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  {μ : Measure Z} [μ.IsAddHaarMeasure] (p : System I H Z)

private theorem null_eq (h : H) {i j : I} (w : ∃ z, p.bounds.value i h z ≠ p.bounds.value j h z) :
    ∀ᵐ z ∂μ, p.bounds.value i h z ≠ p.bounds.value j h z := by
  let equal : AffineSubspace ℝ Z := {
    carrier := {z | p.bounds.value i h z = p.bounds.value j h z}
    smul_vsub_vadd_mem := by
      intro c x y z hx hy hz
      simp only [mem_setOf_eq,p.value,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub,smul_eq_mul,
        div_eq_mul_inv] at hx hy hz ⊢
      linear_combination c*hx - c*hy + hz }
  have proper : equal ≠ ⊤ := by
    obtain ⟨z,hz⟩ := w
    intro e
    exact hz (show z ∈ equal from e ▸ AffineSubspace.mem_top ℝ Z z)
  rw [ae_iff]
  simpa only [not_not] using Measure.addHaar_affineSubspace μ equal proper

theorem eventually_no_ties (h : H) (K : Set Z) (witness : ∀ i ∈ p.bounds.upper ∪ p.bounds.lower,
    ∀ j ∈ p.bounds.upper ∪ p.bounds.lower, i ≠ j → ∃ z, p.bounds.value i h z ≠ p.bounds.value j h z) :
    ∀ᶠ x in 𝓝 h, ∀ᵐ z ∂μ.restrict K,
      Set.InjOn (fun i => p.bounds.value i x z) (↑(p.bounds.upper ∪ p.bounds.lower) : Set I) := by
  let L := p.bounds.upper ∪ p.bounds.lower
  have pair (i j : I) : ∀ᶠ x in 𝓝 h, i ∈ L → j ∈ L → i ≠ j →
      ∃ z, p.bounds.value i x z ≠ p.bounds.value j x z := by
    by_cases a : i ∈ L ∧ j ∈ L ∧ i ≠ j
    · obtain ⟨z,diff⟩ := witness i a.1 j a.2.1 a.2.2
      have v (k : I) : Continuous (fun x => p.bounds.value k x z) := (p.bounds.slope k).continuous.add continuous_const
      rcases lt_or_gt_of_ne diff with lt | lt
      · exact ((v i).continuousAt.eventually_lt (v j).continuousAt lt).mono fun _ d _ _ _ => ⟨z,d.ne⟩
      · exact ((v j).continuousAt.eventually_lt (v i).continuousAt lt).mono fun _ d _ _ _ => ⟨z,d.ne'⟩
    · exact Eventually.of_forall fun _ u v ne => (a ⟨u,v,ne⟩).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i)] with x all
  apply ae_restrict_of_ae
  have pairs (i j : I) : ∀ᵐ z ∂μ, i ∈ L → j ∈ L → i ≠ j → p.bounds.value i x z ≠ p.bounds.value j x z := by
    by_cases a : i ∈ L ∧ j ∈ L ∧ i ≠ j
    · exact (p.null_eq x (all i j a.1 a.2.1 a.2.2)).mono fun _ d _ _ _ => d
    · exact ae_of_all _ fun _ u v ne => (a ⟨u,v,ne⟩).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (pairs i)] with z allz
  exact fun i hi j hj eq => Classical.byContradiction (fun ne => allz i j hi hj ne eq)

end PlanarWL.Sections.System
