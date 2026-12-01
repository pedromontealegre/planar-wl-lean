import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.Lattice

/-! Variación del volumen por secciones en rectas paralelas. En cada recta,
las desigualdades dan un máximo de cotas inferiores y un mínimo de cotas
superiores. Fuera de los empates sus derivadas son las de los dos extremos. -/

namespace PlanarWL.Sections

open Filter Set MeasureTheory
open scoped Topology Classical

variable {I H Z : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Z]

structure Bounds (I H Z : Type*) [DecidableEq I] [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Z] where
  upper : Finset I
  lower : Finset I
  upper_nonempty : upper.Nonempty
  lower_nonempty : lower.Nonempty
  disjoint : Disjoint upper lower
  slope : I → H →L[ℝ] ℝ
  offset : I → Z → ℝ
  cont : ∀ i, Continuous (offset i)

namespace Bounds

variable (b : Bounds I H Z)

def value (i : I) (h : H) (z : Z) := b.slope i h + b.offset i z

noncomputable def high (h : H) (z : Z) :=
  b.upper.inf' b.upper_nonempty (fun i => b.value i h z)

noncomputable def low (h : H) (z : Z) :=
  b.lower.sup' b.lower_nonempty (fun i => b.value i h z)

noncomputable def width (h : H) (z : Z) := max (b.high h z - b.low h z) 0

def face (i : I) (h : H) : Set Z := {z |
  (∀ j ∈ b.upper, b.value i h z ≤ b.value j h z) ∧
  (∀ j ∈ b.lower, b.value j h z ≤ b.value i h z)}

omit [Fintype I] in
theorem cont_width (h : H) : Continuous (b.width h) := by
  have v (i : I) : Continuous (b.value i h) := continuous_const.add (b.cont i)
  exact ((Continuous.finset_inf'_apply b.upper_nonempty (fun i _ => v i)).sub
    (Continuous.finset_sup'_apply b.lower_nonempty (fun i _ => v i))).max continuous_const

omit [Fintype I] in
theorem closed_face (i : I) (h : H) : IsClosed (b.face i h) := by
  have v (j : I) : Continuous (b.value j h) := continuous_const.add (b.cont j)
  simp only [face,Set.setOf_and,Set.setOf_forall]
  exact (isClosed_biInter fun j _ => isClosed_le (v i) (v j)).inter
    (isClosed_biInter fun j _ => isClosed_le (v j) (v i))

private noncomputable def density (h : H) (z : Z) : H →L[ℝ] ℝ :=
  (∑ i ∈ b.upper, (b.face i h).indicator (fun _ => b.slope i) z) -
    ∑ i ∈ b.lower, (b.face i h).indicator (fun _ => b.slope i) z

private theorem density_derivative (h : H) (z : Z)
    (distinct : Set.InjOn (fun i => b.value i h z) (↑(b.upper ∪ b.lower) : Set I)) :
    HasFDerivAt (fun x => b.width x z) (b.density h z) h := by
  obtain ⟨u,hu,minU⟩ := Finset.exists_mem_eq_inf' b.upper_nonempty (fun i => b.value i h z)
  obtain ⟨l,hl,maxL⟩ := Finset.exists_mem_eq_sup' b.lower_nonempty (fun i => b.value i h z)
  change b.high h z = _ at minU
  change b.low h z = _ at maxL
  have keep (i j : I) (hi : i ∈ b.upper ∪ b.lower) (hj : j ∈ b.upper ∪ b.lower)
      (ne : i ≠ j) (le : b.value i h z ≤ b.value j h z) :
      b.value i h z < b.value j h z := lt_of_le_of_ne le (fun e => ne (distinct hi hj e))
  have upper (i) (hi : i ∈ b.upper) : b.value u h z ≤ b.value i h z :=
    minU ▸ (show b.high h z ≤ b.value i h z from Finset.inf'_le (fun k => b.value k h z) hi)
  have lower (i) (hi : i ∈ b.lower) : b.value i h z ≤ b.value l h z :=
    maxL ▸ (show b.value i h z ≤ b.low h z from Finset.le_sup' (fun k => b.value k h z) hi)
  have differ : u ≠ l := fun eq => Finset.disjoint_left.mp b.disjoint hu (eq ▸ hl)
  have v (i : I) : Continuous (fun x => b.value i x z) := (b.slope i).continuous.add continuous_const
  have nearU : ∀ᶠ x in 𝓝 h, ∀ i ∈ b.upper, b.value u x z ≤ b.value i x z := by
    apply (eventually_all).mpr
    intro i
    by_cases a : i ∈ b.upper
    · by_cases eq : i=u
      · subst i; exact Eventually.of_forall fun _ _ => le_rfl
      have lt := keep u i (Finset.mem_union_left _ hu) (Finset.mem_union_left _ a) (Ne.symm eq) (upper i a)
      exact ((v u).continuousAt.eventually_lt (v i).continuousAt lt).mono fun _ le _ => le.le
    · exact Eventually.of_forall fun _ hi => (a hi).elim
  have nearL : ∀ᶠ x in 𝓝 h, ∀ i ∈ b.lower, b.value i x z ≤ b.value l x z := by
    apply eventually_all.mpr
    intro i
    by_cases a : i ∈ b.lower
    · by_cases eq : i=l
      · subst i; exact Eventually.of_forall fun _ _ => le_rfl
      have lt := keep i l (Finset.mem_union_right _ a) (Finset.mem_union_right _ hl) eq (lower i a)
      exact ((v i).continuousAt.eventually_lt (v l).continuousAt lt).mono fun _ le _ => le.le
    · exact Eventually.of_forall fun _ hi => (a hi).elim
  have near : ∀ᶠ x in 𝓝 h, b.high x z = b.value u x z ∧ b.low x z = b.value l x z := by
    filter_upwards [nearU,nearL] with x a c
    exact ⟨le_antisymm (Finset.inf'_le _ hu) (Finset.le_inf' _ _ a),
      le_antisymm (Finset.sup'_le _ _ c) (Finset.le_sup' (fun i => b.value i x z) hl)⟩
  have der (i : I) : HasFDerivAt (fun x => b.value i x z) (b.slope i) h :=
    (b.slope i).hasFDerivAt.add_const _
  rcases lt_or_gt_of_ne (fun e => differ (distinct (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hl) e)) with gap | gap
  · have empty (i : I) : z ∉ b.face i h := fun hi => (not_lt_of_ge ((hi.2 l hl).trans (hi.1 u hu))) gap
    simp only [density,Set.indicator_of_not_mem (empty _),Finset.sum_const_zero,sub_zero]
    apply (hasFDerivAt_const (0 : ℝ) h).congr_of_eventuallyEq
    filter_upwards [near,(v u).continuousAt.eventually_lt (v l).continuousAt gap] with x sides le
    simp [width,sides.1,sides.2,sub_nonpos.mpr le.le]
  · have au (i) (hi : i ∈ b.upper) : z ∈ b.face i h ↔ i = u := by
      refine ⟨fun f => distinct (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hu) (le_antisymm (f.1 u hu) (upper i hi)),?_⟩
      rintro rfl
      exact ⟨upper,fun j hj => (lower j hj).trans gap.le⟩
    have al (i) (hi : i ∈ b.lower) : z ∈ b.face i h ↔ i = l := by
      refine ⟨fun f => distinct (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hl) (le_antisymm (lower i hi) (f.2 l hl)),?_⟩
      rintro rfl
      exact ⟨fun j hj => gap.le.trans (upper j hj),lower⟩
    have one (S : Finset I) (k : I) (hk : k ∈ S) (active : ∀ i ∈ S, z ∈ b.face i h ↔ i=k) :
        ∑ i ∈ S, (b.face i h).indicator (fun _ => b.slope i) z = b.slope k := by
      rw [Finset.sum_eq_single_of_mem k hk (fun i hi ne =>
        Set.indicator_of_not_mem (fun mem => ne ((active i hi).mp mem)) _)]
      exact Set.indicator_of_mem ((active k hk).mpr rfl) _
    rw [density,one b.upper u hu au,one b.lower l hl al]
    apply ((der u).sub (der l)).congr_of_eventuallyEq
    filter_upwards [near,(v l).continuousAt.eventually_lt (v u).continuousAt gap] with x sides le
    simp [width,sides.1,sides.2,sub_nonneg.mpr le.le]

private noncomputable def bound : ℝ := ∑ i, ‖b.slope i‖

private theorem bound_diff (x y : H) (z : Z) : ‖b.width x z - b.width y z‖ ≤ (2*b.bound) * ‖x-y‖ := by
  let K := b.bound * ‖x-y‖
  have cap (i : I) : |b.value i x z - b.value i y z| ≤ K := by
    simpa [value,K,Real.norm_eq_abs,map_sub] using (b.slope i).le_opNorm (x-y) |>.trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖b.slope i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _))
  have upper (a c : H) (h : ∀ i, b.value i a z - b.value i c z ≤ K) : b.high a z - b.high c z ≤ K := by
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_inf' b.upper_nonempty (fun i => b.value i c z)
    change b.high c z = _ at eq
    rw [eq]
    exact (sub_le_sub_right (Finset.inf'_le _ hi) _).trans (h i)
  have lower (a c : H) (h : ∀ i, b.value i a z - b.value i c z ≤ K) : b.low a z - b.low c z ≤ K := by
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' b.lower_nonempty (fun i => b.value i a z)
    change b.low a z = _ at eq
    rw [eq]
    exact (sub_le_sub_left (Finset.le_sup' _ hi) _).trans (h i)
  have hx (i) := (abs_le.mp (cap i)).2
  have hy (i) : b.value i y z - b.value i x z ≤ K := by linarith [(abs_le.mp (cap i)).1]
  have a := upper x y hx
  have c := upper y x hy
  have d := lower x y hx
  have f := lower y x hy
  exact (abs_max_sub_max_le_abs _ _ 0).trans (abs_le.mpr ⟨by dsimp [K] at *; linarith,by dsimp [K] at *; linarith⟩)

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

/-- La derivada es la suma de las áreas de las facetas proyectadas,
ponderada por la derivada de la altura de cada extremo. -/
theorem hasFDerivAt_volume (h : H) (integrable : Integrable (b.width h) μ)
    (ties : ∀ᵐ z ∂μ, Set.InjOn (fun i => b.value i h z) (↑(b.upper ∪ b.lower) : Set I)) :
    HasFDerivAt (fun x => ∫ z, b.width x z ∂μ)
      ((∑ i ∈ b.upper, μ.real (b.face i h) • b.slope i) -
        ∑ i ∈ b.lower, μ.real (b.face i h) • b.slope i) h := by
  let g (i : I) := (b.face i h).indicator (fun _ : Z => b.slope i)
  have ig (i : I) : Integrable (g i) μ := (integrable_const _).indicator (b.closed_face i h).measurableSet
  have ids (S : Finset I) : Integrable (fun z => ∑ i ∈ S, g i z) μ := integrable_finset_sum S fun i _ => ig i
  have deriv := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ) (x₀ := h) (ε := 1)
    (F := fun x z => b.width x z) (F' := b.density h) (bound := fun _ => 2*b.bound) zero_lt_one
    (fun x _ => (b.cont_width x).aestronglyMeasurable) integrable ((ids b.upper).sub (ids b.lower)).aestronglyMeasurable
    (ae_of_all _ fun z x _ => b.bound_diff x h z) (integrable_const _) (ties.mono fun z t => b.density_derivative h z t)
  have eval (S : Finset I) : (∫ z, ∑ i ∈ S, g i z ∂μ) = ∑ i ∈ S, μ.real (b.face i h) • b.slope i := by
    rw [integral_finset_sum S (fun i _ => ig i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (b.closed_face i h).measurableSet
  convert deriv.2 using 1
  change _ = ∫ z, (∑ i ∈ b.upper, g i z) - ∑ i ∈ b.lower, g i z ∂μ
  rw [integral_sub (ids _) (ids _),eval,eval]

end Bounds
end PlanarWL.Sections
