import PlanarWL.MovingSections
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Continuidad de las áreas que aparecen al derivar la longitud de las secciones. -/

namespace PlanarWL.Sections.Bounds

open Filter Set MeasureTheory
open scoped Topology Classical

variable {I H Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Z] (b : Bounds I H Z)

private theorem eventually_face (i : I) (hi : i ∈ b.upper ∪ b.lower) (h : H) (z : Z)
    (distinct : Set.InjOn (fun i => b.value i h z) (↑(b.upper ∪ b.lower) : Set I)) :
    ∀ᶠ x in 𝓝 h, z ∈ b.face i x ↔ z ∈ b.face i h := by
  have v (j : I) : Continuous (fun x => b.value j x z) := (b.slope j).continuous.add continuous_const
  have comp (j : I) : ∀ᶠ x in 𝓝 h, j ∈ b.upper ∪ b.lower →
      (b.value i x z ≤ b.value j x z ↔ b.value i h z ≤ b.value j h z) ∧
      (b.value j x z ≤ b.value i x z ↔ b.value j h z ≤ b.value i h z) := by
    by_cases hj : j ∈ b.upper ∪ b.lower
    · by_cases eq : i = j
      · subst j; simp
      rcases lt_or_gt_of_ne (fun e => eq (distinct hi hj e)) with lt | lt
      · filter_upwards [(v i).continuousAt.eventually_lt (v j).continuousAt lt] with x hx
        simp [hx.le,not_le.mpr hx,lt.le,not_le.mpr lt]
      · filter_upwards [(v j).continuousAt.eventually_lt (v i).continuousAt lt] with x hx
        simp [hx.le,not_le.mpr hx,lt.le,not_le.mpr lt]
    · simp [hj]
  filter_upwards [eventually_all.mpr comp] with x atX
  constructor
  · exact fun a => ⟨fun j hj => ((atX j (Finset.mem_union_left _ hj)).1).mp (a.1 j hj),
      fun j hj => ((atX j (Finset.mem_union_right _ hj)).2).mp (a.2 j hj)⟩
  · exact fun a => ⟨fun j hj => ((atX j (Finset.mem_union_left _ hj)).1).mpr (a.1 j hj),
      fun j hj => ((atX j (Finset.mem_union_right _ hj)).2).mpr (a.2 j hj)⟩

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

private theorem continuousAt_face_measure (i : I) (hi : i ∈ b.upper ∪ b.lower) (h : H)
    (ties : ∀ᵐ z ∂μ, Set.InjOn (fun i => b.value i h z) (↑(b.upper ∪ b.lower) : Set I)) :
    ContinuousAt (fun x => μ.real (b.face i x)) h := by
  let f (x : H) := (b.face i x).indicator (fun _ : Z => (1:ℝ))
  have val (x : H) : (∫ z, f x z ∂μ) = μ.real (b.face i x) := integral_indicator_one (b.closed_face i x).measurableSet
  simp_rw [← val]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun x => aestronglyMeasurable_const.indicator (b.closed_face i x).measurableSet
  · exact Eventually.of_forall fun x => ae_of_all _ fun z => by by_cases e : z ∈ b.face i x <;> simp [f,e]
  · exact integrable_const _
  · filter_upwards [ties] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [b.eventually_face i hi h z hz] with x eq
    by_cases e : z ∈ b.face i h
    · simp [f,e,eq.mpr e]
    · have ex : z ∉ b.face i x := fun a => e (eq.mp a)
      simp [f,e,ex]

theorem contDiffAt_volume_one (h : H)
    (localData : ∀ᶠ x in 𝓝 h, Integrable (b.width x) μ ∧
      ∀ᵐ z ∂μ, Set.InjOn (fun i => b.value i x z) (↑(b.upper ∪ b.lower) : Set I)) :
    ContDiffAt ℝ 1 (fun x => ∫ z, b.width x z ∂μ) h := by
  rw [contDiffAt_one_iff]
  refine ⟨_,_,localData,?_,fun x hx => b.hasFDerivAt_volume x hx.1 hx.2⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (tendsto_finset_sum _ fun i hi =>
    (b.continuousAt_face_measure i (Finset.mem_union_left _ hi) x hx.2).smul continuousAt_const).sub
    (tendsto_finset_sum _ fun i hi =>
      (b.continuousAt_face_measure i (Finset.mem_union_right _ hi) x hx.2).smul continuousAt_const)

end PlanarWL.Sections.Bounds
