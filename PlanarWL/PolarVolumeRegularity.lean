import PlanarWL.PolarSectionMeasure
import PlanarWL.ContinuousSections

/-! Regularidad de segundo orden del volumen en los soportes unidad.
La primera derivada suma áreas de facetas proyectadas. La segunda aplicación
del teorema de secciones da regularidad de clase C¹ para cada área. -/

namespace PlanarWL.Core

open Filter MeasureTheory Set PolarSections
open scoped Topology Classical

theorem Solid.polarVolume_contDiffAt (s : Solid) : ContDiffAt ℝ 2 s.polarVolume 1 := by
  let b := (primary s).bounds
  let μ := (volume : Measure Plane).restrict (baseSet s)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (base_compact s).measure_lt_top.ne
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (lineSet s)) :=
    isFiniteMeasure_restrict.mpr (line_compact s).measure_lt_top.ne
  have face (i : Fin s.order) : ContDiffAt ℝ 1 (fun h => μ.real (b.face i h)) 1 := by
    apply ContDiffAt.congr_of_eventuallyEq _ (face_eq_width s i)
    apply (secondary s i).bounds.contDiffAt_volume_one
    filter_upwards [secondary_no_ties s i (lineSet s)] with h ties
    exact ⟨ContinuousOn.integrableOn_compact (line_compact s)
      ((secondary s i).bounds.cont_width h).continuousOn,ties⟩
  let grad (h : Fin s.order → ℝ) := (∑ i ∈ b.upper, μ.real (b.face i h) • b.slope i) -
    ∑ i ∈ b.lower, μ.real (b.face i h) • b.slope i
  have smooth : ContDiffAt ℝ 1 grad 1 :=
    (ContDiffAt.sum (fun i _ => (face i).smul contDiffAt_const)).sub
      (ContDiffAt.sum (fun i _ => (face i).smul contDiffAt_const))
  apply ContDiffAt.congr_of_eventuallyEq _ (volume_eq_width s)
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨grad,⟨_,primary_no_ties s (baseSet s),?_⟩,smooth⟩
  intro h ties
  exact b.hasFDerivAt_volume (μ := μ) h
    (ContinuousOn.integrableOn_compact (base_compact s) (b.cont_width h).continuousOn) ties

end PlanarWL.Core
