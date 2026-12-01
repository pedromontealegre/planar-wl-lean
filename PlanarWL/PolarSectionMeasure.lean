import PlanarWL.PolarSectionSystems
import PlanarWL.PolarPerturbation

/-! Fórmulas de Fubini para el volumen del polar y las áreas proyectadas de
sus facetas. Todas las secciones cercanas a los soportes unidad caben en
proyecciones fijas del polar con soportes dos. -/

namespace PlanarWL.Core.PolarSections

open Matrix Set Filter MeasureTheory
open scoped Topology Classical

theorem chart_preserving : MeasurePreserving chart volume volume := by
  let vector (y : Plane × ℝ) : Fin 3 → ℝ := ![y.2,y.1.1,y.1.2]
  have swap : MeasurePreserving (@Prod.swap Plane ℝ) volume volume := Measure.measurePreserving_swap
  have pair := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ).symm
  have ins := MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have standard := ins.comp (pair.comp swap)
  have V : MeasurePreserving vector volume volume := by
    convert standard using 1
    funext y i
    fin_cases i <;> rfl
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![1,0,0],![7,1,0],![49,11,1]]
  have det : M.det = 1 := by
    rw [Matrix.det_fin_three]
    change (1:ℝ)*1*1 - 1*0*11 - 0*7*1 + 0*0*49 + 0*7*11 - 0*1*49 = 1
    norm_num
  have linear : MeasurePreserving M.toLin' volume volume := by
    refine ⟨M.toLin'.continuous_of_finiteDimensional.measurable,?_⟩
    simpa [det] using Real.map_matrix_volume_pi_eq_smul_volume_pi (show M.det ≠ 0 by rw [det]; norm_num)
  convert linear.comp V using 1
  funext y i
  fin_cases i <;> simp [M,vector,chart,physical,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

noncomputable def baseSet (s : Solid) : Set Plane := basePoint '' s.polarRegion (fun _ => 2)
noncomputable def lineSet (s : Solid) : Set ℝ := Prod.snd '' baseSet s

theorem base_compact (s : Solid) : IsCompact (baseSet s) := by
  apply (s.polarRegion_isCompact _).image
  unfold basePoint
  fun_prop

theorem line_compact (s : Solid) : IsCompact (lineSet s) := (base_compact s).image continuous_snd

theorem near_height (s : Solid) : ∀ᶠ h in 𝓝 (1 : Fin s.order → ℝ), ∀ i, h i ≤ 2 := by
  apply eventually_all.mpr
  intro i
  exact ((continuous_apply i).continuousAt.eventually_lt continuousAt_const (by norm_num : (1:Fin s.order → ℝ) i < 2)).mono
    fun _ lt => lt.le

private theorem primary_projects (s : Solid) {h : Fin s.order → ℝ} (bound : ∀ i, h i ≤ 2) :
    Prod.fst '' (primary s).region h ⊆ baseSet s := by
  rintro _ ⟨q,hq,rfl⟩
  rw [primary_region] at hq
  exact ⟨chart q,fun i => (hq i).trans (bound i),base_chart q⟩

theorem volume_eq_width (s : Solid) : s.polarVolume =ᶠ[𝓝 1]
    fun h => ∫ z in baseSet s, (primary s).bounds.width h z := by
  filter_upwards [near_height s] with h bound
  rw [← (primary s).volume_width h (primary_projects s bound),primary_region]
  exact (congrArg ENNReal.toReal (chart_preserving.measure_preimage
    (s.polarRegion_isCompact h).isClosed.measurableSet.nullMeasurableSet)).symm

theorem face_eq_width (s : Solid) (i : Fin s.order) :
    (fun h => (volume.restrict (baseSet s)).real ((primary s).bounds.face i h)) =ᶠ[𝓝 1]
    fun h => ∫ z in lineSet s, (secondary s i).bounds.width h z := by
  filter_upwards [near_height s,eventually_face_region s i] with h bound faceEq
  have inside : (primary s).bounds.face i h ⊆ baseSet s := fun z hz =>
    primary_projects s bound ⟨_,((primary s).mem_face i h z).mp hz,rfl⟩
  have project : Prod.fst '' (secondary s i).region h ⊆ lineSet s := by
    rintro _ ⟨q,hq,rfl⟩
    rw [faceEq] at hq
    exact ⟨q.swap,inside hq,rfl⟩
  rw [measureReal_restrict_apply ((primary s).bounds.closed_face i h).measurableSet,
    inter_eq_left.mpr inside,← (secondary s i).volume_width h project,faceEq]
  have swap : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
  exact (congrArg ENNReal.toReal (swap.measure_preimage
    ((primary s).bounds.closed_face i h).measurableSet.nullMeasurableSet)).symm

end PlanarWL.Core.PolarSections
