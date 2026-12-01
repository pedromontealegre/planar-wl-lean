import PlanarWL.PolarSectionCoordinates
import PlanarWL.SectionTies

namespace PlanarWL.Core.PolarSections

open Matrix MeasureTheory Filter Set
open scoped Topology Classical

abbrev Plane := ℝ × ℝ

noncomputable def primary (s : Solid) : Sections.System (Fin s.order) (Fin s.order → ℝ) Plane where
  vertical := T s
  lateral j := R s j • ContinuousLinearMap.fst ℝ ℝ ℝ + Z s j • ContinuousLinearMap.snd ℝ ℝ ℝ
  height j := ContinuousLinearMap.proj j
  positive := (t_signs s).1
  negative := (t_signs s).2

noncomputable def secondary (s : Solid) (i : Fin s.order) : Sections.System (Fin s.order) (Fin s.order → ℝ) ℝ where
  vertical j := D s i j (R s)
  lateral j := D s i j (Z s) • ContinuousLinearMap.id ℝ ℝ
  height j := T s i • (T s i • ContinuousLinearMap.proj j - T s j • ContinuousLinearMap.proj i)
  positive := (d_signs s i).1
  negative := (d_signs s i).2

theorem primary_value (s : Solid) (i : Fin s.order) (h : Fin s.order → ℝ) (p : Plane) :
    (primary s).bounds.value i h p = (h i - (R s i*p.1 + Z s i*p.2)) / T s i := by
  rw [Sections.System.value]; rfl

theorem secondary_value (s : Solid) (i j : Fin s.order) (h : Fin s.order → ℝ) (z : ℝ) :
    (secondary s i).bounds.value j h z = (S s i j h - D s i j (Z s)*z) / D s i j (R s) := by
  rw [Sections.System.value]; rfl

def chart (y : Plane × ℝ) := physical y.2 y.1.1 y.1.2

def basePoint (v : Fin 3 → ℝ) : Plane := (v 1-7*v 0, v 2-49*v 0-11*(v 1-7*v 0))

theorem base_chart (y : Plane × ℝ) : basePoint (chart y) = y.1 := by
  ext <;> simp [basePoint,chart,physical]
  ring

theorem primary_region (s : Solid) (h : Fin s.order → ℝ) : (primary s).region h = chart ⁻¹' s.polarRegion h := by
  ext y
  change (∀ i, T s i ≠ 0 → T s i*y.2 + (R s i*y.1.1 + Z s i*y.1.2) ≤ h i) ↔ ∀ i, (s.vertexMatrix *ᵥ chart y) i ≤ h i
  simp only [chart,score,add_assoc]
  exact ⟨fun a i => a i (t_ne s i),fun a i _ => a i⟩

/-- Los coeficientes nulos de una sección facial son redundantes en un
entorno de los soportes iniciales. Así se incluyen las facetas paralelas. -/
theorem eventually_face_region (s : Solid) (i : Fin s.order) :
    ∀ᶠ h in 𝓝 (1 : Fin s.order → ℝ), (secondary s i).region h = Prod.swap ⁻¹' (primary s).bounds.face i h := by
  have near (j : Fin s.order) : ∀ᶠ h in 𝓝 (1 : Fin s.order → ℝ),
      D s i j (R s) = 0 → D s i j (Z s) = 0 ∧ 0 ≤ S s i j h := by
    by_cases eq : j = i
    · subst j; simp [D,S]
    by_cases d : D s i j (R s) = 0
    · obtain ⟨e,a⟩ := inactive s eq d
      have cont : Continuous (fun h => S s i j h) := (secondary s i).height j |>.continuous
      exact (continuousAt_const.eventually_lt cont.continuousAt a).mono fun _ pos _ => ⟨e,pos.le⟩
    · simp [d]
  filter_upwards [eventually_all.mpr near] with h inactiveRows
  ext x
  let p := x.swap
  let t := (primary s).bounds.value i h p
  have cut (j : Fin s.order) :
      (s.vertexMatrix *ᵥ chart (p,t)) j ≤ h j ↔
      D s i j (R s)*x.2 + D s i j (Z s)*x.1 ≤ S s i j h := by
    have ident : (T s i)^2 * (h j - (s.vertexMatrix *ᵥ chart (p,t)) j) =
        S s i j h - (D s i j (R s)*x.2 + D s i j (Z s)*x.1) := by
      simp only [chart,score,p,t,primary_value,Prod.fst_swap,Prod.snd_swap,S,D]
      field_simp [t_ne s i]
      ring
    exact sub_nonneg.symm.trans (((mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero (t_ne s i))).symm).trans
      ((iff_of_eq (congrArg (fun v : ℝ => 0 ≤ v) ident)).trans sub_nonneg))
  change (∀ j, D s i j (R s) ≠ 0 → D s i j (R s)*x.2 + D s i j (Z s)*x.1 ≤ S s i j h) ↔ p ∈ (primary s).bounds.face i h
  rw [Sections.System.mem_face,primary_region]
  change _ ↔ ∀ j, (s.vertexMatrix *ᵥ chart (p,t)) j ≤ h j
  constructor
  · intro a j
    apply (cut j).mpr
    by_cases live : D s i j (R s) = 0
    · obtain ⟨e,l⟩ := inactiveRows j live
      simpa [live,e] using l
    · exact a j live
  · exact fun a j _ => (cut j).mp (a j)

theorem primary_no_ties (s : Solid) (K : Set Plane) :
    ∀ᶠ h in 𝓝 (1 : Fin s.order → ℝ), ∀ᵐ z ∂volume.restrict K,
      InjOn (fun j => (primary s).bounds.value j h z) (↑((primary s).bounds.upper ∪ (primary s).bounds.lower) : Set _) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply Sections.System.eventually_no_ties
  intro i _ j _ ne
  by_contra! equal
  have a := equal (0,0)
  have r := equal (1,0)
  simp only [primary_value,Pi.one_apply,mul_zero,add_zero,sub_zero,one_div,mul_one] at a r
  have ij := inv_inj.mp a
  rw [← ij] at r
  have sameR : R s i = R s j := by
    have := (div_left_inj' (t_ne s i)).mp r
    linarith
  have d : D s i j (R s) = 0 := by simp [D,← sameR,← ij]
  have pos := (inactive s ne.symm d).2
  simp [S,D,← ij] at pos

theorem secondary_no_ties (s : Solid) (i : Fin s.order) (K : Set ℝ) :
    ∀ᶠ h in 𝓝 (1 : Fin s.order → ℝ), ∀ᵐ z ∂volume.restrict K,
      InjOn (fun j => (secondary s i).bounds.value j h z) (↑((secondary s i).bounds.upper ∪ (secondary s i).bounds.lower) : Set _) := by
  apply Sections.System.eventually_no_ties
  intro j hj k hk ne
  have live {u : Fin s.order} (hu : u ∈ (secondary s i).bounds.upper ∪ (secondary s i).bounds.lower) :
      D s i u (R s) ≠ 0 := by
    rcases Finset.mem_union.mp hu with a | a
    · exact ((Sections.System.upper ..).mp a).ne'
    · exact ((Sections.System.lower ..).mp a).ne
  by_contra! equal
  have a := equal 0
  have b := equal 1
  simp only [secondary_value,mul_zero,sub_zero,mul_one,div_eq_div_iff (live hj) (live hk)] at a b
  rcases distinct_lines s ne (live hj) (live hk) with l | l
  · exact l (by linear_combination a-b)
  · exact l a

end PlanarWL.Core.PolarSections
