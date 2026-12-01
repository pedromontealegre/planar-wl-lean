import PlanarWL.Geometry
import PlanarWL.Spectrum
import Mathlib.Tactic.LinearCombination

/-! Identificación y órbitas a partir de un Gram coherente de dimensión
ambiente dos. La prueba usa las dos proyecciones escalares sobre una base.
Admite nubes degeneradas, un punto en el origen y colores de arcos. -/

namespace PlanarWL

private abbrev Vec2 := Fin 2 → ℝ
private def scalar (x y : Vec2) := x 0 * y 0 + x 1 * y 1
private def area (x y : Vec2) := x 0 * y 1 - x 1 * y 0
private def minor (a b : Vec2) := scalar a a * scalar b b - (scalar b a)^2

private theorem minor_eq (a b : Vec2) : minor a b = (area a b)^2 := by
  unfold minor scalar area
  ring

private theorem expansion (a b x y : Vec2) :
    minor a b * scalar x y =
      scalar b b * scalar x a * scalar y a + scalar a a * scalar x b * scalar y b -
        scalar b a * (scalar x a * scalar y b + scalar x b * scalar y a) := by
  unfold minor scalar
  ring

private theorem scalar_zero {x : Vec2} (h : scalar x x = 0) : x = 0 := by
  obtain ⟨h₀,h₁⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp h
  funext i
  fin_cases i
  · exact mul_self_eq_zero.mp h₀
  · exact mul_self_eq_zero.mp h₁

private theorem projections {a b x y : Vec2} (basis : area a b ≠ 0)
    (h : scalar x a = scalar y a) (k : scalar x b = scalar y b) : x = y := by
  have h₀ : area a b * (x 0 - y 0) = 0 := by
    unfold area scalar at *
    linear_combination (b 1) * h - (a 1) * k
  have h₁ : area a b * (x 1 - y 1) = 0 := by
    unfold area scalar at *
    linear_combination (a 0) * k - (b 0) * h
  funext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left basis)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left basis)

private theorem unique_on_axis {a x y : Vec2} (ha : scalar a a ≠ 0) (axis : area a y = 0)
    (proj : scalar x a = scalar y a) (norm : scalar x x = scalar y y) : x = y := by
  have same : minor a x = minor a y := by simp only [minor, norm, proj]
  rw [minor_eq, minor_eq, axis, zero_pow (by decide : 2 ≠ 0)] at same
  have hx : area a x = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp same
  let b : Vec2 := ![-a 1, a 0]
  have hb : area a b = scalar a a := by simp [b, area, scalar]
  have rot (v : Vec2) : scalar v b = area a v := by simp [b, scalar, area]; ring
  exact projections (hb ▸ ha) proj (by rw [rot, rot, hx, axis])

private theorem gram_two {I : Type*} (p : I → Vec2) :
    gram p = fun i j => scalar (p i) (p j) := by
  funext i j
  simp [gram, scalar, Fin.sum_univ_two]

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- Con una realización inyectiva en el plano cuyo Gram es función del color
de pareja, toda coincidencia diagonal se levanta a un isomorfismo coloreado. -/
theorem orbit_of_plane_gram (p : V → Fin 2 → ℝ) (inj : Function.Injective p)
    (coherent : Agrees G G (gram p) (gram p)) {z : V} {w : W}
    (diag : profile G z z = profile H w w) : ∃ f : Iso G H, f.bij z = w := by
  classical
  have source := coherent
  rw [gram_two] at source
  by_cases base : ∃ a b, area (p a) (p b) ≠ 0
  · obtain ⟨a,b,basis⟩ := base
    obtain ⟨q,_,across⟩ := transport_cloud p inj coherent (twoEquivalent_of_diagonal diag)
    rw [gram_two, gram_two] at across
    obtain ⟨e,ez,colA,colB⟩ := align_two_columns a b diag
    have ca (x) := across (colA x)
    have cb (x) := across (colB x)
    dsimp only at ca cb
    have det : minor (p a) (p b) = minor (q (e a)) (q (e b)) := by
      simp only [minor, ca, cb]
    have nz : minor (p a) (p b) ≠ 0 := by rw [minor_eq]; exact pow_ne_zero _ basis
    have aligned (x y : V) : scalar (p x) (p y) = scalar (q (e x)) (q (e y)) := by
      apply mul_left_cancel₀ nz
      calc
        _ = minor (q (e a)) (q (e b)) * scalar (q (e x)) (q (e y)) := by
          rw [expansion, expansion]
          simp only [ca, cb]
        _ = _ := by rw [det]
    have ha : scalar (p a) (p a) ≠ 0 := by
      intro zero
      exact basis (by rw [scalar_zero zero]; simp [area])
    refine ⟨isoOfProfiles e (fun x y => ?_), ez⟩
    by_cases axis : area (p a) (p x) = 0
    · apply profile_reverse
      apply pair_of_separation colA across aligned
      intro v hv _
      exact inj (unique_on_axis ha axis (source hv)
        (source (profile_right_endpoint (profile_reverse hv))))
    · apply pair_of_separation colA across aligned
      intro v hv hd
      apply inj
      apply projections axis (source hv)
      simpa only [scalar, mul_comm (p x 0), mul_comm (p x 1)] using hd
  · push_neg at base
    by_cases nonzero : ∃ a, scalar (p a) (p a) ≠ 0
    · obtain ⟨a,ha⟩ := nonzero
      apply orbit_of_injectiveRow (a := a) _ diag
      intro x y same
      exact inj (unique_on_axis ha (base a y) (source (profile_reverse same))
        (source (profile_right_endpoint same)))
    · push_neg at nonzero
      apply orbit_of_injectiveRow (a := z) _ diag
      exact fun x y _ => inj ((scalar_zero (nonzero x)).trans (scalar_zero (nonzero y)).symm)

theorem plane_gram_identified (p : V → Fin 2 → ℝ) (inj : Function.Injective p)
    (coherent : Agrees G G (gram p) (gram p)) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  LiftsOrbits.identifies (fun _ _ => orbit_of_plane_gram p inj coherent) eqv

end PlanarWL
