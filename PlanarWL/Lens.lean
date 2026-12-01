import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! La perturbación común de las subdivisiones dobles del §6.2.
El determinante cúbico certifica independencia afín de los cuatro clavos. -/

namespace PlanarWL.Lens

open Filter
open scoped Topology

abbrev Vec := Fin 3 → ℝ

noncomputable def middle (a b : Vec) : Vec := (2 : ℝ)⁻¹ • (a+b)

noncomputable def pin (m q : Vec) (t : ℝ) : Vec := (1+t) • m + t^2 • (q-m)

noncomputable def volume (d u v : Vec) : ℝ := Matrix.det ![d,u,v]

/-- La fórmula exacta incluye el coeficiente del término de orden cuatro. -/
theorem volume_pin (a b u v : Vec) (t : ℝ) :
    let m := middle a b
    volume (b-a) (pin m u t-a) (pin m v t-a) =
      t^3 * (volume (b-a) m (v-u) + t * volume (b-a) (u-m) (v-m)) := by
  simp [volume, Matrix.det_fin_three, pin, middle,Pi.smul_apply]
  ring

theorem affine_of_volume {a b u v : Vec} (h : volume (b-a) (u-a) (v-a) ≠ 0) :
    AffineIndependent ℝ ![a,b,u,v] := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mpr
  let index (i : {j : Fin 4 // j ≠ 0}) := i.val.pred i.property
  have inject : Function.Injective index := by
    intro i j eq
    exact Subtype.ext (by simpa only [index,Fin.succ_pred] using congrArg Fin.succ eq)
  have rows := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp index inject
  convert rows using 1
  funext i
  obtain ⟨i,hi⟩ := i
  fin_cases i <;> first | exact (hi rfl).elim | rfl

/-- Si el coeficiente cúbico es distinto de cero, los cuatro clavos son
afínmente independientes para todo parámetro positivo suficientemente pequeño. -/
theorem independent_lens_of_coefficient {a b u v : Vec}
    (nonzero : volume (b-a) (middle a b) (v-u) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineIndependent ℝ ![a,b,pin (middle a b) u t,pin (middle a b) v t] := by
  let m := middle a b
  let c := volume (b-a) m (v-u)
  let d := volume (b-a) (u-m) (v-m)
  have cont : ContinuousAt (fun t : ℝ => c+t*d) 0 := by fun_prop
  have nearby : ∀ᶠ t in 𝓝 (0 : ℝ), c+t*d ≠ 0 :=
    (cont.ne_iff_eventually_ne (continuousAt_const (y := (0 : ℝ)))).mp (by simpa using nonzero)
  filter_upwards [nearby.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)] with t ht pos
  apply affine_of_volume
  rw [volume_pin]
  exact mul_ne_zero (pow_ne_zero _ pos.ne') ht

/-- Los dos promedios de contactos quedan a lados opuestos del plano radial.
No se exige una orientación previa del par de gemelos. -/
theorem independent_lens {a b u v : Vec}
    (opposite : volume (b-a) (middle a b) u * volume (b-a) (middle a b) v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineIndependent ℝ ![a,b,pin (middle a b) u t,pin (middle a b) v t] := by
  let m := middle a b
  let c := volume (b-a) m (v-u)
  have difference : c = volume (b-a) m v - volume (b-a) m u := by
    simp [c,volume,Matrix.det_fin_three]
    ring
  have nonzero : c ≠ 0 := by
    intro eq
    have same := sub_eq_zero.mp (difference.symm.trans eq)
    change volume (b-a) m u * volume (b-a) m v < 0 at opposite
    rw [same] at opposite
    exact (not_lt_of_ge (mul_self_nonneg _)) opposite
  exact independent_lens_of_coefficient nonzero

/-- Un mismo t positivo separa todos los pares. Solo requieren el argumento
de soportes los pares cuyas posiciones ya coincidían en t = 0. -/
theorem eventually_injective {V M : Type*} [Finite V] [TopologicalSpace M] [T2Space M]
    (p : ℝ → V → M) (cont : ∀ x, ContinuousAt (fun t => p t x) 0)
    (coincident : ∀ x y, x ≠ y → p 0 x = p 0 y → ∀ᶠ t in 𝓝[>] (0 : ℝ), p t x ≠ p t y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (p t) := by
  have pair (x y : V) : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t x = p t y → x = y := by
    by_cases xy : x = y
    · exact Eventually.of_forall fun _ _ => xy
    by_cases same : p 0 x = p 0 y
    · exact (coincident x y xy same).mono fun _ ne eq => (ne eq).elim
    · have near := ((cont x).ne_iff_eventually_ne (cont y)).mp same
      exact (near.filter_mono nhdsWithin_le_nhds).mono fun _ ne eq => (ne eq).elim
  exact (eventually_all.mpr fun x => eventually_all.mpr (pair x)).mono fun _ h _ _ eq => h _ _ eq

end PlanarWL.Lens
