import PlanarWL.ReflectedDrawing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Posiciones horizontales de la sección 4. Las coordenadas son sumas
ponderadas de las raíces de la unidad. Incluye el giro de orden dos
que aparece cuando el ciclo es un cuadrado. -/

namespace PlanarWL
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

private noncomputable def position (G : Graph V) (c : ZMod n → V) (weight : StableColor → ℝ) (x : V) : ℂ :=
  ∑ i, (weight (profile G x (c i)) : ℂ) * ZMod.stdAddChar i

noncomputable def polygonMean (weights : ZMod n → ℝ) : ℝ × ℝ :=
  Complex.equivRealProdLm (∑ i, (weights i : ℂ) * ZMod.stdAddChar i)

theorem polygonMean_eq_sum (w : ZMod n → ℝ) :
    polygonMean w = ∑ i, w i • Complex.equivRealProdLm (ZMod.stdAddChar i) := by
  unfold polygonMean
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Complex.real_smul] using Complex.equivRealProdLm.map_smul (w i) (ZMod.stdAddChar i)

noncomputable def polygonPosition (G : Graph V) (c : ZMod n → V) (weight : StableColor → ℝ) (x : V) : ℝ × ℝ :=
  polygonMean (fun j => weight (profile G x (c j)))

theorem regularPin_neg (i : ZMod n) : ZMod.stdAddChar (-i) = conj (ZMod.stdAddChar i) := by
  rw [AddChar.map_neg_eq_inv]
  exact Complex.inv_eq_conj (Circle.norm_coe _)

/-- Las simetrías requeridas por el argumento de discrepancia se deducen de
los pesos por letra y de la frontera regular. Solo se pide la inyectividad
de las palabras y la geometría de los discos de origen. -/
theorem drawn_cycle_of_regular_polygon (size : 3 ≤ n) (c : ZMod n → V) (weight : StableColor → ℝ)
    (r : StableColor → Prop) (visible : VisibleCycle G r (fun i : ℤ => c i))
    (inj : Function.Injective (cycleWord G (fun i : ℤ => c i)))
    (patch : WordPatches G (fun i : ℤ => c i) (polygonPosition G c weight)) : HasDrawnWordCycle G := by
  classical
  let ω := ZMod.stdAddChar (2 : ZMod n)
  let L := Complex.equivRealProdLm
  let turn := L.toLinearMap.comp ((LinearMap.mulLeft ℝ ω).comp L.symm.toLinearMap)
  have turn_apply (z : ℂ) : turn (L z) = L (ω*z) := by simp [turn,LinearMap.mulLeft_apply]
  have nontrivial : ω ≠ 1 := by
    intro eq
    have zero : (2 : ZMod n) = 0 := ZMod.injective_stdAddChar (eq.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have val : ((2 : ℕ) : ZMod n).val = 2 := ZMod.val_natCast_of_lt (by omega)
    change (2 : ZMod n).val = 2 at val
    rw [zero,ZMod.val_zero] at val
    omega
  refine ⟨r,(fun i : ℤ => c i),polygonPosition G c weight,turn,visible,inj,⟨patch⟩,?_,?_,?_⟩
  · intro t fixed
    obtain ⟨z,rfl⟩ := L.surjective t
    rw [turn_apply] at fixed
    have eq := L.injective fixed
    have z0 : z = 0 := (mul_eq_zero.mp (show (ω-1)*z = 0 by rw [sub_mul,one_mul,eq,sub_self])).resolve_left
      (sub_ne_zero.mpr nontrivial)
    rw [z0,map_zero]
  · intro x u reflected
    have colors (j : ZMod n) : profile G u (c j) = profile G x (c (-j)) := by
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j
      simpa [cycleWord,reflectWord] using congrFun reflected i
    have reflect : position G c weight u = conj (position G c weight x) := by
      unfold position
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.neg (ZMod n))
      intro i
      simp only [Equiv.neg_apply,map_mul,Complex.conj_ofReal,regularPin_neg,starRingEnd_self_apply,colors]
    change L (position G c weight u) = planeMirror (L (position G c weight x))
    rw [reflect]
    rfl
  · intro x u rotated
    have colors (j : ZMod n) : profile G u (c j) = profile G x (c (j-2)) := by
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j
      simpa only [reflectWord,cycleWord,show 2*0-(2*1-i) = i-2 by omega,Int.cast_sub,Int.cast_ofNat]
        using congrFun rotated i
    have rotate : position G c weight u = ω * position G c weight x := by
      unfold position
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.subRight (2 : ZMod n))
      intro i
      have pin : ZMod.stdAddChar i = ω * ZMod.stdAddChar (i-2) := by
        change _ = ZMod.stdAddChar (2 : ZMod n) * _
        rw [← AddChar.map_add_eq_mul,add_sub_cancel]
      simp only [Equiv.subRight_apply]
      exact (congrArg₂ (· * ·) (congrArg (fun h => (weight h : ℂ)) (colors i)) pin).trans
        (mul_left_comm _ _ _)
    change L (position G c weight u) = turn (L (position G c weight x))
    rw [turn_apply,rotate]

end PlanarWL
