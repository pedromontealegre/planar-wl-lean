import PlanarWL.PoleDisks

/-! Unicidad de las coordenadas ecuatoriales en los sectores del polígono
regular. La forma lineal normal a cada lado alcanza su máximo exactamente
en sus dos extremos. -/

namespace PlanarWL

open scoped ComplexConjugate Classical
variable {n : ℕ} [NeZero n]

private theorem real_char (i : ZMod n) :
    (ZMod.stdAddChar i).re = Real.cos (2 * Real.pi * i.val / n) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem max_nonzero_char (size : 3 ≤ n) {i : ZMod n} (ne : i ≠ 0) :
    (ZMod.stdAddChar i).re ≤ (ZMod.stdAddChar (1 : ZMod n)).re := by
  letI : Fact (1 < n) := ⟨by omega⟩
  rw [real_char,real_char,ZMod.val_one,Nat.cast_one,mul_one]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi : (1 : ℝ) ≤ i.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp ne))
  have upper : (i.val : ℝ)+1 ≤ n := by exact_mod_cast ZMod.val_lt i
  let d := 2*Real.pi / n
  have pos : 0 < d := by dsimp [d]; positivity
  have fin : d*n = 2*Real.pi := div_mul_cancel₀ _ hn.ne'
  have angle : 2*Real.pi*i.val/n = d*i.val := by dsimp [d]; ring
  rw [angle]
  change Real.cos (d * i.val) ≤ Real.cos d
  by_cases small : d*i.val ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi pos.le small (by simpa using mul_le_mul_of_nonneg_left hi pos.le)
  · rw [← Real.cos_two_pi_sub (d*i.val)]
    have h := mul_le_mul_of_nonneg_left upper pos.le
    exact Real.cos_le_cos_of_nonneg_of_le_pi pos.le (by linarith) (by nlinarith)

private theorem char_step_lt_one (size : 3 ≤ n) : (ZMod.stdAddChar (1 : ZMod n)).re < 1 := by
  letI : Fact (1 < n) := ⟨by omega⟩
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  rw [real_char,ZMod.val_one,Nat.cast_one,mul_one,← Real.cos_zero]
  apply Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨by positivity,?_⟩ (by positivity)
  apply (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
  nlinarith [Real.pi_pos]

noncomputable def regularChordForm (i : ZMod n) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ((equatorPoint i).1 + (equatorPoint (i+1)).1) • LinearMap.fst ℝ ℝ ℝ +
  ((equatorPoint i).2 + (equatorPoint (i+1)).2) • LinearMap.snd ℝ ℝ ℝ

private theorem chord_value (i j : ZMod n) : regularChordForm i (equatorPoint j) =
    (ZMod.stdAddChar (i-j)).re + (ZMod.stdAddChar (i+1-j)).re := by
  rw [← equatorPoint_dot,← equatorPoint_dot]
  simp [regularChordForm,planarDot]
  ring

noncomputable def regularChordLevel (n : ℕ) [NeZero n] : ℝ := 1 + (ZMod.stdAddChar (1 : ZMod n)).re

theorem regularChordLevel_pos (size : 3 ≤ n) : 0 < regularChordLevel n := by
  letI : Fact (1 < n) := ⟨by omega⟩
  have hn : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have angle : 2*Real.pi/n < Real.pi := (div_lt_iff₀ hn').mpr (by nlinarith [Real.pi_pos])
  have lower : -1 < Real.cos (2*Real.pi/n) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by positivity,angle.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ angle
  rw [regularChordLevel,real_char,ZMod.val_one,Nat.cast_one,mul_one]
  linarith

theorem regularChord_ends (i : ZMod n) :
    regularChordForm i (equatorPoint i) = regularChordLevel n ∧ regularChordForm i (equatorPoint (i+1)) = regularChordLevel n := by
  have h : i-(i+1) = -1 := by abel
  simp [chord_value,h,regularPin_neg,regularChordLevel,add_comm]

theorem regularChord_strict (size : 3 ≤ n) {i j : ZMod n} (off : ¬ (j = i ∨ j = i+1)) :
    regularChordForm i (equatorPoint j) < regularChordLevel n := by
  rw [chord_value]
  have a := max_nonzero_char size (sub_ne_zero.mpr (fun eq => off (Or.inl eq.symm)) : i-j ≠ 0)
  have b := max_nonzero_char size (sub_ne_zero.mpr (fun eq => off (Or.inr eq.symm)) : i+1-j ≠ 0)
  unfold regularChordLevel
  linarith [char_step_lt_one size]

theorem regularChord_le (size : 3 ≤ n) (i j : ZMod n) : regularChordForm i (equatorPoint j) ≤ regularChordLevel n := by
  by_cases h : j=i ∨ j=i+1
  · rcases h with hj | hj
    · rw [hj,(regularChord_ends i).1]
    · rw [hj,(regularChord_ends i).2]
  · exact (regularChord_strict size h).le

variable {V : Type*} [Fintype V] {G : Graph V}

/-- Si dos proyecciones coinciden y cada fila está apoyada en un sector,
coinciden todos sus pesos ecuatoriales, incluso sobre un rayo común. -/
theorem equatorial_weights_of_equal_projection {F : Set V} (c : ZMod n ↪ V) (size : 3 ≤ n)
    {x y : V} (sx : ∃ i, ∀ j, 0 < boundaryWeights G F x (c j) → j = i ∨ j = i+1)
    (sy : ∃ i, ∀ j, 0 < boundaryWeights G F y (c j) → j = i ∨ j = i+1)
    (eq : harmonicPlacement G F (equatorPins c) x = harmonicPlacement G F (equatorPins c) y) :
    ∀ j, boundaryWeights G F x (c j) = boundaryWeights G F y (c j) := by
  obtain ⟨i,hx⟩ := sx
  obtain ⟨k,hy⟩ := sy
  let w (v : V) (j : ZMod n) := boundaryWeights G F v (c j)
  have nn (v j) : 0 ≤ w v j := hitLimit_nonneg (transition_stochastic G) _ _ _ _
  have atForm (h : ZMod n) := congrArg (regularChordForm h) ((equatorPlacement_sector c size hx).symm.trans (eq.trans (equatorPlacement_sector c size hy)))
  simp only [map_add,map_smul,smul_eq_mul] at atForm
  have li := atForm i
  have lk := atForm k
  rw [(regularChord_ends i).1,(regularChord_ends i).2] at li
  rw [(regularChord_ends k).1,(regularChord_ends k).2] at lk
  have deficit (v : V) (a b : ZMod n) : 0 ≤ w v b * (regularChordLevel n - regularChordForm a (equatorPoint b)) :=
    mul_nonneg (nn v b) (sub_nonneg.mpr (regularChord_le size a b))
  change w x i * _ + w x (i+1) * _ = w y k * _ + w y (k+1) * _ at li lk
  have vanishes (b : ZMod n) (atEnd : b = k ∨ b = k+1) (pos : 0 < w y b) : b = i ∨ b = i+1 := by
    by_contra off
    have strict := mul_pos pos (sub_pos.mpr (regularChord_strict size off))
    rcases atEnd with h | h <;> rw [h] at strict <;> nlinarith only [strict,li,lk,deficit y i k,deficit y i (k+1),deficit x k i,deficit x k (i+1)]
  have both (j : ZMod n) (pos : 0 < w y j) := vanishes j (hy j pos) pos
  have sums := (equatorPlacement_sector c size hx).symm.trans (eq.trans (equatorPlacement_sector c size both))
  have zero : (w x i-w y i) • equatorPoint i + (w x (i+1)-w y (i+1)) • equatorPoint (i+1) = 0 := by
    simp only [sub_smul]
    change w x i • _ + w x (i+1) • _ = w y i • _ + w y (i+1) • _ at sums
    rw [show w x i • equatorPoint i - w y i • equatorPoint i + (w x (i+1) • equatorPoint (i+1) - w y (i+1) • equatorPoint (i+1)) =
      (w x i • equatorPoint i + w x (i+1) • equatorPoint (i+1)) - (w y i • equatorPoint i + w y (i+1) • equatorPoint (i+1)) by abel,sums,sub_self]
  obtain ⟨one,two⟩ := next_directions_independent size i _ _ zero
  intro j
  by_cases inside : j=i ∨ j=i+1
  · rcases inside with rfl | rfl
    · exact sub_eq_zero.mp one
    · exact sub_eq_zero.mp two
  · exact (le_antisymm (le_of_not_gt (fun h => inside (hx j h))) (nn x j)).trans
      (le_antisymm (le_of_not_gt (fun h => inside (both j h))) (nn y j)).symm

end PlanarWL
