import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Planaridad por dibujos rectilíneos y un certificado para dibujos con
vértices en una parábola. El criterio parabólico solo se usa para los testigos. -/

namespace PlanarWL

variable {V : Type*}

/-- Un dibujo inyectivo en el plano. Los interiores de aristas distintas
son disjuntos y ningún tercer vértice está en el interior de una arista. -/
def Drawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
    (∀ u v x, G.Adj u v → x ≠ u → x ≠ v → p x ∉ openSegment ℝ (p u) (p v)) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) →
      Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p x) (p y))

def Planar (G : SimpleGraph V) : Prop := ∃ p : V → ℝ × ℝ, Drawing G p

private def point (a : ℤ) : ℝ × ℝ := (a, (a : ℝ)^2)
private def height (a b : ℤ) (p : ℝ × ℝ) : ℝ := p.2 - (a + (b : ℝ)) * p.1 + a * (b : ℝ)

/-- Signo de la altura de la parábola en `x` sobre la cuerda de `a` a `b`. -/
def chord (a b x : ℤ) : ℤ := (x - a) * (x - b)

private theorem height_point (a b x : ℤ) : height a b (point x) = (chord a b x : ℝ) := by
  simp only [height, point, chord, Int.cast_mul, Int.cast_sub]
  ring

private theorem height_mix (a b : ℤ) (p q : ℝ × ℝ) {s t : ℝ} (h : s + t = 1) :
    height a b (s • p + t • q) = s * height a b p + t * height a b q := by
  have hs : s = 1 - t := by linarith
  subst s
  simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem on_line {a b : ℤ} {p : ℝ × ℝ} (h : p ∈ openSegment ℝ (point a) (point b)) :
    height a b p = 0 := by
  obtain ⟨s,t,_,_,hst,rfl⟩ := h
  simp [height_mix a b _ _ hst, height_point, chord]

/-- Ambos extremos están en el mismo semiplano cerrado y al menos uno
pertenece al semiplano abierto. Se permite un extremo común. -/
def SameSide (r s : ℤ) : Prop :=
  (0 ≤ r ∧ 0 ≤ s ∧ 0 < r + s) ∨ (r ≤ 0 ∧ s ≤ 0 ∧ r + s < 0)

instance (r s : ℤ) : Decidable (SameSide r s) := inferInstanceAs (Decidable (_ ∨ _))

private theorem separate {a b c d : ℤ} (h : SameSide (chord a b c) (chord a b d)) :
    Disjoint (openSegment ℝ (point a) (point b)) (openSegment ℝ (point c) (point d)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have zero := on_line hp
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hq
  rw [height_mix a b _ _ hst, height_point, height_point] at zero
  let r := chord a b c
  let v := chord a b d
  change SameSide r v at h
  change s * (r : ℝ) + t * (v : ℝ) = 0 at zero
  rcases h with ⟨hr,hv,hsum⟩ | ⟨hr,hv,hsum⟩
  · obtain hr' | hv' : 0 < r ∨ 0 < v := by omega
    · exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hs (by exact_mod_cast hr'))
        (mul_nonneg ht.le (by exact_mod_cast hv)))) zero
    · exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hs.le (by exact_mod_cast hr))
        (mul_pos ht (by exact_mod_cast hv')))) zero
  · obtain hr' | hv' : r < 0 ∨ v < 0 := by omega
    · exact (ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs (by exact_mod_cast hr'))
        (mul_nonpos_of_nonneg_of_nonpos ht.le (by exact_mod_cast hv)))) zero
    · exact (ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs.le
        (by exact_mod_cast hr)) (mul_neg_of_pos_of_neg ht (by exact_mod_cast hv')))) zero

theorem planar_of_chords (G : SimpleGraph V) (i : V → ℤ) (hi : Function.Injective i)
    (cert : ∀ u v x y, G.Adj u v → G.Adj x y → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) →
      SameSide (chord (i u) (i v) (i x)) (chord (i u) (i v) (i y)) ∨
      SameSide (chord (i x) (i y) (i u)) (chord (i x) (i y) (i v))) : Planar G := by
  refine ⟨fun x => point (i x), ?_, ?_, ?_⟩
  · intro x y h
    apply hi
    have hxy : (i x : ℝ) = (i y : ℝ) := congrArg Prod.fst h
    exact_mod_cast hxy
  · intro u v x _ hxu hxv h
    have hz : (chord (i u) (i v) (i x) : ℝ) = 0 := (height_point ..).symm.trans (on_line h)
    have hz' : chord (i u) (i v) (i x) = 0 := by exact_mod_cast hz
    rcases mul_eq_zero.mp hz' with h | h
    · exact hxu (hi (sub_eq_zero.mp h))
    · exact hxv (hi (sub_eq_zero.mp h))
  · intro u v x y huv hxy h₁ h₂
    rcases cert u v x y huv hxy h₁ h₂ with h | h
    · exact separate h
    · exact (separate h).symm

end PlanarWL
