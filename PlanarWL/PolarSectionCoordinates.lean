import PlanarWL.ConvexModels

/-! Dos direcciones para cortar todos los polares y luego sus facetas.
Las coordenadas físicas son (t, 7t+r, 49t+11r+z). El determinante es uno. -/

namespace PlanarWL.Core.PolarSections

open Matrix

namespace Exact

def t (s : Solid) (i : Fin s.order) : Coeff := exactDot (s.coords i) ((1,0),(7,0),(49,0))
def r (s : Solid) (i : Fin s.order) : Coeff := exactDot (s.coords i) ((0,0),(1,0),(11,0))
def z (s : Solid) (i : Fin s.order) : Coeff := (s.coords i).2.2

/-- Al imponer la igualdad de la faceta i, se eliminan los términos en t.
El factor positivo tᵢ² conserva el sentido de las demás desigualdades. -/
def eliminate (s : Solid) (i j : Fin s.order) (v : Fin s.order → Coeff) : Coeff :=
  times (t s i) (times (t s i) (v j) - times (t s j) (v i))

def height (s : Solid) (i j : Fin s.order) : Coeff := times (t s i) (t s i - t s j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directions (s : Solid) :
    (∀ i, t s i ≠ 0) ∧ (∃ i, ConvexCertificate.Positive (t s i)) ∧
    (∃ i, ConvexCertificate.Positive (-t s i)) ∧ ∀ i,
    (∃ j, ConvexCertificate.Positive (eliminate s i j (r s))) ∧
    (∃ j, ConvexCertificate.Positive (-eliminate s i j (r s))) ∧
    ∀ j, j ≠ i → eliminate s i j (r s) = 0 →
      eliminate s i j (z s) = 0 ∧ ConvexCertificate.Positive (height s i j) := by
  cases s <;> refine ⟨by decide,by decide,by decide,?_⟩ <;> decide

end Exact

noncomputable abbrev T (s : Solid) (i : Fin s.order) := eval (Exact.t s i)
noncomputable abbrev R (s : Solid) (i : Fin s.order) := eval (Exact.r s i)
noncomputable abbrev Z (s : Solid) (i : Fin s.order) := eval (Exact.z s i)

noncomputable def D (s : Solid) (i j : Fin s.order) (v : Fin s.order → ℝ) := T s i * (T s i * v j - T s j * v i)

noncomputable def S (s : Solid) (i j : Fin s.order) (h : Fin s.order → ℝ) := D s i j h

private theorem ev0 : eval 0 = 0 := by norm_num [eval]
private theorem evneg (c : Coeff) : eval (-c) = -eval c := by simp [eval]; ring

theorem t_ne (s : Solid) (i : Fin s.order) : T s i ≠ 0 :=
  fun eq => (Exact.directions s).1 i (eval_injective (eq.trans ev0.symm))

theorem t_signs (s : Solid) : (∃ i, 0 < T s i) ∧ (∃ i, T s i < 0) := by
  obtain ⟨p,hp⟩ := (Exact.directions s).2.1
  obtain ⟨n,hn⟩ := (Exact.directions s).2.2.1
  exact ⟨⟨p,positive_real hp⟩,⟨n,by simpa [evneg] using positive_real hn⟩⟩

private theorem evD (s : Solid) (i j : Fin s.order) (v : Fin s.order → Coeff) :
    eval (Exact.eliminate s i j v) = D s i j (fun k => eval (v k)) := by
  simp only [Exact.eliminate,D,T,eval_times,eval_sub]

private theorem evS (s : Solid) (i j : Fin s.order) :
    eval (Exact.height s i j) = S s i j 1 := by
  simp [Exact.height,S,D,T,eval_times,eval_sub]

theorem d_signs (s : Solid) (i : Fin s.order) :
    (∃ j, 0 < D s i j (R s)) ∧ (∃ j, D s i j (R s) < 0) := by
  obtain ⟨p,hp⟩ := ((Exact.directions s).2.2.2 i).1
  obtain ⟨n,hn⟩ := ((Exact.directions s).2.2.2 i).2.1
  exact ⟨⟨p,by simpa only [evD] using positive_real hp⟩,⟨n,by simpa only [evneg,evD,neg_pos] using positive_real hn⟩⟩

theorem inactive (s : Solid) {i j : Fin s.order} (ne : j ≠ i) (h : D s i j (R s) = 0) :
    D s i j (Z s) = 0 ∧ 0 < S s i j 1 := by
  have hz := eval_injective (((evD s i j (Exact.r s)).trans h).trans ev0.symm)
  obtain ⟨e,p⟩ := ((Exact.directions s).2.2.2 i).2.2 j ne hz
  exact ⟨(evD s i j (Exact.z s)).symm.trans ((congrArg eval e).trans ev0),
    evS s i j ▸ positive_real p⟩

def physical (t r z : ℝ) : Fin 3 → ℝ := ![t,7*t+r,49*t+11*r+z]

theorem score (s : Solid) (i : Fin s.order) (t r z : ℝ) :
    (s.vertexMatrix *ᵥ physical t r z) i = T s i*t + R s i*r + Z s i*z := by
  simp [T,R,Z,Exact.t,Exact.r,Exact.z,physical,eval_exactDot,dot3,point,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three,Solid.vertexMatrix,coordinateMatrix,eval,exactDot,plus,times]
  ring

theorem physical_onto (v : Fin 3 → ℝ) : physical (v 0) (v 1-7*v 0) (v 2-49*v 0-11*(v 1-7*v 0)) = v := by
  funext k; fin_cases k <;> simp [physical]

/-- Tres vértices expuestos distintos no son colineales. Esto descarta dos
rectas de cota idénticas en una misma sección facial. -/
theorem distinct_lines (s : Solid) {i j k : Fin s.order} (ne : j ≠ k)
    (dj : D s i j (R s) ≠ 0) (dk : D s i k (R s) ≠ 0) :
    D s i j (Z s) * D s i k (R s) ≠ D s i k (Z s) * D s i j (R s) ∨
    S s i j 1 * D s i k (R s) ≠ S s i k 1 * D s i j (R s) := by
  classical
  by_contra! same
  let q := D s i k (R s) / D s i j (R s)
  have prop (a b : ℝ) (eq : a * D s i k (R s) = b * D s i j (R s)) : b = q*a := by
    dsimp [q]
    field_simp [dj]
    linarith
  have eqT := prop _ _ same.2
  have eqZ := prop _ _ same.1
  have eqR : D s i k (R s) = q * D s i j (R s) := by simp [q,dj]
  have nz := t_ne s i
  have t : T s k - T s i = q*(T s j-T s i) := by
    simp only [S,D,Pi.one_apply,mul_one] at eqT
    apply mul_left_cancel₀ nz
    linarith only [eqT]
  have axis (v : Fin s.order → ℝ) (eq : D s i k v = q * D s i j v) :
      v k - v i = q*(v j-v i) := by
    have a := congrArg (· * v i) t
    dsimp only [D] at eq
    apply mul_left_cancel₀ nz
    have e : T s i * v k - T s k*v i = q*(T s i*v j-T s j*v i) := by
      apply mul_left_cancel₀ nz
      linear_combination eq
    linear_combination e + a
  have r := axis _ eqR
  have z := axis _ eqZ
  have vals (v : Fin 3 → ℝ) :
      (s.vertexMatrix *ᵥ v) k - (s.vertexMatrix *ᵥ v) i =
        q*((s.vertexMatrix *ᵥ v) j - (s.vertexMatrix *ᵥ v) i) := by
    obtain ⟨a,b,c,e⟩ : ∃ a b c, physical a b c = v := ⟨_,_,_,physical_onto v⟩
    rw [← e,score,score,score]
    linear_combination a*t + b*r + c*z
  have ji : j ≠ i := fun e => dj (by simp [e,D])
  have ki : k ≠ i := fun e => dk (by simp [e,D])
  rcases lt_or_ge q 0 with neg | pos
  · obtain ⟨v,high⟩ := s.polytopeModel.vertices i
    have h := mul_nonneg_of_nonpos_of_nonpos neg.le (sub_nonpos.mpr (high j ji).le)
    nlinarith only [vals v,high k ki,h]
  rcases le_or_gt q 1 with small | large
  · obtain ⟨v,high⟩ := s.polytopeModel.vertices k
    have a := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr (high i ki.symm).le)
    rcases pos.eq_or_lt with zero | hp
    · have same := vals v
      rw [← zero,zero_mul] at same
      linarith [high i ki.symm]
    · nlinarith only [vals v,a,mul_pos hp (sub_pos.mpr (high j ne))]
  · obtain ⟨v,high⟩ := s.polytopeModel.vertices j
    nlinarith only [vals v,high k ne.symm,mul_pos (sub_pos.mpr large) (sub_pos.mpr (high i ji.symm))]

end PlanarWL.Core.PolarSections
