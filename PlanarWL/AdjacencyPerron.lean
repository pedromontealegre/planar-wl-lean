import PlanarWL.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! En un grafo finito conexo, el mayor autovalor de la matriz de
adyacencia es simple y sus autovectores no nulos tienen soporte total. -/

namespace PlanarWL
namespace AdjacencySpectrum
open Matrix
open scoped Classical

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem hermitian (K : SimpleGraph I) : (K.adjMatrix ℝ).IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).trans (K.transpose_adjMatrix)

private theorem gap_positive {A : Matrix I I ℝ} (s : A.IsHermitian) (r : ℝ)
    (upper : ∀ i, s.eigenvalues i ≤ r) : (r • (1 : Matrix I I ℝ) - A).PosSemidef := by
  let U : Matrix I I ℝ := s.eigenvectorUnitary
  have diag : Matrix.diagonal (fun i : I => r - s.eigenvalues i) =
      r • (1 : Matrix I I ℝ) - Matrix.diagonal s.eigenvalues := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  have pos := (Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (upper i))).mul_mul_conjTranspose_same U
  rw [diag, mul_sub, sub_mul, Matrix.mul_smul, mul_one, smul_mul_assoc] at pos
  have un : U * Uᴴ = 1 := unitary.mul_star_self_of_mem s.eigenvectorUnitary.2
  rw [un] at pos
  have decomp : A = U * Matrix.diagonal s.eigenvalues * Uᴴ := s.spectral_theorem
  rwa [← decomp] at pos

private theorem quadratic_abs (K : SimpleGraph I) (v : I → ℝ) :
    v ⬝ᵥ (K.adjMatrix ℝ *ᵥ v) ≤ (fun i => |v i|) ⬝ᵥ (K.adjMatrix ℝ *ᵥ (fun i => |v i|)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : K.Adj i j
  · simpa [SimpleGraph.adjMatrix_apply,h,← abs_mul] using le_abs_self (v i * v j)
  · simp [SimpleGraph.adjMatrix_apply,h]

private theorem zero_propagates (K : SimpleGraph I) (pre : K.Preconnected) (r : ℝ)
    (pos : (r • (1 : Matrix I I ℝ) - K.adjMatrix ℝ).PosSemidef) {v : I → ℝ}
    (eig : K.adjMatrix ℝ *ᵥ v = r • v) (i : I) (zero : v i = 0) : v = 0 := by
  let u := fun j => |v j|
  have equal_norm : u ⬝ᵥ u = v ⬝ᵥ v := Finset.sum_congr rfl fun j _ => abs_mul_abs_self _
  have quad : u ⬝ᵥ (K.adjMatrix ℝ *ᵥ u) = r * (u ⬝ᵥ u) := by
    have lower := quadratic_abs K v
    rw [eig, dotProduct_smul, smul_eq_mul, ← equal_norm] at lower
    have upper := pos.2 u
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at upper
    exact le_antisymm (sub_nonneg.mp upper) lower
  have killed : (r • (1 : Matrix I I ℝ) - K.adjMatrix ℝ) *ᵥ u = 0 :=
    (pos.dotProduct_mulVec_zero_iff u).mp (by
      simp [star_trivial,Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub, dotProduct_smul, quad])
  have eig_u : K.adjMatrix ℝ *ᵥ u = r • u := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, sub_eq_zero, eq_comm] using killed
  have next {x y} (hx : u x = 0) (edge : K.Adj x y) : u y = 0 := by
    have h := congrFun eig_u x
    change (∑ j, K.adjMatrix ℝ x j * u j) = r * u x at h
    rw [hx, mul_zero] at h
    have term (j : I) : 0 ≤ K.adjMatrix ℝ x j * u j := by
      by_cases e : K.Adj x j <;> simp [SimpleGraph.adjMatrix_apply, e,u]
    have le := Finset.single_le_sum (f := fun j => K.adjMatrix ℝ x j * u j)
      (fun j _ => term j) (Finset.mem_univ y)
    rw [h] at le
    exact le_antisymm (by simpa [SimpleGraph.adjMatrix_apply, edge] using le) (abs_nonneg _)
  funext j
  have reach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (pre i j)
  have at_j : u j = 0 := by
    induction reach with
    | refl => simp [u,zero]
    | tail _ e ih => exact next ih e
  exact abs_eq_zero.mp at_j

/-- Un índice del mayor autovalor, único en la base espectral ortonormal. -/
theorem top_simple [Nonempty I] (K : SimpleGraph I) (pre : K.Preconnected) :
    ∃ i : I, (∀ j, (hermitian K).eigenvalues j = (hermitian K).eigenvalues i → j = i) ∧
      ∀ x, (hermitian K).eigenvectorBasis i x ≠ 0 := by
  let s := hermitian K
  obtain ⟨i,_,maximal⟩ := Finset.exists_max_image Finset.univ s.eigenvalues Finset.univ_nonempty
  let r := s.eigenvalues i
  have pos := gap_positive s r (fun j => maximal j (Finset.mem_univ j))
  let v : I → I → ℝ := fun j => ⇑(s.eigenvectorBasis j)
  have nonzero (j : I) : v j ≠ 0 := fun eq => s.eigenvectorBasis.orthonormal.ne_zero j
    (show s.eigenvectorBasis j = 0 from by ext x; exact congrFun eq x)
  have all_entries (x : I) : v i x ≠ 0 := fun h =>
    nonzero i (zero_propagates K pre r pos (s.mulVec_eigenvectorBasis i) x h)
  refine ⟨i, ?_, all_entries⟩
  intro j hj
  by_contra ne
  let w := v j i • v i - v i i • v j
  have ej : K.adjMatrix ℝ *ᵥ v j = r • v j := (s.mulVec_eigenvectorBasis j).trans (congrArg (· • v j) hj)
  have ei : K.adjMatrix ℝ *ᵥ v i = r • v i := s.mulVec_eigenvectorBasis i
  have ew : K.adjMatrix ℝ *ᵥ w = r • w := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, ej, ei, smul_sub]
    congr 1 <;> apply smul_comm
  have wi : w i = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have zw := zero_propagates K pre r pos ew i wi
  have h := congrArg (fun a : I → ℝ => star (s.eigenvectorUnitary : Matrix I I ℝ) *ᵥ a) zw
  simp only [w,v,Matrix.mulVec_sub,Matrix.mulVec_smul,s.star_eigenvectorUnitary_mulVec,Matrix.mulVec_zero] at h
  have hj' := congrFun h j
  exact all_entries i (by simpa [Pi.single_apply, ne, Ne.symm ne, v] using hj')

end AdjacencySpectrum
end PlanarWL
