import PlanarWL.AdjacencyPerron
import PlanarWL.PairDeletedWalks

/-! Los conteos de paseos cerrados en cada vértice determinan la
preconexión. En el grafo conexo, el proyector del autovalor máximo
tiene rango uno y diagonal positiva. Los momentos transportan la
multiplicidad y la diagonal del mismo proyector al otro grafo. -/

namespace PlanarWL.AdjacencySpectrum
open Matrix Polynomial
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem eval_entry {A : Matrix I I ℝ} {B : Matrix J J ℝ} {x y : I} {u v : J}
    (h : ∀ n : ℕ, (A^n) x y = (B^n) u v) (p : ℝ[X]) : aeval A p x y = aeval B p u v := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, Matrix.add_apply, hp, hq]
  | monomial n c => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_apply, h n]

private theorem eval_disconnected (K : SimpleGraph I) {x y : I} (disjoint : ¬ K.Reachable x y)
    (p : ℝ[X]) : aeval (K.adjMatrix ℝ) p x y = 0 := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp,hq]
  | monomial n c =>
    have empty : Fintype.card {w : K.Walk x y // w.length = n} = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w => disjoint ⟨w.val⟩⟩
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      SimpleGraph.adjMatrix_pow_apply_eq_card_walk, empty]

private theorem projector_entry {A : Matrix I I ℝ} (s : A.IsHermitian) (r : ℝ) (i : I)
    (hi : s.eigenvalues i = r) (unique : ∀ j, s.eigenvalues j = r → j = i) (x y : I) :
    cfc (fun t : ℝ => indicator (t = r)) A x y = s.eigenvectorBasis i x * s.eigenvectorBasis i y := by
  rw [s.cfc_eq, Matrix.IsHermitian.cfc, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.mul_diagonal, Function.comp_apply, hi, indicator, Matrix.star_apply]
  · intro j _ ne
    have diff : s.eigenvalues j ≠ r := fun h => ne (unique j h)
    simp [Matrix.mul_diagonal, Function.comp_apply, diff, indicator]
  · simp

theorem preconnected_of_closed_walks (K : SimpleGraph I) (L : SimpleGraph J) (e : I ≃ J)
    (counts : ∀ n x, walks (uncolored K) n x x = walks (uncolored L) n (e x) (e x))
    (pre : L.Preconnected) : K.Preconnected := by
  intro x y
  letI : Nonempty J := ⟨e x⟩
  let A := K.adjMatrix ℝ
  let B := L.adjMatrix ℝ
  let s := hermitian K
  let t := hermitian L
  have moments (n : ℕ) (z : I) : (A^n) z z = (B^n) (e z) (e z) := by
    exact (PairDetection.adj_power_walks (uncolored K) n z z).trans ((congrArg (Nat.cast : ℕ → ℝ) (counts n z)).trans
      (PairDetection.adj_power_walks (uncolored L) n (e z) (e z)).symm)
  obtain ⟨f,hf⟩ := eigenvalues_of_power_traces s t (fun n => Fintype.sum_equiv e _ _ (moments n))
  obtain ⟨j,hj,vj⟩ := top_simple L pre
  let i := f.symm j
  let r := t.eigenvalues j
  have hi : s.eigenvalues i = r := (hf i).trans (congrArg t.eigenvalues (f.apply_symm_apply j))
  have only_i (k) (hk : s.eigenvalues k = r) : k = i :=
    f.injective ((hj _ ((hf k).symm.trans hk)).trans (f.apply_symm_apply j).symm)
  let nodes := Finset.univ.image s.eigenvalues ∪ Finset.univ.image t.eigenvalues
  let p := Lagrange.interpolate nodes id (fun q : ℝ => indicator (q = r))
  have a_entry (v w : I) : aeval A p v w = s.eigenvectorBasis i v * s.eigenvectorBasis i w := by
    exact (congrArg (fun M : Matrix I I ℝ => M v w) (cfc_from_nodes s nodes
      (fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) _)).symm.trans
      (projector_entry s r i hi only_i v w)
  have b_entry (v : J) : aeval B p v v = t.eigenvectorBasis j v * t.eigenvectorBasis j v := by
    exact (congrArg (fun M : Matrix J J ℝ => M v v) (cfc_from_nodes t nodes
      (fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) _)).symm.trans
      (projector_entry t r j rfl hj v v)
  have nz (z : I) : s.eigenvectorBasis i z ≠ 0 := by
    have same := (a_entry z z).symm.trans ((eval_entry (fun n => moments n z) p).trans (b_entry (e z)))
    intro h
    exact (mul_ne_zero (vj _) (vj _)) (by rw [← same,h,zero_mul])
  exact Classical.byContradiction fun disc : ¬ K.Reachable x y =>
    (mul_ne_zero (nz x) (nz y)) ((a_entry x y).symm.trans (eval_disconnected K disc p))

end PlanarWL.AdjacencySpectrum
