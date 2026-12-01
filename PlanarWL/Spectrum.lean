import PlanarWL.Harmonic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Real.StarOrdered

/-! El Gram transportado conserva la positividad, el rango y las distancias
no nulas. La interpolación en los dos espectros finitos recupera todas las
multiplicidades a partir de las trazas de las potencias. -/

namespace PlanarWL

open Matrix Polynomial

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

theorem Agrees.isHermitian {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (h : Agrees G H A B) (eqv : TwoEquivalent G H) (sym : A.IsHermitian) : B.IsHermitian := by
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  apply Matrix.IsHermitian.ext
  intro u v
  obtain ⟨⟨x,y⟩,hp⟩ := e.surjective (u,v)
  have pair : profile G x y = profile H u v := by simpa only [hp] using he (x,y)
  rw [← h pair, ← h (profile_reverse pair)]
  exact sym.apply x y

private theorem trace_power {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (sym : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, (sym.eigenvalues i)^k := by
  let U := sym.eigenvectorUnitary
  let D := Matrix.diagonal sym.eigenvalues
  have decomp : A = (U : Matrix I I ℝ) * D * star (U : Matrix I I ℝ) := sym.spectral_theorem
  have similar : SemiconjBy (U : Matrix I I ℝ) D A := by
    change (U : Matrix I I ℝ) * D = A * U
    conv_rhs => rw [decomp]
    simp [Matrix.mul_assoc]
  have power : A^k = (U : Matrix I I ℝ) * D^k * star (U : Matrix I I ℝ) := by
    calc
      _ = (A^k * U) * star (U : Matrix I I ℝ) := by simp [Matrix.mul_assoc]
      _ = _ := congrArg (fun X => X * star (U : Matrix I I ℝ)) (similar.pow_right k).symm
  rw [power, Matrix.trace_mul_cycle, unitary.star_mul_self_of_mem U.2, one_mul]
  rw [show D^k = Matrix.diagonal (sym.eigenvalues ^ k) from Matrix.diagonal_pow _ _, Matrix.trace_diagonal]
  rfl

theorem eigenvalues_of_power_traces {A : Matrix V V ℝ} {B : Matrix W W ℝ} [DecidableEq V] [DecidableEq W]
    (sa : A.IsHermitian) (sb : B.IsHermitian) (traces : ∀ k : ℕ, (A^k).trace = (B^k).trace) :
    ∃ e : V ≃ W, ∀ i, sa.eigenvalues i = sb.eigenvalues (e i) := by
  classical
  let a := sa.eigenvalues
  let b := sb.eigenvalues
  have moments (k : ℕ) : ∑ i, (a i)^k = ∑ j, (b j)^k :=
    (trace_power sa k).symm.trans ((traces k).trans (trace_power sb k))
  have polynomials (p : ℝ[X]) : (∑ i, p.eval (a i)) = ∑ j, p.eval (b j) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, Finset.sum_add_distrib, hp, hq]
    | monomial n c => simp only [eval_monomial, ← Finset.mul_sum, moments n]
  let nodes := Finset.univ.image a ∪ Finset.univ.image b
  have test (f : ℝ → ℝ) : ∑ i, f (a i) = ∑ j, f (b j) := by
    let p := Lagrange.interpolate nodes id f
    have evalAt {x : ℝ} (hx : x ∈ nodes) : p.eval x = f x :=
      Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx
    have ha (i) : p.eval (a i) = f (a i) :=
      evalAt (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hb (j) : p.eval (b j) = f (b j) :=
      evalAt (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    simpa only [ha,hb] using polynomials p
  have cards (c : ℝ) : Fintype.card {i // a i = c} = Fintype.card {j // b j = c} := by
    have count := test (fun t => if t = c then 1 else 0)
    simp only [Finset.sum_boole] at count
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast count
  let fiber := fun c => Fintype.equivOfCardEq (cards c)
  exact ⟨Equiv.ofFiberEquiv fiber, fun i => (Equiv.ofFiberEquiv_map fiber i).symm⟩

theorem Agrees.eigenvalues {A : Matrix V V ℝ} {B : Matrix W W ℝ} [DecidableEq V] [DecidableEq W]
    (h : Agrees G H A B) (eqv : TwoEquivalent G H) (sa : A.IsHermitian) (sb : B.IsHermitian) :
    ∃ e : V ≃ W, ∀ i, sa.eigenvalues i = sb.eigenvalues (e i) :=
  eigenvalues_of_power_traces sa sb (fun k => (h.pow k).trace eqv)

theorem transport_gram {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (h : Agrees G H A B) (eqv : TwoEquivalent G H) (pos : A.PosSemidef) :
    B.PosSemidef ∧ A.rank = B.rank := by
  classical
  have sym := h.isHermitian eqv pos.1
  obtain ⟨e,he⟩ := h.eigenvalues eqv pos.1 sym
  constructor
  · apply sym.posSemidef_of_eigenvalues_nonneg
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← he]
    exact pos.eigenvalues_nonneg i
  · rw [pos.1.rank_eq_card_non_zero_eigs, sym.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [he i])

theorem transport_separates {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (h : Agrees G H A B) (eqv : TwoEquivalent G H)
    (sep : ∀ x y, A x x + A y y - 2 * A x y = 0 → x = y) :
    ∀ u v, B u u + B v v - 2 * B u v = 0 → u = v := by
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  intro u v dist
  obtain ⟨⟨x,y⟩,hp⟩ := e.surjective (u,v)
  have pair : profile G x y = profile H u v := by simpa only [hp] using he (x,y)
  rw [← h (profile_right_endpoint (profile_reverse pair)), ← h (profile_right_endpoint pair),
    ← h pair] at dist
  exact (profile_diagonal pair).mp (sep x y dist)

/-- Factorización en exactamente `d` coordenadas, completando con ceros si
el rango es menor. Solo los autovalores no nulos necesitan una coordenada. -/
theorem factor_gram {I : Type*} [Fintype I] {A : Matrix I I ℝ} {d : ℕ}
    (pos : A.PosSemidef) (bound : A.rank ≤ d) :
    ∃ p : I → Fin d → ℝ, ∀ i j, A i j = ∑ k, p i k * p j k := by
  classical
  let val := pos.1.eigenvalues
  let U : Matrix I I ℝ := pos.1.eigenvectorUnitary
  let J := {k // val k ≠ 0}
  have card : Fintype.card J ≤ d := pos.1.rank_eq_card_non_zero_eigs ▸ bound
  let Pad := Fin (d - Fintype.card J)
  let e : J ⊕ Pad ≃ Fin d := Fintype.equivFinOfCardEq (by simp [Pad, Nat.add_sub_of_le card])
  let coord (i : I) : J ⊕ Pad → ℝ := Sum.elim (fun k => U i k * √(val k)) (fun _ => 0)
  refine ⟨fun i k => coord i (e.symm k), fun i j => ?_⟩
  have decomp : A = U * Matrix.diagonal val * star U := pos.1.spectral_theorem
  have entry : A i j = ∑ k, U i k * val k * U j k := by
    calc
      A i j = (U * Matrix.diagonal val * star U) i j := congrArg (fun M : Matrix I I ℝ => M i j) decomp
      _ = _ := by rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  have onZero (k : {k // ¬val k ≠ 0}) : U i k * val k * U j k = 0 := by simp [not_ne_iff.mp k.property]
  have compressed : A i j = ∑ k : J, U i k * val k * U j k := by
    rw [entry, ← Fintype.sum_subtype_add_sum_subtype (fun k => val k ≠ 0)]
    simp only [onZero, Finset.sum_const_zero, add_zero]
    exact Fintype.sum_equiv (Equiv.refl J) _ _ fun _ => rfl
  calc
    A i j = ∑ k : J, U i k * val k * U j k := compressed
    _ = ∑ k, coord i k * coord j k := by
      rw [Fintype.sum_sum_type]
      simp only [coord, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      have hs : √(val k) * √(val k) = val k := Real.mul_self_sqrt (pos.eigenvalues_nonneg k)
      calc
        _ = U i k * (√(val k) * √(val k)) * U j k := by rw [hs]
        _ = _ := by ring
    _ = _ := (e.symm.sum_comp (fun k => coord i k * coord j k)).symm

def gram {I : Type*} {d : ℕ} (p : I → Fin d → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ k, p i k * p j k

private theorem gram_separates {I : Type*} {d : ℕ} {p : I → Fin d → ℝ} (inj : Function.Injective p)
    (x y : I) (zero : gram p x x + gram p y y - 2 * gram p x y = 0) : x = y := by
  have squares : ∑ k, (p x k - p y k)^2 = 0 := by
    calc
      _ = ∑ k, (p x k * p x k + p y k * p y k - 2 * (p x k * p y k)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using zero
  apply inj
  funext k
  have bound := Finset.single_le_sum (f := fun j => (p x j - p y j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  rw [squares] at bound
  exact sub_eq_zero.mp ((sq_nonpos_iff _).mp bound)

/-- Toda nube inyectiva con Gram constante en los colores estables se
transporta a una nube inyectiva en la misma dimensión ambiente. -/
theorem transport_cloud {d : ℕ} (p : V → Fin d → ℝ) (inj : Function.Injective p)
    (coherent : Agrees G G (gram p) (gram p)) (eqv : TwoEquivalent G H) :
    ∃ q : W → Fin d → ℝ, Function.Injective q ∧ Agrees G H (gram p) (gram q) := by
  classical
  obtain ⟨B,matchB,_⟩ := existsUnique_transport eqv coherent
  let X : Matrix V (Fin d) ℝ := p
  have formula : gram p = X * X.conjTranspose := by
    ext i j
    simp [gram, X, Matrix.mul_apply]
  have pos : (gram p).PosSemidef := formula ▸ Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨bp,rank⟩ := transport_gram matchB eqv pos
  have small : B.rank ≤ d := by
    rw [← rank, formula]
    simpa using (Matrix.rank_mul_le_left X X.conjTranspose).trans (Matrix.rank_le_card_width X)
  obtain ⟨q,hq⟩ := factor_gram bp small
  have mb : B = gram q := Matrix.ext hq
  refine ⟨q, ?_, mb ▸ matchB⟩
  intro u v same
  apply transport_separates matchB eqv (gram_separates inj) u v
  rw [mb]
  simp [gram, same]
  ring

theorem Agrees.aeval {A : Matrix V V ℝ} {B : Matrix W W ℝ} [DecidableEq V] [DecidableEq W]
    (h : Agrees G H A B) (p : ℝ[X]) : Agrees G H (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y u v he
    simp only [map_add, Matrix.add_apply, hp he, hq he]
  | monomial n c =>
    intro x y u v he
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, (h.pow n) he]

theorem cfc_from_nodes {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (sym : A.IsHermitian) (nodes : Finset ℝ) (inside : ∀ i, sym.eigenvalues i ∈ nodes)
    (f : ℝ → ℝ) : cfc f A = aeval A (Lagrange.interpolate nodes id f) := by
  apply Eq.trans _ (cfc_polynomial _ _ (show IsSelfAdjoint A from sym))
  apply cfc_congr
  intro t ht
  obtain ⟨i,rfl⟩ := sym.eigenvalues_eq_spectrum_real ▸ ht
  exact (Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (inside i)).symm

/-- El mismo polinomio interpolador sobre la unión de los dos espectros
calcula la función espectral en ambas matrices. -/
theorem Agrees.spectralFunction {A : Matrix V V ℝ} {B : Matrix W W ℝ} [DecidableEq V] [DecidableEq W]
    (h : Agrees G H A B) (sa : A.IsHermitian) (sb : B.IsHermitian) (f : ℝ → ℝ) :
    Agrees G H (cfc f A) (cfc f B) := by
  classical
  let nodes := Finset.univ.image sa.eigenvalues ∪ Finset.univ.image sb.eigenvalues
  rw [cfc_from_nodes sa nodes (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    cfc_from_nodes sb nodes (fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
  exact h.aeval _

noncomputable def kernelProjector {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    Matrix I I ℝ := cfc (fun t : ℝ => indicator (t = 0)) A

theorem kernelProjector_agrees {A : Matrix V V ℝ} {B : Matrix W W ℝ} [DecidableEq V] [DecidableEq W]
    (h : Agrees G H A B) (sa : A.IsHermitian) (sb : B.IsHermitian) :
    Agrees G H (kernelProjector A) (kernelProjector B) := h.spectralFunction sa sb _

/-- El indicador espectral de cero es la proyección ortogonal sobre el
núcleo: es simétrico, su imagen está en el núcleo y fija ese subespacio. -/
theorem kernelProjector_spec {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (sym : A.IsHermitian) :
    (kernelProjector A).IsHermitian ∧ A * kernelProjector A = 0 ∧
      ∀ v, A *ᵥ v = 0 → kernelProjector A *ᵥ v = v := by
  classical
  let k := fun t : ℝ => indicator (t = 0)
  have ha : IsSelfAdjoint A := sym
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
    (Matrix.finite_real_spectrum (A := A)).continuousOn f
  have zero : A * cfc k A = 0 := by
    calc
      _ = cfc (fun t : ℝ => t * k t) A := by
        simpa only [id_eq, cfc_id ℝ A ha] using (cfc_mul id k A (cont _) (cont _)).symm
      _ = cfc (fun _ : ℝ => 0) A := cfc_congr fun t _ => by by_cases ht : t = 0 <;> simp [k, indicator, ht]
      _ = _ := cfc_const_zero ℝ A
  have split : cfc k A + cfc (fun t : ℝ => t⁻¹) A * A = 1 := by
    calc
      _ = cfc k A + cfc (fun t : ℝ => t⁻¹ * t) A := by
        apply congrArg (cfc k A + ·)
        simpa only [id_eq, cfc_id ℝ A ha] using
          (cfc_mul (fun t : ℝ => t⁻¹) id A (cont _) (cont _)).symm
      _ = cfc (fun t : ℝ => k t + t⁻¹ * t) A := (cfc_add A k _ (cont _) (cont _)).symm
      _ = cfc (fun _ : ℝ => 1) A := cfc_congr fun t _ => by by_cases ht : t = 0 <;> simp [k, indicator, ht]
      _ = _ := cfc_const_one ℝ A ha
  refine ⟨(IsSelfAdjoint.cfc : IsSelfAdjoint (cfc k A)), zero, fun v hv => ?_⟩
  have act := congrArg (fun M : Matrix I I ℝ => M *ᵥ v) split
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] using act

/-- Paso algebraico de la sección 6.1. Si las columnas de coordenadas
generan el núcleo y su Gram de columnas es escalar, el Gram de filas es
ese mismo escalar por el proyector ortogonal. -/
theorem coordinateGram_eq_projector {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} (sym : A.IsHermitian) (X : Matrix I J ℝ) (α : ℝ)
    (span : ∀ v, A *ᵥ v = 0 ↔ ∃ w, X *ᵥ w = v) (tight : Xᵀ * X = α • 1) :
    X * Xᵀ = α • kernelProjector A := by
  let P := kernelProjector A
  obtain ⟨self,kill,fixed⟩ := kernelProjector_spec sym
  have px : P * X = X := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    exact fixed _ ((span _).mpr ⟨_,rfl⟩)
  have pt : Pᵀ = P := (Matrix.conjTranspose_eq_transpose_of_trivial P).symm.trans self.eq
  have xtp : Xᵀ * P = Xᵀ := by simpa only [Matrix.transpose_mul, pt] using congrArg Matrix.transpose px
  have action (v : I → ℝ) (hv : A *ᵥ v = 0) : (X * Xᵀ) *ᵥ v = α • v := by
    obtain ⟨w,rfl⟩ := (span v).mp hv
    calc
      _ = X *ᵥ ((Xᵀ * X) *ᵥ w) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = α • (X *ᵥ w) := by rw [tight, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Matrix.mulVec_smul]
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : I → ℝ := Pi.single i 1
  have inKer : A *ᵥ (P *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, show A * P = 0 from kill, Matrix.zero_mulVec]
  calc
    (X * Xᵀ) *ᵥ v = (X * Xᵀ) *ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, xtp]
    _ = α • (P *ᵥ v) := action _ inKer
    _ = _ := (Matrix.smul_mulVec_assoc ..).symm

theorem coherent_coordinateGram {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq V]
    {A : Matrix V V ℝ} (sym : A.IsHermitian) (coherent : Agrees G G A A) (X : Matrix V J ℝ) (α : ℝ)
    (span : ∀ v, A *ᵥ v = 0 ↔ ∃ w, X *ᵥ w = v) (tight : Xᵀ * X = α • 1) :
    Agrees G G (X * Xᵀ) (X * Xᵀ) := by
  rw [coordinateGram_eq_projector sym X α span tight]
  intro x y u v h
  exact congrArg (α * ·) (kernelProjector_agrees coherent sym sym h)

end PlanarWL
