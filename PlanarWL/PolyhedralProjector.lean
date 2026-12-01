import PlanarWL.Polyhedra
import PlanarWL.CoherentAlgebra

/-! El proyector de Izmestiev de la sección 6.1. Las dos rotaciones de
orden tres se comprueban sobre las coordenadas exactas de los nueve núcleos. -/

namespace PlanarWL.Core

open Matrix Polynomial

private def negCoeff (a : Coeff) : Coeff := (-a.1,-a.2)
private def rot (v : ExactPoint) : ExactPoint := (v.2.1,v.2.2,v.1)
private def rot' (v : ExactPoint) : ExactPoint := (v.2.1,negCoeff v.2.2,negCoeff v.1)

private theorem rot_cube (v : ExactPoint) : rot (rot (rot v)) = v := rfl
private theorem rot'_cube (v : ExactPoint) : rot' (rot' (rot' v)) = v := by simp [rot',negCoeff]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem Solid.rotations (s : Solid) : (∀ i j, s.coords i = s.coords j → i = j) ∧
    (∀ i, ∃ j, s.coords j = rot (s.coords i)) ∧ (∀ i, ∃ j, s.coords j = rot' (s.coords i)) := by
  cases s <;> decide

private theorem rotationPerm {I : Type*} [Fintype I] (p : I → ExactPoint) (inj : Function.Injective p)
    (r : ExactPoint → ExactPoint) (cube : ∀ v, r (r (r v)) = v) (closed : ∀ i, ∃ j, p j = r (p i)) :
    ∃ e : Equiv.Perm I, ∀ i, p (e i) = r (p i) := by
  choose f hf using closed
  have inject : Function.Injective f := by
    intro i j eq
    have h : r (p i) = r (p j) := (hf i).symm.trans ((congrArg p eq).trans (hf j))
    exact inj ((cube _).symm.trans ((congrArg (r ∘ r) h).trans (cube _)))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inject),hf⟩

noncomputable def coordinateMatrix {I : Type*} (p : I → Point3) : Matrix I (Fin 3) ℝ :=
  fun i => ![(p i).1,(p i).2.1,(p i).2.2]

private theorem rotation_tight {I : Type*} [Fintype I] (p : I → Point3) (e f : Equiv.Perm I)
    (re : ∀ i, p (e i) = ((p i).2.1,(p i).2.2,(p i).1))
    (rf : ∀ i, p (f i) = ((p i).2.1,-(p i).2.2,-(p i).1)) :
    (coordinateMatrix p)ᵀ * coordinateMatrix p = (∑ i, (p i).1 * (p i).1) • 1 := by
  have sumPerm (σ : Equiv.Perm I) (g : Point3 → ℝ) :
      (∑ i, g (p i)) = ∑ i, g (p (σ i)) := (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
  have first (g : Point3 → ℝ) := sumPerm e g
  have second (g : Point3 → ℝ) := sumPerm f g
  simp_rw [re] at first
  simp_rw [rf] at second
  have xx := first (fun z => z.1*z.1)
  have yy := first (fun z => z.2.1*z.2.1)
  have xy := first (fun z => z.1*z.2.1)
  have yz := first (fun z => z.2.1*z.2.2)
  have neg := second (fun z => z.1*z.2.1)
  dsimp only at xx yy xy yz neg
  simp only [mul_neg,Finset.sum_neg_distrib] at neg
  have flip (a b : I → ℝ) : (∑ i, a i * b i) = ∑ i, b i * a i :=
    Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i)
  have yx := flip (fun i => (p i).2.1) (fun i => (p i).1)
  have xz := flip (fun i => (p i).1) (fun i => (p i).2.2)
  have zy := flip (fun i => (p i).2.2) (fun i => (p i).2.1)
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [Matrix.mul_apply,Matrix.transpose_apply,coordinateMatrix,Matrix.one_apply] <;> linarith

/-- Identidad VᵀV = αI para los nueve núcleos, incluidos ambos duales rómbicos. -/
theorem Solid.coordinate_tight (s : Solid) :
    let p := point ∘ s.coords
    (coordinateMatrix p)ᵀ * coordinateMatrix p = (∑ i, (p i).1 * (p i).1) • 1 := by
  obtain ⟨inject,h,h'⟩ := s.rotations
  obtain ⟨e,he⟩ := rotationPerm s.coords (fun _ _ => inject _ _) rot rot_cube h
  obtain ⟨f,hf⟩ := rotationPerm s.coords (fun _ _ => inject _ _) rot' rot'_cube h'
  apply rotation_tight _ e f
  · intro i
    simp [Function.comp_apply,he,rot,point]
  · intro i
    have evalNeg (a : Coeff) : eval (negCoeff a) = -eval a := by
      simp [negCoeff,eval]
      ring
    simp only [Function.comp_apply,hf,rot',point,evalNeg]

/-- Forma de L en las esquinas. La diagonal depende del grado del núcleo,
lo que permite las dos órbitas de cada dual rómbico. -/
noncomputable def degreeHessian {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℕ) (β : ℝ) (α : ℕ → ℝ) : Matrix I I ℝ :=
  fun i j => β * A i j + if i = j then α (∑ k, A i k) else 0

theorem degreeHessian_agrees {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {A : Matrix V V ℕ} {B : Matrix W W ℕ}
    (edges : Agrees G H A B) (β : ℝ) (α : ℕ → ℝ) :
    Agrees G H (degreeHessian A β α) (degreeHessian B β α) := by
  intro x y u v eq
  obtain ⟨e,he⟩ := match_witnesses eq
  have degree : (∑ i, A x i) = ∑ i, B u i := Fintype.sum_equiv e _ _ fun i => edges (he i).1
  simp only [degreeHessian,edges eq,profile_diagonal eq,degree]

/-- La identificación del núcleo del Hessiano es la conclusión que el artículo
cita como teorema 2.4 de Izmestiev. La isotropía y la multiplicación por
el proyector ya se deducen en Lean. -/
theorem Solid.gram_from_izmestiev (s : Solid) (L : Matrix (Fin s.order) (Fin s.order) ℝ)
    (sym : L.IsHermitian)
    (kernel : ∀ v, L *ᵥ v = 0 ↔ ∃ w, coordinateMatrix (point ∘ s.coords) *ᵥ w = v) :
    let p := point ∘ s.coords
    coordinateMatrix p * (coordinateMatrix p)ᵀ =
      (∑ i, (p i).1 * (p i).1) • kernelProjector L :=
  coordinateGram_eq_projector sym _ _ kernel s.coordinate_tight

/-- El polinomio del artículo en el rincón de las esquinas. Cada valor
propio distinto de cero contribuye una sola vez al producto. -/
noncomputable def kernelPolynomial {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} (sym : L.IsHermitian) : ℝ[X] := by
  classical
  exact ∏ t ∈ (Finset.univ.image sym.eigenvalues).erase 0, (1 - C t⁻¹ * X)

theorem kernelProjector_polynomial {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℝ} (sym : L.IsHermitian) : kernelProjector L = aeval L (kernelPolynomial sym) := by
  classical
  apply Eq.trans _ (cfc_polynomial _ _ (show IsSelfAdjoint L from sym))
  apply cfc_congr
  intro value hvalue
  obtain ⟨i,rfl⟩ := sym.eigenvalues_eq_spectrum_real ▸ hvalue
  by_cases zero : sym.eigenvalues i = 0
  · simp [kernelPolynomial,indicator,zero,Polynomial.eval_prod]
  · simp only [kernelPolynomial,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_one,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,indicator,if_neg zero]
    exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨zero,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (by simp [zero])).symm

private theorem matchCorners {I V : Type*} [Fintype V] {G : Graph V} (corner : I ↪ V)
    (mark : StableColor → Prop) (marked : ∀ v, mark (profile G v v) ↔ v ∈ Set.range corner)
    {i j k l : I} (h : profile G (corner i) (corner j) = profile G (corner k) (corner l)) :
    ∃ e : I ≃ I, ∀ t, profile G (corner i) (corner t) = profile G (corner k) (corner (e t)) ∧
      profile G (corner t) (corner j) = profile G (corner (e t)) (corner l) := by
  obtain ⟨f,hf⟩ := match_witnesses h
  let sub := f.subtypeEquiv (p := (· ∈ Set.range corner)) (q := (· ∈ Set.range corner)) (fun x => by
    exact (marked x).symm.trans ((Iff.of_eq (congrArg mark (profile_right_endpoint (hf x).1))).trans (marked (f x))))
  let idx := Equiv.ofInjective corner corner.injective
  let e := idx.trans (sub.trans idx.symm)
  have val (t : I) : corner (e t) = f (corner t) := Equiv.apply_ofInjective_symm corner.injective (sub (idx t))
  exact ⟨e,fun t => by rw [val]; exact hf (corner t)⟩

private def cornerAlgebra {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] (G : Graph V)
    (corner : I ↪ V) (mark : StableColor → Prop) (marked : ∀ v, mark (profile G v v) ↔ v ∈ Set.range corner) :
    Subalgebra ℝ (Matrix I I ℝ) where
  carrier := {A | ∀ ⦃i j k l⦄, profile G (corner i) (corner j) = profile G (corner k) (corner l) → A i j = A k l}
  add_mem' := by intro A B hA hB i j k l h; exact congrArg₂ (· + ·) (hA h) (hB h)
  mul_mem' := by
    intro A B hA hB i j k l h
    obtain ⟨e,he⟩ := matchCorners corner mark marked h
    exact Fintype.sum_equiv e _ _ fun t => congrArg₂ (· * ·) (hA (he t).1) (hB (he t).2)
  algebraMap_mem' := by
    intro t i j k l h
    have eq : i = j ↔ k = l := by simpa only [corner.injective.eq_iff] using profile_diagonal h
    simp only [Matrix.algebraMap_matrix_apply,eq]

private theorem polynomial_in_corner {I : Type*} [Fintype I] [DecidableEq I]
    (S : Subalgebra ℝ (Matrix I I ℝ)) {L : Matrix I I ℝ} (hL : L ∈ S) (p : ℝ[X]) : aeval L p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
  | monomial n t => simpa only [aeval_monomial] using S.mul_mem (S.algebraMap_mem t) (S.pow_mem hL n)

/-- Gram de los nueve núcleos en un grafo ambiente con parches o subdivisiones.
El grado de la diagonal se cuenta en el núcleo. Las hipótesis sobre el Hessiano
son su forma por órbitas y la identificación de su núcleo en el artículo. -/
theorem Solid.cornerGram_from_izmestiev {V : Type*} [Fintype V] {G : Graph V} (s : Solid)
    (corner : Fin s.order ↪ V) (mark edge : StableColor → Prop) [DecidablePred edge]
    (marked : ∀ v, mark (profile G v v) ↔ v ∈ Set.range corner)
    (A : Matrix (Fin s.order) (Fin s.order) ℕ)
    (adjacency : ∀ i j, A i j = if edge (profile G (corner i) (corner j)) then 1 else 0)
    (β : ℝ) (α : ℕ → ℝ) (sym : (degreeHessian A β α).IsHermitian)
    (kernel : ∀ v, degreeHessian A β α *ᵥ v = 0 ↔ ∃ w, coordinateMatrix (point ∘ s.coords) *ᵥ w = v)
    {i j k l} (h : profile G (corner i) (corner j) = profile G (corner k) (corner l)) :
    dot3 (point (s.coords i)) (point (s.coords j)) = dot3 (point (s.coords k)) (point (s.coords l)) := by
  classical
  let S := cornerAlgebra G corner mark marked
  have visible {u v u' v'} (e : profile G (corner u) (corner v) = profile G (corner u') (corner v')) :
      A u v = A u' v' := by rw [adjacency,adjacency,e]
  have hL : degreeHessian A β α ∈ S := by
    intro u v u' v' e
    obtain ⟨f,hf⟩ := matchCorners corner mark marked e
    have degree : (∑ t, A u t) = ∑ t, A u' t := Fintype.sum_equiv f _ _ fun t => visible (hf t).1
    have equal : u = v ↔ u' = v' := by simpa only [corner.injective.eq_iff] using profile_diagonal e
    simp only [degreeHessian,visible e,equal,degree]
  have proj : kernelProjector (degreeHessian A β α) ∈ S :=
    kernelProjector_polynomial sym ▸ polynomial_in_corner S hL (kernelPolynomial sym)
  let X := coordinateMatrix (point ∘ s.coords)
  have gr : X * Xᵀ ∈ S := by
    rw [show X * Xᵀ = _ from s.gram_from_izmestiev _ sym kernel]
    exact S.smul_mem proj _
  have eq : (X * Xᵀ) i j = (X * Xᵀ) k l := gr h
  simpa [X,Matrix.mul_apply,Fin.sum_univ_three,coordinateMatrix,dot3] using eq

end PlanarWL.Core
