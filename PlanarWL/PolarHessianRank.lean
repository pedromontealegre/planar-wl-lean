import PlanarWL.PolarRankCertificate

/-! El corango se obtiene sobre el hessiano del volumen original. La
transitividad de aristas fija el coeficiente fuera de la diagonal, y las
traslaciones fijan la diagonal. Una identidad exacta recupera las tres
coordenadas de todo vector del núcleo. -/

namespace PlanarWL.Core.PolarRank

open Matrix
open scoped Classical

private theorem eval_sum {I : Type*} (S : Finset I) (f : I → Coeff) :
    eval (∑ i ∈ S, f i) = ∑ i ∈ S, eval (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eval]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    exact eval_plus _ _

private theorem eval_nat (n : ℕ) : eval ((n : ℤ),0) = n := by simp [eval]

private theorem eval_gram (s : Solid) (i j : Fin s.order) :
    eval (gram s i j) = (s.vertexMatrix * s.vertexMatrixᵀ) i j := by
  simp [gram,eval_exactDot,Solid.vertexMatrix,coordinateMatrix,Matrix.mul_apply,Fin.sum_univ_three,dot3]

private noncomputable def stress (s : Solid) : Matrix (Fin s.order) (Fin s.order) ℝ := fun i j =>
  (if j ∈ s.neighbors i then (edgeFactor s : ℝ) else 0) -
    (if i = j then eval (diagonal s (s.neighbors i).card) else 0)

private theorem certificate (s : Solid) :
    let G := s.vertexMatrix * s.vertexMatrixᵀ
    let R : Matrix (Fin s.order) (Fin s.order) ℝ := fun i j => eval (coeff s i j)
    R * stress s + (factor s : ℝ) • G = ((factor s : ℝ) * eval (alpha s)) • 1 := by
  classical
  dsimp only
  ext i j
  have raw := congrArg eval ((checked s).2.2.2.2 i j)
  have add (a b : Coeff) : eval (a+b) = eval a + eval b := eval_plus a b
  simp only [add,eval_sub,eval_times,eval_nat,eval_sum,apply_ite eval,eval_gram] at raw
  have turn (k : Fin s.order) : j ∈ s.neighbors k ↔ k ∈ s.neighbors j := s.graph.adj_comm k j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.mul_apply,
    stress,mul_sub,Finset.sum_sub_distrib,turn,mul_ite,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul]
  rw [mul_comm _ (edgeFactor s : ℝ)]
  split_ifs at raw ⊢ <;> simpa [eval,Matrix.mul_apply] using raw

private theorem stress_diagonal (s : Solid) (i : Fin s.order) :
    let G := s.vertexMatrix * s.vertexMatrixᵀ
    eval (diagonal s (s.neighbors i).card) * G i i =
      (edgeFactor s : ℝ) * ∑ j ∈ s.neighbors i, G j i := by
  have h := congrArg eval ((checked s).2.2.2.1 i).2
  simpa only [eval_times,eval_nat,eval_sum,eval_gram] using h

private theorem constant_edge (s : Solid)
    (sym : ∀ i j, s.negativeVolumeHessian i j = s.negativeVolumeHessian j i) :
    ∃ β : ℝ, ∀ i j, s.graph.Adj i j → s.negativeVolumeHessian i j = β := by
  let ab := OrbitCertificate.edgeBase s
  have edge : s.graph.Adj ab.1 ab.2 := (ConvexCertificate.checked s).2.2.2.1.1
  refine ⟨s.negativeVolumeHessian ab.1 ab.2,fun i j h => ?_⟩
  obtain ⟨e,p,⟨x,y⟩ | ⟨x,y⟩⟩ := s.coreOrbits.edges ab.1 ab.2 i j edge h
  · simpa only [x,y] using s.hessian_of_polarSymmetry p ab.1 ab.2
  · exact (sym i j).trans (by simpa only [x,y] using s.hessian_of_polarSymmetry p ab.1 ab.2)

private theorem normalized (s : Solid) {β : ℝ}
    (edge : ∀ i j, s.graph.Adj i j → s.negativeVolumeHessian i j = β)
    (off : ∀ i j, i ≠ j → ¬s.graph.Adj i j → s.negativeVolumeHessian i j = 0) :
    (edgeFactor s : ℝ) • s.negativeVolumeHessian = β • stress s := by
  let H := s.negativeVolumeHessian
  let G := s.vertexMatrix * s.vertexMatrixᵀ
  have shape (i j : Fin s.order) :
      H i j = (if j ∈ s.neighbors i then β else 0) + (if j = i then H i i else 0) := by
    by_cases e : j = i
    · subst j
      simp [show i ∉ s.neighbors i from s.graph.loopless i]
    · by_cases a : s.graph.Adj i j
      · simp [show j ∈ s.neighbors i from a,e,H,edge i j a]
      · simp [show j ∉ s.neighbors i from a,e,H,off i j (Ne.symm e) a]
  have equilibrium (i : Fin s.order) : β * (∑ j ∈ s.neighbors i, G j i) + H i i * G i i = 0 := by
    have null := congrFun (s.hessian_annihilates_translations (s.vertexMatrix i)) i
    have gram (j : Fin s.order) : (s.vertexMatrix *ᵥ s.vertexMatrix i) j = G j i := rfl
    change ∑ j, H i j * (s.vertexMatrix *ᵥ s.vertexMatrix i) j = 0 at null
    have split : ∑ j, H i j * G j i =
        ∑ j, ((if j ∈ s.neighbors i then β else 0) + (if j = i then H i i else 0)) * G j i :=
      Finset.sum_congr rfl fun j _ => congrArg (· * G j i) (shape i j)
    simp only [gram] at null
    rw [split] at null
    simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_mem,
      Finset.univ_inter,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum] at null
    exact null
  ext i j
  change (edgeFactor s : ℝ) * H i j = β * stress s i j
  rw [shape]
  by_cases h : i = j
  · subst j
    simp only [show i ∉ s.neighbors i from s.graph.loopless i,if_false,if_true,zero_add,stress,zero_sub,mul_neg]
    apply mul_right_cancel₀ (b := G i i)
    · exact (eval_gram s i i ▸ positive_real ((checked s).2.2.2.1 i).1).ne'
    · have row := congrArg ((edgeFactor s : ℝ) * ·) (equilibrium i)
      have dg := congrArg (β * ·) (stress_diagonal s i)
      change β * (_ * G i i) = β * ((edgeFactor s : ℝ) * ∑ j ∈ s.neighbors i, G j i) at dg
      ring_nf at row dg ⊢
      linarith only [row,dg]
  · by_cases edge : j ∈ s.neighbors i <;> simp [stress,h,Ne.symm h,edge,mul_comm]

/-- El hessiano no nulo, simétrico y soportado en aristas tiene exactamente
el núcleo de traslaciones para cada uno de los nueve poliedros del artículo. -/
theorem corank (s : Solid) (nz : s.negativeVolumeHessian ≠ 0)
    (sym : ∀ i j, s.negativeVolumeHessian i j = s.negativeVolumeHessian j i)
    (off : ∀ i j, i ≠ j → ¬s.graph.Adj i j → s.negativeVolumeHessian i j = 0) :
    Module.finrank ℝ (LinearMap.ker s.negativeVolumeHessian.mulVecLin) = 3 := by
  obtain ⟨β,weight⟩ := constant_edge s sym
  have same := normalized s weight off
  have scale : (edgeFactor s : ℝ) ≠ 0 := by exact_mod_cast (checked s).2.1.ne'
  have nb : β ≠ 0 := by
    rintro rfl
    rw [zero_smul,smul_eq_zero] at same
    exact same.elim scale nz
  have c : (factor s : ℝ) ≠ 0 := by exact_mod_cast (checked s).1.ne'
  have a := (positive_real (checked s).2.2.1).ne'
  have kernel : LinearMap.ker s.negativeVolumeHessian.mulVecLin = LinearMap.range s.vertexMatrix.mulVecLin := by
    apply le_antisymm
    · intro x hx
      change s.negativeVolumeHessian *ᵥ x = 0 at hx
      have sx := congrArg (· *ᵥ x) same
      simp only [smul_mulVec_assoc,hx,smul_zero] at sx
      have zero : stress s *ᵥ x = 0 := (smul_eq_zero.mp sx.symm).resolve_left nb
      have proj := congrArg (· *ᵥ x) (certificate s)
      simp only [add_mulVec,← mulVec_mulVec,zero,mulVec_zero,zero_add,smul_mulVec_assoc,one_mulVec] at proj
      have y : s.vertexMatrix *ᵥ (s.vertexMatrixᵀ *ᵥ x) = eval (alpha s) • x := by
        apply smul_right_injective (M := Fin s.order → ℝ) c
        simpa only [smul_smul] using proj
      refine ⟨(eval (alpha s))⁻¹ • (s.vertexMatrixᵀ *ᵥ x),?_⟩
      change s.vertexMatrix *ᵥ _ = x
      rw [mulVec_smul,y,inv_smul_smul₀ a]
    · rintro _ ⟨w,rfl⟩
      exact s.hessian_annihilates_translations w
  rw [kernel,LinearMap.finrank_range_of_inj s.coordinateMap_injective]
  simp

end PlanarWL.Core.PolarRank
