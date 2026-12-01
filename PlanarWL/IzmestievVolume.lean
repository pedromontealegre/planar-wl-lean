import PlanarWL.PolyhedralProjector
import PlanarWL.CoreIdentification
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! El hessiano negativo del volumen del polar en la sección 6.1.
Trasladar el polar deja fijo el volumen y anula las tres direcciones
de traslación en el hessiano. El corango tres es el dato de Izmestiev. -/

namespace PlanarWL.Core

open Matrix MeasureTheory
open scoped Classical

noncomputable abbrev Solid.vertexMatrix (s : Solid) := coordinateMatrix (point ∘ s.coords)

def Solid.polarRegion (s : Solid) (h : Fin s.order → ℝ) : Set (Fin 3 → ℝ) :=
  {u | s.vertexMatrix *ᵥ u ≤ h}

noncomputable def Solid.polarVolume (s : Solid) (h : Fin s.order → ℝ) : ℝ :=
  (volume (s.polarRegion h)).toReal

noncomputable def Solid.volumePartial (s : Solid) (i : Fin s.order) (h : Fin s.order → ℝ) : ℝ :=
  fderiv ℝ s.polarVolume h (Pi.single i 1)

noncomputable def Solid.negativeVolumeHessian (s : Solid) : Matrix (Fin s.order) (Fin s.order) ℝ :=
  fun i j => -(fderiv ℝ (s.volumePartial i) 1 (Pi.single j 1))

theorem Solid.polarVolume_translate (s : Solid) (h : Fin s.order → ℝ) (a : Fin 3 → ℝ) :
    s.polarVolume (h + s.vertexMatrix *ᵥ a) = s.polarVolume h := by
  have translate : s.polarRegion (h + s.vertexMatrix *ᵥ a) = (fun x => x + -a) ⁻¹' s.polarRegion h := by
    ext x
    change (s.vertexMatrix *ᵥ x ≤ h + s.vertexMatrix *ᵥ a) ↔ s.vertexMatrix *ᵥ (x + -a) ≤ h
    rw [mulVec_add,mulVec_neg,← sub_eq_add_neg,sub_le_iff_le_add]
  simp only [Solid.polarVolume,translate,measure_preimage_add_right]

private theorem derivative_on_constant_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (x u : E) (constant : ∀ t : ℝ, g (x+t • u) = g x) : fderiv ℝ g x u = 0 := by
  by_cases diff : DifferentiableAt ℝ g x
  · have line : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
      simpa only [zero_add,one_smul] using
        HasDerivAt.add (hasDerivAt_const (0 : ℝ) x) ((hasDerivAt_id' (0 : ℝ)).smul_const u)
    have derivative : HasDerivAt (g ∘ (fun t : ℝ => x+t • u)) (fderiv ℝ g x u) 0 :=
      diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
    have eq : g ∘ (fun t : ℝ => x+t • u) = fun _ => g x := funext constant
    rw [eq] at derivative
    exact derivative.unique (hasDerivAt_const 0 (g x))
  · simp [fderiv_zero_of_not_differentiableAt diff]

theorem Solid.hessian_annihilates_translations (s : Solid) (a : Fin 3 → ℝ) :
    s.negativeVolumeHessian *ᵥ (s.vertexMatrix *ᵥ a) = 0 := by
  have invariant (i : Fin s.order) (h : Fin s.order → ℝ) (b : Fin 3 → ℝ) :
      s.volumePartial i (h + s.vertexMatrix *ᵥ b) = s.volumePartial i h := by
    have eq : (fun k => s.polarVolume (k + s.vertexMatrix *ᵥ b)) = s.polarVolume :=
      funext fun k => s.polarVolume_translate k b
    unfold Solid.volumePartial
    rw [← fderiv_comp_add_right,eq]
  funext i
  let u := s.vertexMatrix *ᵥ a
  let d := fderiv ℝ (s.volumePartial i) 1
  have zero : d u = 0 := derivative_on_constant_line _ _ u (fun t => by
    simpa only [u,mulVec_smul] using invariant i 1 (t • a))
  let e (j : Fin s.order) : Fin s.order → ℝ := Pi.single j 1
  have expand : (∑ j, u j • e j) = u := by
    funext j
    simp [e,Pi.single_apply,Finset.sum_apply,eq_comm]
  have sum : (∑ j, u j * d (e j)) = 0 := by
    calc
      _ = ∑ j, d (u j • e j) := Finset.sum_congr rfl fun j _ => (d.map_smul _ _).symm
      _ = d (∑ j, u j • e j) := (map_sum ..).symm
      _ = 0 := by rw [expand,zero]
  change (∑ j, -(d (e j)) * u j) = 0
  simp only [neg_mul,Finset.sum_neg_distrib,neg_eq_zero]
  simpa only [mul_comm] using sum

theorem Solid.coordinate_scale_pos (s : Solid) :
    0 < ∑ j, (point (s.coords j)).1 * (point (s.coords j)).1 := by
  have existsX (k : Solid) : ∃ i, (k.coords i).1 ≠ (0,0) := by cases k <;> decide
  obtain ⟨i,hi⟩ := existsX s
  have hx : (point (s.coords i)).1 ≠ 0 := fun eq => hi (eval_injective (eq.trans (by simp [eval])))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hx⟩

theorem Solid.coordinateMap_injective (s : Solid) : Function.Injective s.vertexMatrix.mulVecLin := by
  intro x y eq
  have both := congrArg (fun v => s.vertexMatrixᵀ *ᵥ v) eq
  change s.vertexMatrixᵀ *ᵥ (s.vertexMatrix *ᵥ x) = s.vertexMatrixᵀ *ᵥ (s.vertexMatrix *ᵥ y) at both
  rw [mulVec_mulVec,mulVec_mulVec,s.coordinate_tight,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,one_mulVec] at both
  exact smul_right_injective (M := Fin 3 → ℝ) s.coordinate_scale_pos.ne' both

/-- Para los nueve núcleos, el corango del teorema 2.4 y la invariancia
por traslación determinan exactamente el núcleo del hessiano. -/
theorem Solid.volumeHessian_kernel (s : Solid)
    (corank : Module.finrank ℝ (LinearMap.ker s.negativeVolumeHessian.mulVecLin) = 3) (v : Fin s.order → ℝ) :
    s.negativeVolumeHessian *ᵥ v = 0 ↔ ∃ w, s.vertexMatrix *ᵥ w = v := by
  have sub : LinearMap.range s.vertexMatrix.mulVecLin ≤ LinearMap.ker s.negativeVolumeHessian.mulVecLin := by
    rintro _ ⟨w,rfl⟩
    exact s.hessian_annihilates_translations w
  have rank : Module.finrank ℝ (LinearMap.range s.vertexMatrix.mulVecLin) = 3 := by
    rw [LinearMap.finrank_range_of_inj s.coordinateMap_injective]
    simp
  exact Iff.of_eq (congrArg (v ∈ ·) (Submodule.eq_of_le_of_finrank_eq sub (rank.trans corank.symm)).symm)

end PlanarWL.Core
