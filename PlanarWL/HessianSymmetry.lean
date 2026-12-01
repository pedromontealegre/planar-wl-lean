import PlanarWL.PolyhedralDisks
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! La forma por grados del hessiano en la sección 6.1. Una simetría
del polar preserva el volumen desplazado, por lo que permuta las dos
derivadas direccionales. El argumento acepta órbitas de aristas sin
orientación, también para los duales rómbicos. -/

namespace PlanarWL.Core

open Matrix MeasureTheory
open scoped Classical

private noncomputable def permuteHeights {I : Type*} (e : Equiv.Perm I) : (I → ℝ) ≃L[ℝ] (I → ℝ) where
  toFun h i := h (e.symm i)
  invFun h i := h (e i)
  left_inv h := funext fun i => by simp
  right_inv h := funext fun i => by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply (e.symm i)
  continuous_invFun := continuous_pi fun i => continuous_apply (e i)

private theorem permute_single {I : Type*} [DecidableEq I] (e : Equiv.Perm I) (i : I) :
    permuteHeights e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  change (Pi.single i 1 : I → ℝ) (e.symm j) = (Pi.single (e i) 1 : I → ℝ) j
  simp only [Pi.single_apply,Equiv.symm_apply_eq]

/-- Cambio ortogonal de variables que permuta los semiespacios del polar
en las coordenadas concretas del artículo. -/
def Solid.PolarSymmetry (s : Solid) (e : Equiv.Perm (Fin s.order)) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ * M = 1 ∧
    ∀ x i, (s.vertexMatrix *ᵥ (M *ᵥ x)) (e i) = (s.vertexMatrix *ᵥ x) i

private theorem Solid.volume_of_polarSymmetry {s : Solid} {e : Equiv.Perm (Fin s.order)}
    (sym : s.PolarSymmetry e) (h : Fin s.order → ℝ) :
    s.polarVolume (permuteHeights e h) = s.polarVolume h := by
  obtain ⟨M,orth,perm⟩ := sym
  have detsq : M.det * M.det = 1 := by simpa using congrArg Matrix.det orth
  have det : |M.det| = 1 := by
    rcases mul_self_eq_one_iff.mp detsq with eq | eq <;> simp [eq]
  let T := M.toLin'
  have continuousT : Continuous T := T.continuous_of_finiteDimensional
  have ne : M.det ≠ 0 := fun z => by simp [z] at det
  have measureT : Measure.map T volume = volume := by
    simpa [T,abs_inv,det] using Real.map_matrix_volume_pi_eq_smul_volume_pi ne
  have closed (k) : IsClosed (s.polarRegion k) :=
    isClosed_Iic.preimage s.vertexMatrix.mulVecLin.continuous_of_finiteDimensional
  have pre : T ⁻¹' s.polarRegion (permuteHeights e h) = s.polarRegion h := by
    ext x
    constructor
    · intro inside i
      have side : (s.vertexMatrix *ᵥ (M *ᵥ x)) (e i) ≤ h (e.symm (e i)) := inside (e i)
      simpa only [perm,e.symm_apply_apply] using side
    · intro inside j
      obtain ⟨i,rfl⟩ := e.surjective j
      change (s.vertexMatrix *ᵥ (M *ᵥ x)) (e i) ≤ h (e.symm (e i))
      simpa only [perm,e.symm_apply_apply] using inside i
  unfold Solid.polarVolume
  rw [← pre,← Measure.map_apply continuousT.measurable (closed _).measurableSet,measureT]

private theorem partial_of_symmetry {I : Type*} [Fintype I] (e : Equiv.Perm I)
    (f g : (I → ℝ) → ℝ) (same : f ∘ permuteHeights e = g) (h u : I → ℝ) :
    fderiv ℝ f (permuteHeights e h) (permuteHeights e u) = fderiv ℝ g h u := by
  have eq := (permuteHeights e).comp_right_fderiv (f := f) (x := h)
  rw [same] at eq
  exact (congrArg (fun d : (I → ℝ) →L[ℝ] ℝ => d u) eq).symm

theorem Solid.hessian_of_polarSymmetry {s : Solid} {e : Equiv.Perm (Fin s.order)}
    (sym : s.PolarSymmetry e) (i j : Fin s.order) :
    s.negativeVolumeHessian (e i) (e j) = s.negativeVolumeHessian i j := by
  have volumeEq : s.polarVolume ∘ permuteHeights e = s.polarVolume := funext (s.volume_of_polarSymmetry sym)
  have first : s.volumePartial (e i) ∘ permuteHeights e = s.volumePartial i := by
    funext h
    simpa only [Function.comp_apply,Solid.volumePartial,permute_single] using
      partial_of_symmetry e _ _ volumeEq h (Pi.single i 1)
  have one : permuteHeights e 1 = 1 := rfl
  simpa only [Solid.negativeVolumeHessian,neg_inj,one,permute_single] using
    partial_of_symmetry e _ _ first 1 (Pi.single j 1)

/-- Las propiedades de la matriz de Izmestiev usadas aquí. La simetría
permite cambiar la orientación al comparar dos aristas. -/
structure IzmestievMatrix (s : Solid) : Prop where
  symmetric : ∀ i j, s.negativeVolumeHessian i j = s.negativeVolumeHessian j i
  support : ∀ i j, i ≠ j → ¬ s.graph.Adj i j → s.negativeVolumeHessian i j = 0
  corank : Module.finrank ℝ (LinearMap.ker s.negativeVolumeHessian.mulVecLin) = 3

/-- Transitividad geométrica en aristas no orientadas y en cada clase
de grado. Se formulan sobre los semiespacios que definen el volumen. -/
structure CoreOrbits (s : Solid) : Prop where
  vertices : ∀ i j, s.graph.degree i = s.graph.degree j →
    ∃ e : Equiv.Perm (Fin s.order), s.PolarSymmetry e ∧ e i = j
  edges : ∀ i j u v, s.graph.Adj i j → s.graph.Adj u v →
    ∃ e : Equiv.Perm (Fin s.order), s.PolarSymmetry e ∧
      ((e i = u ∧ e j = v) ∨ (e i = v ∧ e j = u))

theorem hessianData_of_orbits (s : Solid) (izm : IzmestievMatrix s) (orbits : CoreOrbits s) :
    Nonempty (HessianData s) := by
  classical
  let H := s.negativeVolumeHessian
  let E := {ij : Fin s.order × Fin s.order // s.graph.Adj ij.1 ij.2}
  let β := if h : Nonempty E then H (Classical.choice h).1.1 (Classical.choice h).1.2 else 0
  let α (d : ℕ) := if h : ∃ u, s.graph.degree u = d then H h.choose h.choose else 0
  have edgeVal {i j} (edge : s.graph.Adj i j) : β = H i j := by
    have ex : Nonempty E := ⟨⟨(i,j),edge⟩⟩
    let b := Classical.choice ex
    obtain ⟨e,sym,h | h⟩ := orbits.edges b.1.1 b.1.2 i j b.2 edge
    · simpa only [β,dif_pos ex,← h.1,← h.2] using (s.hessian_of_polarSymmetry sym b.1.1 b.1.2).symm
    · have eq := (s.hessian_of_polarSymmetry sym b.1.1 b.1.2).symm
      change H b.1.1 b.1.2 = H (e b.1.1) (e b.1.2) at eq
      simpa only [β,dif_pos ex] using (eq.trans ((congrArg₂ H h.1 h.2).trans (izm.symmetric j i)))
  have vertexVal (i) : α (s.graph.degree i) = H i i := by
    have ex : ∃ u, s.graph.degree u = s.graph.degree i := ⟨i,rfl⟩
    obtain ⟨e,sym,eq⟩ := orbits.vertices ex.choose i ex.choose_spec
    simpa only [α,dif_pos ex,← eq] using (s.hessian_of_polarSymmetry sym ex.choose ex.choose).symm
  have degree (i) : ∑ j, s.adjacency i j = s.graph.degree i := by
    simp [Solid.adjacency,← s.graph.card_neighborFinset_eq_degree,s.graph.neighborFinset_eq_filter]
  refine ⟨⟨β,α,?_,izm.corank⟩⟩
  ext i j
  by_cases eq : i = j
  · subst j
    simp only [degreeHessian,if_pos rfl,degree]
    simpa [Solid.adjacency] using (vertexVal i).symm
  · by_cases edge : s.graph.Adj i j
    · simpa [degreeHessian,Solid.adjacency,eq,edge] using (edgeVal edge).symm
    · simpa [degreeHessian,Solid.adjacency,eq,edge] using izm.support i j eq edge

end PlanarWL.Core
