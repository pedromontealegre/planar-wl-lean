import PlanarWL.SpaceGram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! La isometría lineal de los espacios generados del lema de alineación (§2).
El producto en Point3 es euclídeo. Para hablar de isometrías usamos la norma 2 de mathlib. -/

namespace PlanarWL

open scoped InnerProductSpace

abbrev CloudSpan {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : I → E) :=
  Submodule.span ℝ (Set.range p)

def cloudPoint {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : I → E) (i : I) :
    CloudSpan p := ⟨p i,Submodule.subset_span ⟨i,rfl⟩⟩

/-- La igualdad de los dos Grams hace bien definida la aplicación que envía
cada combinación lineal a la combinación con los mismos coeficientes. -/
theorem span_isometry_of_gram {I J E E' : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (p : I → E) (q : J → E') (e : I ≃ J)
    (gram : ∀ i j, ⟪p i,p j⟫_ℝ = ⟪q (e i),q (e j)⟫_ℝ) :
    ∃ f : CloudSpan p ≃ₗᵢ[ℝ] CloudSpan q, ∀ i, f (cloudPoint p i) = cloudPoint q (e i) := by
  classical
  let A := Fintype.linearCombination ℝ p
  let B := Fintype.linearCombination ℝ (q ∘ e)
  have ra : LinearMap.range A = CloudSpan p := Fintype.range_linearCombination ℝ p
  have rb : LinearMap.range B = CloudSpan q := by
    have all : Set.range (q ∘ e) = Set.range q := by
      ext z
      exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩
    rw [show LinearMap.range B = Submodule.span ℝ (Set.range (q ∘ e)) from Fintype.range_linearCombination ℝ _, all]
  have scalar (c d : I → ℝ) : ⟪B c,B d⟫_ℝ = ⟪A c,A d⟫_ℝ := by
    simp only [A,B,Fintype.linearCombination_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,Function.comp_apply,gram]
  let P := A.codRestrict (CloudSpan p) fun c => ra ▸ LinearMap.mem_range_self A c
  let Q := B.codRestrict (CloudSpan q) fun c => rb ▸ LinearMap.mem_range_self B c
  have ontoP (x : CloudSpan p) : ∃ c, P c = x := by
    obtain ⟨c,h⟩ := (show x.val ∈ LinearMap.range A from ra.symm ▸ x.property)
    exact ⟨c,Subtype.ext h⟩
  have ontoQ (x : CloudSpan q) : ∃ c, Q c = x := by
    obtain ⟨c,h⟩ := (show x.val ∈ LinearMap.range B from rb.symm ▸ x.property)
    exact ⟨c,Subtype.ext h⟩
  have factors {c d : I → ℝ} (same : P c = P d) : Q c = Q d := by
    have left : A (c-d) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val same
    apply Subtype.ext
    change B c = B d
    rw [← sub_eq_zero,← map_sub]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [scalar,left,inner_zero_left]
  let extend (x : CloudSpan p) := Q (ontoP x).choose
  have computes (c) : extend (P c) = Q c := factors (ontoP (P c)).choose_spec
  let L : CloudSpan p →ₗ[ℝ] CloudSpan q := {
    toFun := extend
    map_add' := by
      intro x y
      obtain ⟨c,rfl⟩ := ontoP x
      obtain ⟨d,rfl⟩ := ontoP y
      rw [← P.map_add,computes,Q.map_add,computes,computes]
    map_smul' := by
      intro t x
      obtain ⟨c,rfl⟩ := ontoP x
      rw [← P.map_smul,computes,Q.map_smul,computes]
      rfl }
  let T := L.isometryOfInner (by
    intro x y
    obtain ⟨c,rfl⟩ := ontoP x
    obtain ⟨d,rfl⟩ := ontoP y
    change ⟪extend (P c),extend (P d)⟫_ℝ = _
    rw [computes,computes]
    exact scalar c d)
  have onto : Function.Surjective T := by
    intro y
    obtain ⟨d,rfl⟩ := ontoQ y
    exact ⟨P d,computes d⟩
  refine ⟨LinearIsometryEquiv.ofSurjective T onto,fun i => ?_⟩
  have atP : P (Pi.single i 1) = cloudPoint p i := Subtype.ext (by simp [P,A,cloudPoint])
  have atQ : Q (Pi.single i 1) = cloudPoint q (e i) := Subtype.ext (by simp [Q,B,cloudPoint])
  change extend (cloudPoint p i) = _
  rw [← atP,computes,atQ]

noncomputable def euclideanPoint (v : Point3) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 _).symm ![v.1,v.2.1,v.2.2]

theorem euclideanPoint_inner (v w : Point3) :
    ⟪euclideanPoint v,euclideanPoint w⟫_ℝ = dot3 v w := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change w.1*v.1 + w.2.1*v.2.1 + w.2.2*v.2.2 = _
  simp only [dot3,mul_comm]

/-- Lema de alineación del artículo con la isometría lineal, ambas imágenes
prescritas y todos los colores de la fila. -/
theorem row_linear_isometry {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
    {p : V → Point3} {q : W → Point3} (ip : Function.Injective p) (iq : Function.Injective q)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {a b : V} {u v : W} (ha : p a ≠ 0) (h : profile G a b = profile H u v) :
    ∃ (e : V ≃ W) (f : CloudSpan (euclideanPoint ∘ p) ≃ₗᵢ[ℝ] CloudSpan (euclideanPoint ∘ q)),
      e a = u ∧ e b = v ∧ (∀ i, profile G a i = profile H u (e i)) ∧
        ∀ i, f (cloudPoint (euclideanPoint ∘ p) i) = cloudPoint (euclideanPoint ∘ q) (e i) := by
  obtain ⟨e,ea,eb,row,gr⟩ := row_gram_alignment ip iq coh ha h
  obtain ⟨f,hf⟩ := span_isometry_of_gram (euclideanPoint ∘ p) (euclideanPoint ∘ q) e (by
    intro i j
    simpa only [Function.comp_apply,euclideanPoint_inner] using gr i j)
  exact ⟨e,f,ea,eb,fun i => by simpa only [ea] using profile_reverse (row i),hf⟩

end PlanarWL
