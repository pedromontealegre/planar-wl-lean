import PlanarWL.PolyhedralDisks
import PlanarWL.Lens

/-! Elección simultánea del parámetro de la sección 6. Las tres matrices
de coeficientes son independientes de t también en las lentes. -/

namespace PlanarWL.Core

open Matrix Filter PolyhedralPins
open scoped Classical Topology
variable {V : Type} [Fintype V] {G : Graph V}

/-- Posiciones de orden cero, uno y dos en la fórmula del manuscrito,
después de la extensión armónica a todos los vértices. -/
noncomputable def Solid.cloudCoefficients (s : Solid) (G : Graph V) (c : Fin s.order ↪ V)
    (m : Marks) (double : Bool) : Fin 3 → Matrix V (Fin 3) ℝ :=
  let W := boundaryWeights G (markedSet G m.skeleton)
  let X := coordinateMatrix (s.cornerPoint c)
  let mid := (2:ℝ)⁻¹ • incidence G m
  let q := if double then normalizeRows (outsideBundle G m) * initial G m else mid
  ![(W*(cornerDiag G m+mid))*X,(W*mid)*X,(W*(q-mid))*X]

theorem Solid.cloud_expansion (s : Solid) (G : Graph V) (c : Fin s.order ↪ V) (m : Marks)
    (double : Bool) (t : ℝ) (v : V) (j : Fin 3) :
    let A := s.cloudCoefficients G c m double
    coordinateMatrix (s.cloud G c m double t) v j = A 0 v j + t * A 1 v j + t^2 * A 2 v j := by
  let W := boundaryWeights G (markedSet G m.skeleton)
  let X := coordinateMatrix (s.cornerPoint c)
  let mid := (2:ℝ)⁻¹ • incidence G m
  let q := if double then normalizeRows (outsideBundle G m) * initial G m else mid
  have expand : (W * coefficients G m double t) * X =
      (W*(cornerDiag G m+mid))*X + t • ((W*mid)*X) + t^2 • ((W*(q-mid))*X) := by
    change (W * (cornerDiag G m + (1+t) • mid + t^2 • (q-mid))) * X = _
    simp only [add_smul,one_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    abel
  have entry := congrArg (fun M : Matrix V (Fin 3) ℝ => M v j) expand
  fin_cases j <;> exact entry

private theorem quadratic_near {a b c : ℝ} (distinct : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a+t*b+t^2*c ≠ 0 := by
  by_cases ha : a=0
  · by_cases hb : b=0
    · have hc := (distinct.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb)
      filter_upwards [self_mem_nhdsWithin] with t h
      simpa [ha,hb] using mul_ne_zero (pow_ne_zero 2 (ne_of_gt h)) hc
    · have near : ∀ᶠ t in 𝓝 (0:ℝ), b+t*c ≠ 0 := by
        apply (show ContinuousAt (fun t : ℝ => b+t*c) 0 by fun_prop).eventually_ne
        simpa using hb
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ne pos
      rw [ha,zero_add,show t*b+t^2*c = t*(b+t*c) by ring]
      exact mul_ne_zero (ne_of_gt pos) ne
  · have near : ∀ᶠ t in 𝓝 (0:ℝ), a+t*b+t^2*c ≠ 0 := by
      apply (show ContinuousAt (fun t : ℝ => a+t*b+t^2*c) 0 by fun_prop).eventually_ne
      simpa using ha
    exact near.filter_mono nhdsWithin_le_nhds

/-- Basta distinguir cada par en un solo parámetro real, que puede depender
del par. Entonces el dibujo completo es inyectivo para todo t positivo
suficientemente pequeño. -/
theorem Solid.cloud_injective_near (s : Solid) (G : Graph V) (c : Fin s.order ↪ V) (m : Marks) (double : Bool) :
    (∀ x y : V, x ≠ y → ∃ t, s.cloud G c m double t x ≠ s.cloud G c m double t y) ↔
      ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (s.cloud G c m double t) := by
  classical
  let A := s.cloudCoefficients G c m double
  let p := s.cloud G c m double
  constructor
  · intro separates
    have pair (x y : V) : ∀ᶠ t in 𝓝[>] (0:ℝ), p t x = p t y → x=y := by
      by_cases eq : x=y
      · exact Eventually.of_forall fun _ _ => eq
      obtain ⟨t,ne⟩ := separates x y eq
      have different : ∃ j : Fin 3, coordinateMatrix (p t) x j ≠ coordinateMatrix (p t) y j := by
        apply not_forall.mp
        intro h
        exact ne (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))
      obtain ⟨j,hj⟩ := different
      let d (r : Fin 3) := A r x j - A r y j
      have coeff : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
        apply Classical.byContradiction
        intro h
        push_neg at h
        apply hj
        rw [s.cloud_expansion,s.cloud_expansion]
        change A 0 x j + _ * A 1 x j + _ * A 2 x j = A 0 y j + _ * A 1 y j + _ * A 2 y j
        rw [sub_eq_zero.mp h.1,sub_eq_zero.mp h.2.1,sub_eq_zero.mp h.2.2]
      filter_upwards [quadratic_near coeff] with u hu same
      exfalso
      apply hu
      have samej : coordinateMatrix (p u) x j = coordinateMatrix (p u) y j :=
        congrArg (fun z => coordinateMatrix (fun _ : Unit => z) () j) same
      rw [s.cloud_expansion,s.cloud_expansion] at samej
      dsimp only [d]
      linear_combination samej
    exact (eventually_all.mpr fun x => eventually_all.mpr (pair x)).mono fun t h _ _ he => h _ _ he
  · intro h x y ne
    obtain ⟨t,ht⟩ := h.exists
    exact ⟨t,ht.ne ne⟩

end PlanarWL.Core
