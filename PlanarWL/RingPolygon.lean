import PlanarWL.RingLens

/-! Convexidad estricta de las proyecciones de los contornos grandes
del anillo de la sección 5. Cada semilado tiene una recta de soporte propia. -/

namespace PlanarWL.Article

open Filter
open scoped Topology
variable {n : ℕ} [NeZero n]

noncomputable def ringPolygon (t : ℝ) (v : Bool × ZMod n) : ℝ × ℝ :=
  if v.1 then ((1+t)/2) • (equatorPoint v.2 + equatorPoint (v.2+1)) else equatorPoint v.2

def ringEndpoint (i : ZMod n) (last : Bool) := if last then i+1 else i

/-- Coordenada tangencial normalizada en los dos extremos de la cuerda. -/
private noncomputable def tangent (i : ZMod n) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  let a := equatorPoint i
  let b := equatorPoint (i+1)
  (a.1*b.2-a.2*b.1)⁻¹ • ((a.2+b.2) • LinearMap.fst ℝ ℝ ℝ - (a.1+b.1) • LinearMap.snd ℝ ℝ ℝ)

private theorem tangent_ends (size : 3 ≤ n) (i : ZMod n) :
    tangent i (equatorPoint i) = 1 ∧ tangent i (equatorPoint (i+1)) = -1 := by
  have h := ring_det size i
  simp only [tangent,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
  constructor <;> field_simp [h] <;> ring

private theorem initial_middle {i j : ZMod n} (size : 3 ≤ n) (off : j ≠ i) :
    regularChordForm i (ringPolygon 0 (true,j)) < regularChordLevel n := by
  have atLeast : ¬(j=i ∨ j=i+1) ∨ ¬(j+1=i ∨ j+1=i+1) := by
    by_contra! both
    have a := both.1.resolve_left off
    have b := both.2.resolve_right fun eq => off (add_right_cancel eq)
    exact prev_ne_next size j (by linear_combination a-b)
  simp only [ringPolygon,if_true,map_smul,map_add,smul_eq_mul]
  rcases atLeast with a | b
  · linarith [regularChord_strict size a,regularChord_le size i (j+1)]
  · linarith [regularChord_le size i j,regularChord_strict size b]

/-- Una forma soporte para cada par consecutivo de la lista esquina,
intermedio, esquina. Las desigualdades son estrictas en todos los demás clavos. -/
theorem ringPolygon_strict (size : 3 ≤ n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : ZMod n) (last : Bool), ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ,
      L (ringPolygon t (false,ringEndpoint i last)) = L (ringPolygon t (true,i)) ∧
      ∀ u, u ≠ (false,ringEndpoint i last) → u ≠ (true,i) →
        L (ringPolygon t u) < L (ringPolygon t (true,i)) := by
  classical
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro last
  let E := regularChordLevel n
  let sign : ℝ := if last then -1 else 1
  let L (t : ℝ) := regularChordForm i + (sign*t*E) • tangent i
  have level (t : ℝ) : L t (ringPolygon t (true,i)) = (1+t)*E := by
    simp only [ringPolygon,if_true, L,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add,
      smul_eq_mul,(regularChord_ends i).1,(regularChord_ends i).2,(tangent_ends size i).1,(tangent_ends size i).2,E]
    ring
  have endValue (t : ℝ) : L t (ringPolygon t (false,ringEndpoint i last)) = (1+t)*E := by
    cases last <;> simp [ringEndpoint,ringPolygon,L,sign,(regularChord_ends i).1,(regularChord_ends i).2,
      (tangent_ends size i).1,(tangent_ends size i).2,E] <;> ring
  have other (t : ℝ) (hp : 0 < t) : L t (ringPolygon t (false,ringEndpoint i (!last))) < (1+t)*E := by
    have pos := mul_pos hp (regularChordLevel_pos size)
    cases last <;> simp [ringEndpoint,ringPolygon,L,sign,(regularChord_ends i).1,(regularChord_ends i).2,
      (tangent_ends size i).1,(tangent_ends size i).2,E] <;> linarith
  have stable (u : Bool × ZMod n) (h : regularChordForm i (ringPolygon 0 u) < E) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), L t (ringPolygon t u) < (1+t)*E := by
    have pu : Continuous (fun t : ℝ => ringPolygon t u) := by unfold ringPolygon; split <;> fun_prop
    have left (t : ℝ) : L t (ringPolygon t u) =
        regularChordForm i (ringPolygon t u) + sign*t*E*tangent i (ringPolygon t u) := rfl
    have cont : ContinuousAt (fun t => L t (ringPolygon t u)) 0 := by
      simp only [left]
      fun_prop
    have right : ContinuousAt (fun t : ℝ => (1+t)*E) 0 := by fun_prop
    exact (cont.eventually_lt right (by simpa [L] using h)).filter_mono nhdsWithin_le_nhds
  have localBound (u : Bool × ZMod n) : ∀ᶠ t in 𝓝[>] (0:ℝ), u ≠ (false,ringEndpoint i last) →
      u ≠ (true,i) → L t (ringPolygon t u) < (1+t)*E := by
    by_cases one : u = (false,ringEndpoint i last)
    · exact Eventually.of_forall fun _ no => (no one).elim
    by_cases two : u = (true,i)
    · exact Eventually.of_forall fun _ _ no => (no two).elim
    have goal (h : ∀ᶠ t in 𝓝[>] (0:ℝ), L t (ringPolygon t u) < (1+t)*E) :=
      h.mono (fun _ v (_ : u ≠ (false,ringEndpoint i last)) (_ : u ≠ (true,i)) => v)
    apply goal
    by_cases endp : u = (false,ringEndpoint i (!last))
    · subst u
      filter_upwards [self_mem_nhdsWithin] with t hp using other t hp
    apply stable
    obtain ⟨s,j⟩ := u
    cases s with
    | false =>
      apply regularChord_strict size
      rintro (rfl|rfl) <;> cases last <;> simp_all [ringEndpoint]
    | true =>
      apply initial_middle size
      exact fun eq => two (Prod.ext rfl eq)
  filter_upwards [eventually_all.mpr localBound] with t all
  refine ⟨L t,(endValue t).trans (level t).symm,?_⟩
  intro u a b
  rw [level]
  exact all u a b

end PlanarWL.Article
