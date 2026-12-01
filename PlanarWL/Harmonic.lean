import PlanarWL.Refinement
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-! Transporte del paseo simple y del primer impacto en la clase de cada
columna. Se trabaja con entradas reales de matrices, para cualquier tamaño. -/

namespace PlanarWL

open Matrix Filter
open scoped Topology

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

def Agrees {K : Type*} (G : Graph V) (H : Graph W) (A : Matrix V V K) (B : Matrix W W K) : Prop :=
  ∀ ⦃x y u v⦄, profile G x y = profile H u v → A x y = B u v

/-- Una matriz constante en los colores de origen tiene un único transporte
al candidato, incluidas las entradas de las relaciones no simétricas. -/
theorem existsUnique_transport {K : Type*} {A : Matrix V V K} (eqv : TwoEquivalent G H)
    (constant : Agrees G G A A) : ∃! B : Matrix W W K, Agrees G H A B := by
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  let B : Matrix W W K := fun i j => A (e.symm (i,j)).1 (e.symm (i,j)).2
  have back (i j : W) : profile G (e.symm (i,j)).1 (e.symm (i,j)).2 = profile H i j := by
    simpa using he (e.symm (i,j))
  refine ⟨B, ?_, ?_⟩
  · intro x y u v colors
    exact constant (colors.trans (back u v).symm)
  · intro C hC
    ext u v
    exact (hC (back u v)).symm

theorem Agrees.mul {K : Type*} [Semiring K] {A C : Matrix V V K} {B D : Matrix W W K}
    (h : Agrees G H A B) (k : Agrees G H C D) : Agrees G H (A * C) (B * D) := by
  intro x y u v eqv
  obtain ⟨e, he⟩ := match_witnesses eqv
  exact Fintype.sum_equiv e _ _ fun z => congrArg₂ (· * ·) (h (he z).1) (k (he z).2)

theorem Agrees.transpose {K : Type*} {A : Matrix V V K} {B : Matrix W W K}
    (h : Agrees G H A B) : Agrees G H Aᵀ Bᵀ := by
  intro x y u v eqv
  exact h (profile_reverse eqv)

theorem Agrees.pow {K : Type*} [Semiring K] [DecidableEq V] [DecidableEq W]
    {A : Matrix V V K} {B : Matrix W W K} (h : Agrees G H A B) (n : ℕ) :
    Agrees G H (A^n) (B^n) := by
  induction n with
  | zero =>
    intro x y u v eqv
    simp only [pow_zero, Matrix.one_apply, profile_diagonal eqv]
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Agrees.trace {K : Type*} [AddCommMonoid K] {A : Matrix V V K} {B : Matrix W W K}
    (h : Agrees G H A B) (eqv : TwoEquivalent G H) : A.trace = B.trace := by
  classical
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  by_cases hv : Nonempty V
  · obtain ⟨a⟩ := hv
    obtain ⟨k,hk⟩ := match_witnesses (he (a,a))
    exact Fintype.sum_equiv k _ _ fun z => h (profile_right_endpoint (hk z).1)
  · haveI : IsEmpty V := not_nonempty_iff.mp hv
    haveI : IsEmpty W := ⟨fun w => isEmptyElim (e.symm (w,w)).1⟩
    simp [Matrix.trace]

theorem Agrees.extendGram {P A : Matrix V V ℝ} {Q B : Matrix W W ℝ}
    (weights : Agrees G H A B) (gram : Agrees G H P Q) :
    Agrees G H (A * P * Aᵀ) (B * Q * Bᵀ) := (weights.mul gram).mul weights.transpose

noncomputable def indicator (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  classical
  by_cases hp : p <;> simp [indicator, hp]

noncomputable def valency (G : Graph V) (x : V) : ℝ := ∑ y, indicator (G.graph.Adj x y)

private theorem adjacency_agrees {a b : V} {c d : W} (h : profile G a b = profile H c d) :
    G.graph.Adj a b ↔ H.graph.Adj c d := adj_of_atom (profile_atom h)

theorem valency_agrees {a b : V} {c d : W} (h : profile G a b = profile H c d) :
    valency G a = valency H c := by
  obtain ⟨e, he⟩ := match_witnesses h
  exact Fintype.sum_equiv e _ _ fun z => congrArg indicator (propext (adjacency_agrees (he z).1))

/-- Un aislado permanece en su lugar. -/
noncomputable def transition (G : Graph V) : Matrix V V ℝ := by
  classical
  exact fun x y => if valency G x = 0 then indicator (x = y)
    else indicator (G.graph.Adj x y) / valency G x

theorem transition_agrees (G : Graph V) (H : Graph W) :
    Agrees G H (transition G) (transition H) := by
  intro x y u v h
  simp only [transition, valency_agrees h, profile_diagonal h, adjacency_agrees h]

structure Stochastic (T : Matrix V V ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ T x y
  rows : ∀ x, ∑ y, T x y = 1

theorem transition_stochastic (G : Graph V) : Stochastic (transition G) := by
  classical
  constructor
  · intro x y
    have hd : 0 ≤ valency G x := Finset.sum_nonneg fun _ _ => indicator_nonneg _
    unfold transition
    split
    · exact indicator_nonneg _
    · exact div_nonneg (indicator_nonneg _) hd
  · intro x
    by_cases h : valency G x = 0
    · simp [transition, h, indicator]
    · simp only [transition, if_neg h, ← Finset.sum_div]
      exact div_self h

/-- En la columna `u`, el paseo se detiene al tocar `stop x u`. El valor
de frontera es uno en `u`. Las columnas fuera de `S` valen cero. -/
noncomputable def hit (T : Matrix V V ℝ) (S : V → Prop) (stop : V → V → Prop) :
    ℕ → Matrix V V ℝ
  | 0 => fun x u => indicator (S u ∧ x = u)
  | n+1 => by
    classical
    exact fun x u => if S u ∧ ¬ stop x u then (T * hit T S stop n) x u
      else indicator (S u ∧ x = u)

theorem hit_recurrence (T : Matrix V V ℝ) (S : V → Prop) (stop : V → V → Prop)
    (refl : ∀ u, S u → stop u u) (n : ℕ) (x u : V) :
    hit T S stop (n+1) x u = indicator (S u ∧ x = u) +
      indicator (S u ∧ ¬ stop x u) * (T * hit T S stop n) x u := by
  classical
  by_cases go : S u ∧ ¬ stop x u
  · have ne : x ≠ u := by rintro rfl; exact go.2 (refl _ go.1)
    simp [hit, indicator, go, ne]
  · simp [hit, indicator, go]

theorem hit_agrees {T : Matrix V V ℝ} {T' : Matrix W W ℝ}
    {S : V → Prop} {S' : W → Prop} {E : V → V → Prop} {E' : W → W → Prop}
    (trans : Agrees G H T T') (target : Agrees G H (fun _ u => S u) (fun _ v => S' v))
    (stop : Agrees G H E E') (n : ℕ) : Agrees G H (hit T S E n) (hit T' S' E' n) := by
  induction n with
  | zero =>
    intro x y u v h
    have ht : S y = S' v := target h
    simp only [hit, ht, profile_diagonal h]
  | succ n ih =>
    intro x y u v h
    have ht : S y = S' v := target h
    have hs : E x y = E' u v := stop h
    by_cases go : S y ∧ ¬ E x y
    · have go' : S' v ∧ ¬ E' u v := (ht ▸ hs ▸ go)
      simpa only [hit, if_pos go, if_pos go'] using (trans.mul ih) h
    · have go' : ¬ (S' v ∧ ¬ E' u v) := (ht ▸ hs ▸ go)
      simp only [hit, if_neg go, if_neg go', ht, profile_diagonal h]

theorem hit_bounds {T : Matrix V V ℝ} (st : Stochastic T) (S : V → Prop) (E : V → V → Prop)
    (n : ℕ) (x u : V) : 0 ≤ hit T S E n x u ∧ hit T S E n x u ≤ 1 := by
  classical
  induction n generalizing x with
  | zero => by_cases h : S u ∧ x = u <;> simp [hit, indicator, h]
  | succ n ih =>
    by_cases go : S u ∧ ¬ E x u
    · simp only [hit, if_pos go, Matrix.mul_apply]
      constructor
      · exact Finset.sum_nonneg fun z _ => mul_nonneg (st.nonneg x z) (ih z).1
      · rw [← st.rows x]
        exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (st.nonneg x z) (ih z).2
    · simp only [hit, if_neg go]
      by_cases h : S u ∧ x = u <;> simp only [indicator, if_pos, if_neg, h] <;> norm_num

theorem hit_monotone {T : Matrix V V ℝ} (st : Stochastic T) (S : V → Prop) (E : V → V → Prop)
    (refl : ∀ u, S u → E u u) (x u : V) : Monotone (fun n => hit T S E n x u) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases go : S u ∧ ¬ E x u
    · have ne : x ≠ u := by rintro rfl; exact go.2 (refl _ go.1)
      simpa [hit, indicator, ne, go] using (hit_bounds st S E 1 x u).1
    · simp [hit, go]
  | succ n ih =>
    by_cases go : S u ∧ ¬ E x u
    · simp only [hit, if_pos go, Matrix.mul_apply]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (st.nonneg x z)
    · simp [hit, go]

noncomputable def hitLimit (T : Matrix V V ℝ) (S : V → Prop) (E : V → V → Prop) : Matrix V V ℝ :=
  fun x u => ⨆ n, hit T S E n x u

theorem tendsto_hit {T : Matrix V V ℝ} (st : Stochastic T) (S : V → Prop) (E : V → V → Prop)
    (refl : ∀ u, S u → E u u) (x u : V) :
    Tendsto (fun n => hit T S E n x u) atTop (𝓝 (hitLimit T S E x u)) :=
  tendsto_atTop_ciSup (hit_monotone st S E refl x u)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hit_bounds st S E n x u).2⟩

theorem hitLimit_agrees {T : Matrix V V ℝ} {T' : Matrix W W ℝ}
    {S : V → Prop} {S' : W → Prop} {E : V → V → Prop} {E' : W → W → Prop}
    (trans : Agrees G H T T') (target : Agrees G H (fun _ u => S u) (fun _ v => S' v))
    (stop : Agrees G H E E') : Agrees G H (hitLimit T S E) (hitLimit T' S' E') := by
  intro x y u v h
  exact congrArg iSup (funext fun n => hit_agrees trans target stop n h)

end PlanarWL
