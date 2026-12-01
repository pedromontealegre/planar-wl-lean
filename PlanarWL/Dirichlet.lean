import PlanarWL.Harmonic
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Topology.Algebra.Ring.Real

/-! Soporte y normalización de la medida de primer impacto para una frontera fija. -/

namespace PlanarWL

open Matrix Filter
open scoped Topology

variable {V : Type*} [Fintype V]

private theorem transition_pos {G : Graph V} {x y : V} (h : G.graph.Adj x y) :
    0 < transition G x y := by
  classical
  have hy : indicator (G.graph.Adj x y) = 1 := by simp [indicator, h]
  have hd : 0 < valency G x := Finset.sum_pos' (fun _ _ => by apply indicator_nonneg)
    ⟨y, Finset.mem_univ _, by rw [hy]; exact zero_lt_one⟩
  simp [transition, hd.ne', hy, hd]

theorem transition_step {G : Graph V} {x y : V} (h : 0 < transition G x y) :
    x = y ∨ G.graph.Adj x y := by
  classical
  by_contra! bad
  by_cases hzero : valency G x = 0 <;> simp [transition, hzero, indicator, bad.1, bad.2] at h

/-- Un camino hasta `u` que evita la frontera hasta su último vértice. -/
inductive HitWalk (K : SimpleGraph V) (F : V → Prop) (u : V) : V → Prop
  | finish : F u → HitWalk K F u u
  | step {x y} : ¬ F x → K.Adj x y → HitWalk K F u y → HitWalk K F u x

omit [Fintype V] in
theorem HitWalk.target_mem {K : SimpleGraph V} {F : V → Prop} {x u : V}
    (path : HitWalk K F u x) : F u := by
  induction path with
  | finish hu => exact hu
  | step _ _ _ ih => exact ih

theorem hitLimit_pos_iff (G : Graph V) (F : V → Prop) (x u : V) :
    0 < hitLimit (transition G) F (fun v _ => F v) x u ↔ HitWalk G.graph F u x := by
  classical
  let T := transition G
  let E := fun v (_ : V) => F v
  have st : Stochastic T := transition_stochastic G
  have iffFinite : 0 < hitLimit T F E x u ↔ ∃ n, 0 < hit T F E n x u := by
    constructor
    · intro h
      by_contra! hn
      exact (not_le_of_gt h) (ciSup_le hn)
    · rintro ⟨n,hn⟩
      exact hn.trans_le (le_ciSup (f := fun j => hit T F E j x u)
        ⟨1, by rintro _ ⟨j,rfl⟩; exact (hit_bounds st F E j x u).2⟩ n)
  rw [show hitLimit (transition G) F (fun v _ => F v) x u = hitLimit T F E x u from rfl, iffFinite]
  clear iffFinite
  have base {y} (h : 0 < indicator (F u ∧ y = u)) : HitWalk G.graph F u y := by
    by_cases he : F u ∧ y = u
    · exact he.2.symm ▸ HitWalk.finish he.1
    · simp [indicator, he] at h
  constructor
  · rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero => exact base hn
    | succ n ih =>
      by_cases go : F u ∧ ¬ F x
      · have total : 0 < ∑ y, T x y * hit T F E n y u := by
          simpa only [hit, E, if_pos go, Matrix.mul_apply] using hn
        obtain ⟨y,hy⟩ : ∃ y, 0 < T x y * hit T F E n y u := by
          by_contra none
          exact (not_le_of_gt total) (Finset.sum_nonpos fun z _ =>
            le_of_not_gt fun hz => none ⟨z,hz⟩)
        obtain ⟨ht,hh⟩ := (mul_pos_iff.mp hy).resolve_right (fun neg => (not_lt_of_ge (st.nonneg x y)) neg.1)
        rcases transition_step ht with rfl | adj
        · exact ih _ hh
        · exact HitWalk.step go.2 adj (ih _ hh)
      · exact base (by simpa only [hit, E, if_neg go] using hn)
  · intro path
    induction path with
    | finish hu => exact ⟨0, by simp [hit, indicator, hu]⟩
    | @step x y outside adj tail ih =>
      obtain ⟨n,hn⟩ := ih
      have go : F u ∧ ¬ F x := ⟨tail.target_mem,outside⟩
      refine ⟨n+1, ?_⟩
      simp only [hit, E, if_pos go, Matrix.mul_apply]
      exact Finset.sum_pos' (fun z _ => mul_nonneg (st.nonneg x z) (hit_bounds st F E n z u).1)
        ⟨y, Finset.mem_univ _, mul_pos (transition_pos adj) hn⟩

omit [Fintype V] in
/-- Una columna tiene soporte positivo desde el exterior precisamente en
los contactos de la componente de partida con la frontera. -/
theorem hitWalk_iff_contact {K : SimpleGraph V} {F : V → Prop} {x u : V} (hx : ¬ F x) :
    HitWalk K F u x ↔ F u ∧ ∃ y : {v // ¬ F v},
      (K.induce {v | ¬ F v}).Reachable ⟨x,hx⟩ y ∧ K.Adj y u := by
  constructor
  · intro path
    induction path with
    | finish h => exact (hx h).elim
    | @step x y outside adj tail ih =>
      by_cases hy : F y
      · have eq : y = u := by cases tail with
                               | finish => rfl
                               | step no _ _ => exact (no hy).elim
        exact ⟨eq ▸ hy, ⟨x,outside⟩, .refl _, eq ▸ adj⟩
      · obtain ⟨hu,v,reach,edge⟩ := ih hy
        have edge' : (K.induce {v | ¬ F v}).Adj ⟨x,outside⟩ ⟨y,hy⟩ := adj
        exact ⟨hu,v,edge'.reachable.trans reach,edge⟩
  · rintro ⟨hu,y,reach,edge⟩
    let D := K.induce {v | ¬ F v}
    have start : HitWalk K F u y := .step y.property edge (.finish hu)
    have propagate (j : {v // ¬ F v}) (path : Relation.ReflTransGen D.Adj y j) : HitWalk K F u j := by
      induction path with
      | refl => exact start
      | @tail _ c _ adj ih => exact .step c.property (K.symm adj) ih
    exact propagate _ ((D.reachable_iff_reflTransGen _ _).mp reach.symm)

theorem hitLimit_boundary_value (G : Graph V) (F : V → Prop) (x u : V) (h : F x ∨ ¬ F u) :
    hitLimit (transition G) F (fun v _ => F v) x u = indicator (F u ∧ x = u) := by
  classical
  have stop : ¬ (F u ∧ ¬ F x) := by tauto
  have every (n : ℕ) : hit (transition G) F (fun v _ => F v) n x u = indicator (F u ∧ x = u) := by
    cases n <;> simp only [hit, if_neg stop]
  simp only [hitLimit, every, ciSup_const]

theorem harmonic_value (G : Graph V) (F : V → Prop) (x u : V) (hx : ¬ F x) :
    hitLimit (transition G) F (fun v _ => F v) x u =
      ∑ y, transition G x y * hitLimit (transition G) F (fun v _ => F v) y u := by
  classical
  by_cases hu : F u
  · let T := transition G
    let E := fun v (_ : V) => F v
    have lim (y) := tendsto_hit (transition_stochastic G) F E (fun _ => id) y u
    have mean : Tendsto (fun n : ℕ => ∑ y, T x y * hit T F E n y u)
        atTop (𝓝 (∑ y, T x y * hitLimit T F E y u)) :=
      tendsto_finset_sum _ fun y _ => tendsto_const_nhds.mul (lim y)
    have go : F u ∧ ¬ F x := ⟨hu,hx⟩
    apply tendsto_nhds_unique ((lim x).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, hit, E, if_pos go, Matrix.mul_apply] using mean
  · simp [hitLimit_boundary_value G F _ _ (Or.inr hu), hu, indicator]

private theorem maximum_principle (G : Graph V) (F : V → Prop)
    (reaches : ∀ x, ∃ u, F u ∧ G.graph.Reachable x u) (f : V → ℝ) (b : ℝ)
    (boundary : ∀ x, F x → f x ≤ b)
    (mean : ∀ x, ¬ F x → f x = ∑ y, transition G x y * f y) (x : V) : f x ≤ b := by
  classical
  obtain ⟨m,_,maximum⟩ := Finset.univ.exists_max_image f ⟨x, Finset.mem_univ _⟩
  have upper (v : V) := maximum v (Finset.mem_univ _)
  apply (upper x).trans
  by_contra! large
  have step (i j : V) (adj : G.graph.Adj i j) (hi : f i = f m) : f j = f m := by
    by_contra ne
    have low := lt_of_le_of_ne (upper j) ne
    have outside : ¬ F i := fun fi => (not_le_of_gt large) (hi ▸ boundary i fi)
    have strict : (∑ y, transition G i y * f y) < ∑ y, transition G i y * f m :=
      Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (upper y)
        ((transition_stochastic G).nonneg i y))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left low (transition_pos adj)⟩
    rw [← mean i outside, ← Finset.sum_mul, (transition_stochastic G).rows, one_mul, hi] at strict
    exact strict.false
  obtain ⟨u,fu,path⟩ := reaches m
  have propagate (j) (reach : Relation.ReflTransGen G.graph.Adj m j) : f j = f m := by
    induction reach with
    | refl => rfl
    | tail _ adj ih => exact step _ _ adj ih
  have eq := propagate _ ((G.graph.reachable_iff_reflTransGen _ _).mp path)
  exact (not_le_of_gt large) (eq ▸ boundary u fu)

/-- Si la frontera corta toda componente, sus pesos suman uno en cada vértice. -/
theorem hitLimit_row_sum (G : Graph V) (F : V → Prop)
    (reaches : ∀ x, ∃ u, F u ∧ G.graph.Reachable x u) (x : V) :
    ∑ u, hitLimit (transition G) F (fun v _ => F v) x u = 1 := by
  classical
  let mass := fun v => ∑ u, hitLimit (transition G) F (fun y _ => F y) v u
  have boundary (v) (hv : F v) : mass v = 1 := by
    unfold mass
    simp_rw [hitLimit_boundary_value G F v _ (Or.inl hv)]
    rw [Finset.sum_eq_single v]
    · simp [indicator, hv]
    · intro b _ h; simp [indicator, Ne.symm h]
    · simp
  have mean (v) (hv : ¬ F v) : mass v = ∑ y, transition G v y * mass y := by
    change (∑ u, hitLimit _ _ _ v u) = _
    simp_rw [harmonic_value G F v _ hv]
    rw [Finset.sum_comm]
    simp only [mass, Finset.mul_sum]
  apply le_antisymm (maximum_principle G F reaches mass 1 (fun v hv => (boundary v hv).le) mean x)
  have lower := maximum_principle G F reaches (fun v => -mass v) (-1)
    (fun v hv => by simp [boundary v hv])
    (fun v hv => by simpa only [mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg (mean v hv)) x
  exact neg_le_neg_iff.mp lower

/-- La columna de la recurrencia simultánea usa la clase de su destino.
El conjunto de todos los vértices marcados puede ser mayor que esa clase. -/
theorem hitLimit_class_column (T : Matrix V V ℝ) (S F : V → Prop) (E : V → V → Prop)
    {u : V} (marked : S u) (onClass : F u) (column : ∀ v, E v u ↔ F v) (x : V) :
    hitLimit T S E x u = hitLimit T F (fun v _ => F v) x u := by
  classical
  apply congrArg iSup
  funext n
  induction n generalizing x with
  | zero => simp only [hit, marked, onClass, true_and]
  | succ n ih =>
    simp only [hit, marked, onClass, column, true_and]
    split
    · exact Finset.sum_congr rfl fun v _ => congrArg (_ * ·) (ih v)
    · rfl

theorem hitLimit_nonneg {T : Matrix V V ℝ} (st : Stochastic T)
    (S : V → Prop) (E : V → V → Prop) (x u : V) : 0 ≤ hitLimit T S E x u := by
  apply (hit_bounds st S E 0 x u).1.trans
  exact le_ciSup (show BddAbove (Set.range fun n => hit T S E n x u) from
    ⟨1, by rintro _ ⟨n,rfl⟩; exact (hit_bounds st S E n x u).2⟩) 0

/-- Dos extensiones armónicas que coinciden en una frontera que corta todas
las componentes coinciden en todo el grafo (principio del máximo y del mínimo). -/
theorem harmonic_unique (G : Graph V) (F : V → Prop)
    (reaches : ∀ x, ∃ u, F u ∧ G.graph.Reachable x u) {f g : V → ℝ}
    (boundary : ∀ x, F x → f x = g x)
    (meanF : ∀ x, ¬ F x → f x = ∑ y, transition G x y * f y)
    (meanG : ∀ x, ¬ F x → g x = ∑ y, transition G x y * g y) : f = g := by
  classical
  have compare {p q : V → ℝ} (onF : ∀ x, F x → p x = q x)
      (hp : ∀ x, ¬ F x → p x = ∑ y, transition G x y * p y)
      (hq : ∀ x, ¬ F x → q x = ∑ y, transition G x y * q y) (x : V) :
      p x ≤ q x := by
    apply sub_nonpos.mp
    apply maximum_principle G F reaches (fun v => p v - q v) 0
    · intro v hv
      simp [onF v hv]
    · intro v hv
      simpa only [mul_sub, Finset.sum_sub_distrib] using congrArg₂ (· - ·) (hp v hv) (hq v hv)
  exact funext fun x => le_antisymm (compare boundary meanF meanG x)
    (compare (fun v hv => (boundary v hv).symm) meanG meanF x)

/-- Ecuación de Dirichlet en el complemento de la frontera, en la notación del artículo. -/
noncomputable def dirichletBlock (G : Graph V) (F : V → Prop) :
    Matrix {v // ¬ F v} {v // ¬ F v} ℝ := by
  classical
  exact 1 - (transition G).submatrix Subtype.val Subtype.val

private theorem dirichletBlock_equation (G : Graph V) (F : V → Prop) [DecidablePred F]
    {u : V} (hu : F u) (f : V → ℝ) (onF : ∀ y, F y → f y = indicator (y = u)) :
    (dirichletBlock G F *ᵥ fun y => f y.val) = (fun x => transition G x.val u) ↔
      ∀ x, ¬ F x → f x = ∑ y, transition G x y * f y := by
  classical
  have splitRow (x : V) : (∑ y, transition G x y * f y) =
      (∑ y : {v // ¬ F v}, transition G x y * f y) + transition G x u := by
    rw [← Fintype.sum_subtype_add_sum_subtype F (fun y => transition G x y * f y), add_comm]
    congr 1
    rw [Finset.sum_eq_single (⟨u,hu⟩ : {v // F v})]
    · simp [onF u hu, indicator]
    · intro y _ ne
      simp [onF y y.property, indicator, show y.val ≠ u from fun h => ne (Subtype.ext h)]
    · simp
  rw [dirichletBlock, Matrix.sub_mulVec, Matrix.one_mulVec, funext_iff]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  constructor
  · intro h x hx
    rw [splitRow]
    linarith [h ⟨x,hx⟩]
  · intro h x
    have eq := h x.val x.property
    rw [splitRow] at eq
    linarith

/-- §3. La columna límite restringida a U es la única solución de
`(I_U - T_UU) h = T_Uu` para la clase de u. Vale también si U es vacío. -/
theorem hitLimit_unique_dirichletBlock (G : Graph V) (S F : V → Prop) [DecidablePred F]
    (E : V → V → Prop) {u : V} (marked : S u) (hu : F u) (column : ∀ v, E v u ↔ F v)
    (reaches : ∀ x, ∃ v, F v ∧ G.graph.Reachable x v) :
    let h : {v // ¬ F v} → ℝ := fun x => hitLimit (transition G) S E x.val u
    dirichletBlock G F *ᵥ h = (fun x => transition G x.val u) ∧
      ∀ k, dirichletBlock G F *ᵥ k = (fun x => transition G x.val u) → k = h := by
  classical
  let f := fun y => hitLimit (transition G) F (fun v _ => F v) y u
  have onF (y : V) (hy : F y) : f y = indicator (y = u) := by
    simpa [f, hu] using hitLimit_boundary_value G F y u (Or.inl hy)
  have mean := fun y hy => harmonic_value G F y u hy
  dsimp only
  simp_rw [hitLimit_class_column _ S F E marked hu column]
  refine ⟨(dirichletBlock_equation G F hu f onF).mpr mean, ?_⟩
  intro k hk
  let g := fun y => if hy : F y then indicator (y = u) else k ⟨y,hy⟩
  have gb (y : V) (hy : F y) : g y = indicator (y = u) := by simp [g,hy]
  have restrict : (fun y : {v // ¬ F v} => g y.val) = k := by funext y; simp [g,y.property]
  have same := harmonic_unique G F reaches (fun y hy => (gb y hy).trans (onF y hy).symm)
    ((dirichletBlock_equation G F hu g gb).mp (restrict ▸ hk)) mean
  exact restrict.symm.trans (congrArg (fun a : V → ℝ => fun y : {v // ¬ F v} => a y.val) same)

end PlanarWL
