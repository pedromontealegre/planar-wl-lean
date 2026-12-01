import PlanarWL.TutteConvexCollar

/-! Ecuaciones de resortes en el prisma del §3. Cada vértice libre
puede elegir su propia fila de pesos dirigidos. Multiplicar toda una fila
por una constante positiva conserva el equilibrio. -/

namespace PlanarWL.Tutte

open PolygonSeparation (Plane)
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {n : ℕ} [NeZero n]

/-- Equilibrio de resortes con rigideces estrictamente positivas en cada arista. -/
def PositiveEquilibrium (J : SimpleGraph X) (p : X → ℝ × ℝ) (x : X) : Prop :=
  ∃ w : X → ℝ, (∀ y, J.Adj x y → 0 < w y) ∧ (∀ y, ¬J.Adj x y → w y = 0) ∧
    ∑ y, w y • (p y-p x) = 0

private def unitWeights (J : SimpleGraph X) (x y : X) : ℝ := if J.Adj x y then 1 else 0

private def force (p : X → Plane) (x : X) (w : X → ℝ) := ∑ y, w y • (p y - p x)

private def spike (x : X) (a : ℝ) (y : X) := if x=y then a else 0

private theorem force_spike (p : X → Plane) (x v : X) (a : ℝ) :
    force p x (spike v a) = a • (p v-p x) := by
  classical
  simp [force,spike,ite_smul]

private theorem force_add (p : X → Plane) (x : X) (f g : X → ℝ) :
    force p x (f+g) = force p x f + force p x g := by
  simp [force,add_smul,Finset.sum_add_distrib]

private theorem uniform_force (J : SimpleGraph X) (p : X → Plane) (x : X) :
    force p x (unitWeights J x) = (∑ y ∈ J.neighborFinset x, p y) - (J.degree x : ℝ) • p x := by
  classical
  rw [← J.card_neighborFinset_eq_degree,Nat.cast_smul_eq_nsmul ℝ]
  calc
    _ = ∑ y ∈ J.neighborFinset x, (p y - p x) := by
      simp only [force,unitWeights,J.neighborFinset_eq_filter,Finset.sum_filter,ite_smul,one_smul,zero_smul]
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const]

/-- Coordenadas de los vértices después de añadir la copia homotética. -/
def collarPlacement (p : X → Plane) (c : ZMod n ↪ X) : X ⊕ ZMod n → Plane :=
  Sum.elim p (outerCopy (rimCenter (p ∘ c)) ∘ p ∘ c)

private theorem force_collar (p : X → Plane) (c : ZMod n ↪ X) (x : X)
    (w : X → ℝ) (r : ZMod n → ℝ) :
    force (collarPlacement p c) (.inl x) (Sum.elim w r) =
      force p x w + ∑ i, r i • (outerCopy (rimCenter (p ∘ c)) (p (c i)) - p x) := by
  simp [force,Fintype.sum_sum_type,collarPlacement]

/-- Cada vértice del ciclo interior queda en equilibrio con sus vecinos
originales y su copia homotética, para cualquier posición de los demás vértices. -/
theorem collar_rim_positive_equilibrium (size : 3 ≤ n) (J : SimpleGraph X) (c : ZMod n ↪ X)
    (step : ∀ i, J.Adj (c i) (c (i+1))) (p : X → Plane) (strict : StrictConvexRim (p ∘ c))
    (i : ZMod n) : PositiveEquilibrium (collarGraph J (polygonGraph n) c) (collarPlacement p c) (.inl (c i)) := by
  classical
  let q := p ∘ c
  let x := c i
  let u := q (i-1) - q i
  let v := q (i+1) - q i
  obtain ⟨a,b,o,ha,hb,ho,_,triangle⟩ := strict.homothetic_weights size i
  change a • u + b • v + o • (outerCopy (rimCenter q) (p x)-p x) = 0 at triangle
  have span := (strict.center_coordinates size i).2
  obtain ⟨s,t,extra⟩ := span (-force p x (unitWeights J x))
  change -force p x (unitWeights J x) = s • u + t • v at extra
  let k := max 0 (max (-s/a) (-t/b)) + 1
  have big : max 0 (max (-s/a) (-t/b)) < k := lt_add_one _
  have hk : 0 < k := (le_max_left ..).trans_lt big
  have surplus {d f : ℝ} (pos : 0 < f) (le : -d/f ≤ max (-s/a) (-t/b)) :
      0 < d+k*f := by
    have h := (div_lt_iff₀ pos).mp ((le.trans (le_max_right ..)).trans_lt big)
    linarith
  have hs := surplus ha (le_max_left ..)
  have ht := surplus hb (le_max_right ..)
  let l := c (i-1)
  let r := c (i+1)
  have left : J.Adj x l := by simpa only [x,l,sub_add_cancel] using (step (i-1)).symm
  have right : J.Adj x r := step i
  let w := unitWeights J x + spike l (s+k*a) + spike r (t+k*b)
  refine ⟨Sum.elim w (spike i (k*o)),?_,?_,?_⟩
  · rintro (y|j) e
    · change J.Adj x y at e
      have nonneg (z : X) (d : ℝ) (hd : 0 < d) : 0 ≤ spike z d y := by
        by_cases h : z=y <;> simp [spike,h,hd.le]
      change 0 < (unitWeights J x y + spike l (s+k*a) y) + spike r (t+k*b) y
      have one : unitWeights J x y=1 := if_pos e
      linarith [nonneg l _ hs,nonneg r _ ht]
    · change c i = c j at e
      obtain rfl := c.injective e
      simpa [spike] using (mul_pos hk ho)
  · rintro (y|j) e
    · change ¬J.Adj x y at e
      have hl : l≠y := fun h => e (h ▸ left)
      have hr : r≠y := fun h => e (h ▸ right)
      change w y=0
      simp [w,unitWeights,spike,hl,hr,e]
    · change c i ≠ c j at e
      exact if_neg (fun h => e (congrArg c h))
  · change force (collarPlacement p c) (.inl x) (Sum.elim w (spike i (k*o))) = 0
    rw [force_collar]
    simp only [w,force_add,force_spike,spike,ite_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    change force p x (unitWeights J x) + (s+k*a) • u + (t+k*b) • v +
      (k*o) • (outerCopy (rimCenter q) (p x)-p x)=0
    have spoke : o • (outerCopy (rimCenter q) (p x)-p x) = -(a • u+b • v) :=
      eq_neg_of_add_eq_zero_right triangle
    rw [mul_smul k o,spoke,add_smul,add_smul,smul_neg,smul_add,←mul_smul,←mul_smul]
    rw [show force p x (unitWeights J x) = -(s • u+t • v) by rw [←extra,neg_neg]]
    abel

/-- Los vértices interiores conservan los resortes unitarios. En un vértice
del ciclo interior, se ajustan los dos pesos laterales y el del radio.
Tras dividir por el peso del radio los pesos de los demás vecinos pueden
hacerse tan pequeños como se desee. -/
theorem collar_positive_equilibrium (size : 3 ≤ n) (J : SimpleGraph X) (c : ZMod n ↪ X)
    (step : ∀ i, J.Adj (c i) (c (i+1))) (p : X → Plane) (strict : StrictConvexRim (p ∘ c))
    (mean : ∀ x ∉ Set.range c, (J.degree x : ℝ) • p x = ∑ y ∈ J.neighborFinset x, p y)
    (x : X) : PositiveEquilibrium (collarGraph J (polygonGraph n) c) (collarPlacement p c) (.inl x) := by
  classical
  by_cases boundary : x ∈ Set.range c
  · obtain ⟨i,rfl⟩ := boundary
    exact collar_rim_positive_equilibrium size J c step p strict i
  · let w := unitWeights J x
    refine ⟨Sum.elim w (fun _ => 0),?_,?_,?_⟩
    · rintro (y|i) e
      · change 0 < w y
        rw [show w y=1 from if_pos (show J.Adj x y from e)]
        exact zero_lt_one
      · exact (boundary ⟨i,(show x=c i from e).symm⟩).elim
    · rintro (y|i) e
      · exact if_neg (show ¬J.Adj x y from e)
      · rfl
    · change force (collarPlacement p c) (.inl x) (Sum.elim w (fun _ => 0))=0
      rw [force_collar,show w=unitWeights J x from rfl,uniform_force,←mean x boundary]
      simp

end
end PlanarWL.Tutte
