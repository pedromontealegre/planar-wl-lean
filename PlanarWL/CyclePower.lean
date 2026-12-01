import PlanarWL.CycleSelection

/-! Sección 4 del artículo. La matriz de pertenencia a un mismo ciclo
se calcula a partir de los colores, antes de elegir un ciclo particular. -/

namespace PlanarWL

variable {V : Type*} [Fintype V] {G : Graph V}

/-- La matriz D_S + B, con bucles de espera solamente en los vértices marcados. -/
noncomputable def cycleStep (G : Graph V) (mark r : StableColor → Prop) : Matrix V V ℕ := by
  classical
  exact fun x y => (if x = y ∧ mark (profile G y y) then 1 else 0) +
    (if r (profile G x y) then 1 else 0)

theorem cycleStep_agrees {W : Type*} [Fintype W] (G : Graph V) (H : Graph W) (mark r : StableColor → Prop) :
    Agrees G H (cycleStep G mark r) (cycleStep H mark r) := by
  classical
  intro x y z w eq
  simp only [cycleStep, profile_diagonal eq, profile_right_endpoint eq, eq]

private theorem cycleStep_extend {A : Matrix V V ℕ} [DecidableEq V] {x y z : V} {d : ℕ}
    (prior : 0 < (A ^ d) x y) (edge : 0 < A y z) : 0 < (A ^ (d+1)) x z := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,Finset.mem_univ _,Nat.mul_pos prior edge⟩

/-- En las columnas del ciclo, la positividad de la potencia |V| detecta
exactamente sus vértices. Una vuelta requiere a lo sumo n-1 pasos. -/
theorem cyclePower_class [DecidableEq V] {n : ℕ} [NeZero n] (c : ZMod n → V)
    (inj : Function.Injective c) (mark r : StableColor → Prop)
    (marked : ∀ j, mark (profile G (c j) (c j)))
    (vis : VisibleCycle G r (fun k : ℤ => c k)) (j : ZMod n) (x : V) :
    0 < (cycleStep G mark r ^ Fintype.card V) x (c j) ↔ x ∈ Set.range c := by
  classical
  let A := cycleStep G mark r
  have neighbors (k : ZMod n) (v : V) :
      r (profile G v (c k)) ↔ v = c (k-1) ∨ v = c (k+1) := by
    obtain ⟨i,rfl⟩ := ZMod.intCast_surjective k
    simpa using vis.neighbors i v
  have stays (d : ℕ) (k : ZMod n) (v : V) (hit : 0 < (A^d) v (c k)) : v ∈ Set.range c := by
    induction d generalizing k with
    | zero =>
      by_contra outside
      have ne : v ≠ c k := fun h => outside ⟨k,h.symm⟩
      simp [Matrix.one_apply,ne] at hit
    | succ d ih =>
      rw [pow_succ, Matrix.mul_apply] at hit
      obtain ⟨z,hz⟩ : ∃ z, 0 < (A^d) v z * A z (c k) := by
        by_contra! none
        exact (not_le_of_gt hit) (Finset.sum_nonpos fun z _ => none z)
      have prior : 0 < (A^d) v z := Nat.pos_of_ne_zero (fun h => by simp [h] at hz)
      have step : 0 < A z (c k) := Nat.pos_of_ne_zero (fun h => by simp [h] at hz)
      by_cases same : z = c k
      · exact ih k (same ▸ prior)
      have edge : r (profile G z (c k)) := by
        by_contra absent
        simp [A,cycleStep,same,absent] at step
      obtain h | h := (neighbors k z).mp edge <;> exact ih _ (h ▸ prior)
  refine ⟨stays _ j x, ?_⟩
  rintro ⟨k,rfl⟩
  have along (d : ℕ) : 0 < (A^d) (c k) (c (k+d)) := by
    induction d with
    | zero => simp [Matrix.one_apply]
    | succ d ih =>
      apply cycleStep_extend ih
      have edge := (neighbors (k+(d+1 : ℕ)) (c (k+d))).mpr (Or.inl (by push_cast; abel_nf))
      simp only [A,cycleStep,if_pos edge]
      omega
  let d := (j-k).val
  have target : k + (d : ZMod n) = j := by dsimp [d]; rw [ZMod.natCast_zmod_val]; abel
  have path := along d
  rw [target] at path
  have padded (t : ℕ) : 0 < (A^(d+t)) (c k) (c j) := by
    induction t with
    | zero => simpa using path
    | succ t ih =>
      apply cycleStep_extend ih
      simp [A,cycleStep,marked]
  have le : d ≤ Fintype.card V :=
    (ZMod.val_lt (j-k)).le.trans (by simpa only [ZMod.card] using Fintype.card_le_of_injective c inj)
  simpa only [Nat.add_sub_of_le le] using padded (Fintype.card V - d)

/-- Identificación apuntada en el tipo II. El soporte de la potencia da
la relación de parada de la sección 3 para la familia entera. -/
theorem typeII_liftsOrbits {W I : Type*} [Fintype W] [Fintype I] [Nonempty I] {H : Graph W}
    {n : ℕ} [NeZero n] (c : I → ZMod n → V) (size : 3 ≤ n)
    (inj : ∀ i, Function.Injective (c i)) (mark r : StableColor → Prop)
    (vis : ∀ i, VisibleCycle G r (fun k : ℤ => c i k))
    (con : ∀ i, (G.graph.induce (Set.range (c i))).Connected)
    (disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (union : ∀ v, v ∈ markedSet G mark ↔ ∃ i, v ∈ Set.range (c i))
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (drawing : ∀ i k, Drawing (G.graph.induce {v | v ∉ Set.range (c i) ∧ diskIndex G.graph (Set.range (c i)) v = k})
      (fun v => harmonicPolygon G (c i) v)) : LiftsOrbits G H := by
  classical
  let E := fun x y => 0 < (cycleStep G mark r ^ Fintype.card V) x y
  have stops : Agrees G G E E := by
    intro x y z w h
    exact congrArg (0 < ·) (((cycleStep_agrees G G mark r).pow _) h)
  have classes (i j v) : E v (c i j) ↔ v ∈ Set.range (c i) :=
    cyclePower_class (c i) (inj i) mark r (fun k => (union _).mpr ⟨i,k,rfl⟩) (vis i) j v
  rcases cycle_family_cases c size inj r vis con disjoint mark union E stops classes
    three exclude drawing with word | mirror | plane
  · exact orbits_of_drawn_word_cycle word
  · exact orbits_of_mirror_root mirror
  · exact orbits_of_plane_after_two plane

end PlanarWL
