import PlanarWL.FaryWoodCones

/-! El orden circular en el vértice contraído prescribe dos bloques
entre los vecinos comunes. La expansión funciona cualquiera que sea
el bloque que ocupa el ángulo menor que media vuelta. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)

variable {X : Type*}

/-- Para tres rayos distintos en posición general, `x` está en el arco
abierto antihorario desde `a` hasta `b`. Si el giro excede media vuelta,
ese arco es el exterior del sector convexo. -/
def InCounterclockwiseArc (s a b x : Plane) : Prop :=
  0 < orient s a b ↔ InOpenSector s a b x

/-- Entre los extremos comunes `u,v`, el bloque del segundo vértice
aparece primero en sentido antihorario y el del primero en el arco opuesto. -/
def RotationBlocks (G : SimpleGraph (X ⊕ Bool)) (p : Option X → Plane) (u v : X) : Prop :=
  ∀ i, i ≠ u → i ≠ v →
    let arc := InCounterclockwiseArc (p none) (p (some u)) (p (some v)) (p (some i))
    (G.Adj (.inr false) (.inl i) → ¬arc) ∧ (G.Adj (.inr true) (.inl i) → arc)

private def swap (i : X ⊕ Bool) : X ⊕ Bool :=
  match i with
  | .inl x => .inl x
  | .inr b => .inr (!b)

private theorem swap_twice (i : X ⊕ Bool) : swap (swap i) = i := by
  rcases i with x|(_|_) <;> rfl

private theorem collapse_swap (i : X ⊕ Bool) : collapse (swap i) = collapse i := by
  rcases i with x|(_|_) <;> rfl

private theorem contract_swap (G : SimpleGraph (X ⊕ Bool)) : contractGraph (G.comap swap) = contractGraph G := by
  ext a b
  constructor
  · rintro ⟨diff,i,j,e,hi,hj⟩
    exact ⟨diff,swap i,swap j,e,(collapse_swap i).trans hi,(collapse_swap j).trans hj⟩
  · rintro ⟨diff,i,j,e,hi,hj⟩
    exact ⟨diff,swap i,swap j,by simpa only [SimpleGraph.comap_adj,swap_twice] using e,
      (collapse_swap i).trans hi,(collapse_swap j).trans hj⟩

private theorem cones_of_rotation {G : SimpleGraph (X ⊕ Bool)} {p : Option X → Plane} {u v : X}
    (gp : GeneralPosition p) (uv : u ≠ v) (order : RotationBlocks G p u v) :
    (0 < orient (p none) (p (some u)) (p (some v)) ∧ ConeBlocks G p u v) ∨
    (orient (p none) (p (some u)) (p (some v)) < 0 ∧ ConeBlocks (G.comap swap) p u v) := by
  let s := p none
  let a := p (some u)
  let b := p (some v)
  have det : orient s a b ≠ 0 := gp none (some u) (some v) (by simp) (by simp) (by simpa using uv)
  obtain ⟨e,_,ea,eb,sector⟩ := sector_chart det
  have notA : ¬InOpenSector s a b a := by rw [sector,ea]; simp
  have notB : ¬InOpenSector s a b b := by rw [sector,eb]; simp
  let closed (i : X) := ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ p (some i)-s = r • (a-s) + t • (b-s)
  have closedA : closed u := ⟨1,0,by norm_num,by norm_num,by simp [a]⟩
  have closedB : closed v := ⟨0,1,by norm_num,by norm_num,by simp [b]⟩
  have extend {i} : InOpenSector s a b (p (some i)) → closed i :=
    fun ⟨r,t,hr,ht,eq⟩ => ⟨r,t,hr.le,ht.le,eq⟩
  have compose (H : SimpleGraph (X ⊕ Bool))
      (left : ∀ i, i≠u → i≠v → H.Adj (.inr false) (.inl i) → ¬InOpenSector s a b (p (some i)))
      (right : ∀ i, i≠u → i≠v → H.Adj (.inr true) (.inl i) → InOpenSector s a b (p (some i))) :
      ConeBlocks H p u v := by
    constructor
    · intro i adj
      by_cases iu : i=u
      · subst i; exact notA
      by_cases iv : i=v
      · subst i; exact notB
      exact left i iu iv adj
    · intro i adj
      by_cases iu : i=u
      · subst i; exact closedA
      by_cases iv : i=v
      · subst i; exact closedB
      exact extend (right i iu iv adj)
  by_cases positive : 0 < orient s a b
  · exact Or.inl ⟨positive,compose G (fun i iu iv h inside => (order i iu iv).1 h (iff_of_true positive inside))
      (fun i iu iv h => ((order i iu iv).2 h).mp positive)⟩
  · refine Or.inr ⟨lt_of_le_of_ne (le_of_not_gt positive) det,?_⟩
    exact compose _ (fun i iu iv h inside => positive (((order i iu iv).2 h).mpr inside))
      (fun i iu iv h => Classical.byContradiction (fun out => (order i iu iv).1 h (iff_of_false positive out)))

/-- Expansión en cualquier entorno del vértice contraído, a partir de
los dos bloques en su orden circular. Los dos triángulos nuevos quedan
a lados opuestos y las ternas que antes eran distintas conservan su giro. -/
theorem expand_from_rotation [Finite X] (G : SimpleGraph (X ⊕ Bool)) (p : Option X → Plane)
    (old : Drawing (contractGraph G) p) (gp : GeneralPosition p) {u v : X} (uv : u ≠ v)
    (order : RotationBlocks G p u v) {U : Set Plane} (near : U ∈ 𝓝 (p none)) :
    ∃ q : X ⊕ Bool → Plane, Drawing G q ∧ GeneralPosition q ∧
      (∀ i, q (.inl i)=p (some i)) ∧ q (.inr false) ∈ U ∧ q (.inr true) ∈ U ∧ PreservesTurns p q ∧
      orient (q (.inr false)) (q (.inr true)) (q (.inl u)) < 0 ∧
      0 < orient (q (.inr false)) (q (.inr true)) (q (.inl v)) := by
  rcases cones_of_rotation gp uv order with ⟨pos,blocks⟩|⟨neg,blocks⟩
  · obtain ⟨q,draw,gen,fixed,left,right,turn,opposite,side⟩ := expand_in_cones p old gp uv blocks near
    have hu := (mul_neg_iff.mp side).resolve_left (fun h => (not_lt_of_ge pos.le) h.2)
    have hv := (mul_neg_iff.mp opposite).resolve_left (fun h => (not_lt_of_ge hu.1.le) h.1)
    exact ⟨q,draw,gen,fixed,left,right,turn,hu.1,hv.2⟩
  obtain ⟨q,draw,gen,fixed,left,right,turn,opposite,side⟩ :=
    expand_in_cones p (contract_swap G ▸ old) gp uv blocks near
  have hu := (mul_neg_iff.mp side).resolve_right (fun h => (not_lt_of_ge neg.le) h.2)
  have hv := (mul_neg_iff.mp opposite).resolve_right (fun h => (not_lt_of_ge hu.1.le) h.1)
  have inj : Function.Injective (@swap X) := Function.LeftInverse.injective swap_twice
  have edges {i j} (h : G.Adj i j) : (G.comap swap).Adj (swap i) (swap j) := by
    simpa only [SimpleGraph.comap_adj,swap_twice] using h
  refine ⟨q ∘ swap,restrict_drawing (G := G) ⟨swap,inj⟩ edges draw,
    fun i j k ij ik jk => gen _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk),
    fixed,right,left,?_,?_⟩
  · intro i j k ij ik jk
    simpa only [collapse_swap,Function.comp_apply] using
      turn (swap i) (swap j) (swap k) (by simpa only [collapse_swap] using ij)
        (by simpa only [collapse_swap] using ik) (by simpa only [collapse_swap] using jk)
  · change orient (q (.inr true)) (q (.inr false)) (q (.inl u)) < 0 ∧
      0 < orient (q (.inr true)) (q (.inr false)) (q (.inl v))
    rw [orient_swap (q (.inr false)) (q (.inr true)) (q (.inl u)),
      orient_swap (q (.inr false)) (q (.inr true)) (q (.inl v))]
    exact ⟨neg_neg_of_pos hu.1,neg_pos.mpr hv.2⟩

end PlanarWL.Tutte.Fary.Wood
