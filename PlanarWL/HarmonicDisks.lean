import PlanarWL.RegularPolygon
import PlanarWL.Dirichlet

/-! El disco de un ciclo elegido dentro de una familia coherente. Una
columna de la recurrencia simultánea coincide con la del ciclo elegido,
incluso si otros ciclos de la familia tienen el mismo color diagonal. -/

namespace PlanarWL

variable {V : Type*} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

/-- La frontera elegida es la clase de cada uno de sus vértices en la
regla de parada coherente de la familia. -/
def CoherentCycleBoundary (G : Graph V) (c : ZMod n → V) : Prop :=
  ∃ (S : V → Prop) (E : V → V → Prop),
    Agrees G G (fun _ u => S u) (fun _ u => S u) ∧ Agrees G G E E ∧
    (∀ j, S (c j)) ∧ ∀ j x, E x (c j) ↔ x ∈ Set.range c

noncomputable def cycleHit (G : Graph V) (c : ZMod n → V) (x : V) (j : ZMod n) : ℝ :=
  hitLimit (transition G) (· ∈ Set.range c) (fun v _ => v ∈ Set.range c) x (c j)

omit [NeZero n] in
theorem cycleHit_by_letter {c : ZMod n → V} (boundary : CoherentCycleBoundary G c) :
    ∃ weight : StableColor → ℝ, ∀ x j, weight (profile G x (c j)) = cycleHit G c x j := by
  classical
  obtain ⟨S,E,marked,stops,on,classes⟩ := boundary
  let A := hitLimit (transition G) S E
  have constant : Agrees G G A A := hitLimit_agrees (transition_agrees G G) marked stops
  let color (xy : V × V) := profile G xy.1 xy.2
  let entry (xy : V × V) := A xy.1 xy.2
  have factors : entry.FactorsThrough color := fun _ _ h => constant h
  refine ⟨Function.extend color entry (fun _ => 0),fun x j => ?_⟩
  refine (factors.extend_apply _ (x,c j)).trans ?_
  exact hitLimit_class_column _ S (· ∈ Set.range c) E (on j) ⟨j,rfl⟩ (classes j) x

noncomputable def harmonicPolygon (G : Graph V) (c : ZMod n → V) (x : V) : ℝ × ℝ :=
  polygonMean (cycleHit G c x)

/-- En un disco los puntos del dibujo distinguen vértices. Entre discos
los distinguen los soportes del primer impacto y una marca de la letra cero, que
puede ser constante. Estas dos propiedades bastan para identificar el
grafo frente a un candidato arbitrario y prescribir un vértice. -/
theorem drawn_cycle_of_harmonic_disks {K : Type*} (c : ZMod n → V) (size : 3 ≤ n)
    (r : StableColor → Prop) (visible : VisibleCycle G r (fun i : ℤ => c i))
    (boundary : CoherentCycleBoundary G c) (region : V → ℕ) (flag : StableColor → K)
    (drawing : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range (fun i : ℤ => c i) ∧ region x = k})
      (fun v => harmonicPolygon G c v))
    (neighbors : ∀ x y, x ∉ Set.range (fun i : ℤ => c i) → y ∉ Set.range (fun i : ℤ => c i) →
      G.graph.Adj x y → region x = region y)
    (regions : ∀ x y, x ∉ Set.range (fun i : ℤ => c i) → y ∉ Set.range (fun i : ℤ => c i) →
      (region x = region y ↔ (∀ j, 0 < cycleHit G c x j ↔ 0 < cycleHit G c y j) ∧
        flag (profile G x (c 0)) = flag (profile G y (c 0)))) : HasDrawnWordCycle G := by
  classical
  obtain ⟨weight,weights⟩ := cycleHit_by_letter boundary
  let pin (i : ℤ) := c i
  let p := polygonPosition G c weight
  let contact := fun s => 0 < weight s
  let tag := fun x => flag (profile G x (c 0))
  have coords (x : V) : p x = harmonicPolygon G c x :=
    congrArg polygonMean (funext (weights x))
  have draw (k) : Drawing (G.graph.induce {x | x ∉ Set.range pin ∧ region x = k}) (fun v => p v) := by
    simpa only [coords] using drawing k
  have key (x y : V) (hx : x ∉ Set.range pin) (hy : y ∉ Set.range pin) :
      region x = region y ↔ (∀ i, contact (cycleWord G pin x i) ↔ contact (cycleWord G pin y i)) ∧ tag x = tag y := by
    rw [regions x y hx hy]
    apply and_congr_left
    intro _
    have letter (v : V) (i : ℤ) : contact (cycleWord G pin v i) ↔ 0 < cycleHit G c v i := by
      change 0 < weight (profile G v (c i)) ↔ _
      rw [weights]
    constructor
    · intro same i
      exact (letter x i).trans ((same i).trans (letter y i).symm)
    · intro same j
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j
      exact (letter x i).symm.trans ((same i).trans (letter y i))
  have inject : Function.Injective (cycleWord G pin) := by
    intro x y words
    have boundary_eq {a b : V} (on : a ∈ Set.range pin) (eq : cycleWord G pin a = cycleWord G pin b) : a = b := by
      obtain ⟨i,rfl⟩ := on
      exact ((profile_diagonal (congrFun eq i)).mp rfl).symm
    by_cases hx : x ∈ Set.range pin
    · exact boundary_eq hx words
    by_cases hy : y ∈ Set.range pin
    · exact (boundary_eq hy words.symm).symm
    have same : region x = region y := (key x y hx hy).mpr
      ⟨fun i => Iff.of_eq (congrArg contact (congrFun words i)),congrArg flag
        (by simpa [cycleWord,pin] using congrFun words 0)⟩
    have xy : p x = p y := by
      apply congrArg polygonMean
      funext j
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j
      exact congrArg weight (congrFun words i)
    exact congrArg Subtype.val ((draw (region y)).1
      (show p (⟨x,hx,same⟩ : {v | v ∉ Set.range pin ∧ region v = region y}) =
        p (⟨y,hy,rfl⟩ : {v | v ∉ Set.range pin ∧ region v = region y}) from xy))
  obtain ⟨patch⟩ := wordPatches_of_contacts pin p region draw neighbors contact tag key (by
    intro x u mirror
    apply congrArg flag
    simpa [cycleWord,pin,reflectWord] using (congrFun mirror 0).symm)
  exact drawn_cycle_of_regular_polygon size c weight r visible inject patch

end PlanarWL
