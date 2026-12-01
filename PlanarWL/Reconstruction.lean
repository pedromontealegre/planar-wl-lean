import PlanarWL.Refinement
import Mathlib.Logic.Equiv.Prod

/-! Reconstrucción con la imagen de un vértice prescrita. -/

namespace PlanarWL

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

theorem Iso.two {G : Graph V} {H : Graph W} (f : Iso G H) (t : ℕ) (x y : V) :
    two G t x y = two H t (f.bij x) (f.bij y) := by
  classical
  induction t generalizing x y with
  | zero =>
    change atom G x y = atom H (f.bij x) (f.bij y)
    simp [atom, f.vertex, f.edge]
  | succ t ih =>
    exact Prod.ext (ih x y) (bag_congr f.bij fun z => Prod.ext (ih x z) (ih z y))

theorem Iso.twoEquivalent (f : Iso G H) : TwoEquivalent G H := fun t =>
  bag_congr (f.bij.prodCongr f.bij) fun p => f.two t p.1 p.2

/-- Dos aplicaciones de la tabla de intersección de un color diagonal
recuperan el histograma de todos los pares, aun para candidatos arbitrarios. -/
theorem twoEquivalent_of_diagonal {a : V} {c : W}
    (h : profile G a a = profile H c c) : TwoEquivalent G H := by
  obtain ⟨e, he⟩ := match_witnesses h
  choose row hrow using fun x => match_witnesses (he x).2
  exact twoEquivalent_iff.mpr ⟨Equiv.prodShear e row, fun p => (hrow p.1 p.2).1⟩

theorem identifies_of_orbits (z : V)
    (orbit : ∀ w, profile G z z = profile H w w → ∃ f : Iso G H, f.bij z = w)
    (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  obtain ⟨e, he⟩ := twoEquivalent_iff.mp eqv
  have pair := he (z,z)
  rw [← (profile_diagonal pair).mp rfl] at pair
  obtain ⟨f,_⟩ := orbit _ pair
  exact ⟨f⟩

def isoOfProfiles (e : V ≃ W)
    (he : ∀ x y, profile G x y = profile H (e x) (e y)) : Iso G H where
  bij := e
  vertex x := congrArg Atom.source (profile_atom (he x x))
  edge x y := congrArg Atom.edge (profile_atom (he x y))

def LiftsOrbits (G : Graph V) (H : Graph W) : Prop :=
  ∀ z w, profile G z z = profile H w w → ∃ f : Iso G H, f.bij z = w

theorem LiftsOrbits.identifies (orbits : LiftsOrbits G H) (eqv : TwoEquivalent G H) :
    Nonempty (Iso G H) := by
  by_cases inhabited : Nonempty V
  · obtain ⟨z⟩ := inhabited
    exact identifies_of_orbits z (orbits z) eqv
  · haveI : IsEmpty V := not_nonempty_iff.mp inhabited
    obtain ⟨e,_⟩ := twoEquivalent_iff.mp eqv
    haveI : IsEmpty W := ⟨fun w => isEmptyElim (e.symm (w,w)).1⟩
    exact ⟨isoOfProfiles (Equiv.equivOfIsEmpty V W) fun x => isEmptyElim x⟩

/-- Una fila discreta permite reconstruir todos los colores. La pareja
prescrita puede contener dos vértices distintos. -/
theorem pointedIso_of_injectiveRow {a z : V} {c w : W}
    (inj : Function.Injective (profile G a)) (pair : profile G a z = profile H c w) :
    ∃ f : Iso G H, f.bij a = c ∧ f.bij z = w := by
  obtain ⟨e, he⟩ := match_witnesses pair
  have injH : Function.Injective (profile H c) := by
    intro u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [← (he x).1, ← (he y).1]
    exact fun h => congrArg e (inj h)
  have allPairs (x y : V) : profile G x y = profile H (e x) (e y) := by
    obtain ⟨k, hk⟩ := match_witnesses (he y).1
    have same : k x = e x := injH ((hk x).1.symm.trans (he x).1)
    exact same ▸ (hk x).2
  exact ⟨isoOfProfiles e allPairs, ((profile_diagonal (he a).1).mp rfl).symm,
    injH ((he z).1.symm.trans pair)⟩

theorem orbit_of_injectiveRow {a z : V} {w : W}
    (inj : Function.Injective (profile G a)) (diag : profile G z z = profile H w w) :
    ∃ f : Iso G H, f.bij z = w := by
  obtain ⟨e, he⟩ := match_witnesses diag
  obtain ⟨f, _, hz⟩ := pointedIso_of_injectiveRow inj (he a).2
  exact ⟨f, hz⟩

theorem identifies_of_injectiveRow {a : V} (inj : Function.Injective (profile G a))
    (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  obtain ⟨e, he⟩ := twoEquivalent_iff.mp eqv
  obtain ⟨f, _, _⟩ := pointedIso_of_injectiveRow inj (he (a,a))
  exact ⟨f⟩

/-- Refinamiento unario tras individualizar la raíz y etiquetar cada pareja
con su color estable de 2-WL, como en el criterio de tipo I del manuscrito. -/
def RootColor : ℕ → Type
  | 0 => Bool × ((t : ℕ) → PairColor t)
  | n+1 => RootColor n × Multiset (RootColor n × ((t : ℕ) → PairColor t) × ((t : ℕ) → PairColor t))

noncomputable def rooted (G : Graph V) (a : V) : (n : ℕ) → V → RootColor n
  | 0, x => by classical exact (decide (x = a), profile G x x)
  | n+1, x => (rooted G a n x, bag fun y => (rooted G a n y, profile G x y, profile G y x))

theorem rooted_of_row {a x : V} {c y : W} (h : profile G a x = profile H c y) (n : ℕ) :
    rooted G a n x = rooted H c n y := by
  classical
  induction n generalizing x y with
  | zero =>
    exact Prod.ext (by simp [rooted, eq_comm (a := x), eq_comm (a := y), profile_diagonal h])
      (profile_right_endpoint h)
  | succ n ih =>
    obtain ⟨e, he⟩ := match_witnesses h
    exact Prod.ext (ih h) (bag_congr e fun z =>
      Prod.ext (ih (he z).1) (Prod.ext (profile_reverse (he z).2) (he z).2))

theorem injectiveRow_of_rooted {a : V}
    (discrete : Function.Injective (fun x => fun n => rooted G a n x)) :
    Function.Injective (profile G a) :=
  fun _ _ h => discrete (funext fun n => rooted_of_row h n)

end PlanarWL
