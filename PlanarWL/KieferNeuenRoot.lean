import PlanarWL.Article

/-! Discreción tras individualizar una raíz, en el sentido de Kiefer y Neuen. -/

namespace PlanarWL.Article

variable {V : Type} [Fintype V] {G : Graph V}

/-- El vértice tiene clase unitaria en la partición estable de la raíz. -/
def FixedAtRoot (G : Graph V) (a x : V) : Prop :=
  ∀ y, (∀ r, pointedRound G a r x = pointedRound G a r y) → x = y

theorem pointedRound_of_le {a x y : V} {r s : ℕ} (le : r ≤ s) :
    pointedRound G a s x = pointedRound G a s y → pointedRound G a r x = pointedRound G a r y := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun h => ih (congrArg Prod.fst h)

/-- En un grafo finito las clases unitarias estables ya se distinguen
simultáneamente en una ronda finita. -/
theorem discreteAtRoot_iff_fixed (G : Graph V) (a : V) :
    DiscreteAtRoot G a ↔ ∀ x, FixedAtRoot G a x := by
  classical
  constructor
  · rintro ⟨r,inj⟩ x y h
    exact inj (h r)
  · intro fixed
    have sep (z : V × V) : ∃ r, pointedRound G a r z.1 = pointedRound G a r z.2 → z.1 = z.2 := by
      by_cases eq : z.1 = z.2
      · exact ⟨0,fun _ => eq⟩
      · by_contra! same
        exact eq (fixed z.1 z.2 (fun r => (same r).1))
    choose round separates using sep
    refine ⟨Finset.univ.sup round,fun {x y} h => separates (x,y) ?_⟩
    exact pointedRound_of_le (Finset.le_sup (Finset.mem_univ (x,y))) h

open scoped Classical

/-- En el soporte de un color de tipo I, al menos un extremo de cada
arista es una hoja (Kiefer y Neuen, lema 25). -/
def StarEdgeColors (G : Graph V) : Prop := ∀ a b, G.graph.Adj a b →
  (skeleton G a b).degree a = 1 ∨ (skeleton G a b).degree b = 1

/-- Corolario 26 de Kiefer y Neuen, con su conclusión estable
`Disc_G(a) = V(G)` para las piezas de tipo I. -/
def KieferNeuenStarRoot : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → StarEdgeColors G → ∃ a, ∀ x, FixedAtRoot G a x

end PlanarWL.Article
