import PlanarWL.LowerBound
import PlanarWL.ContactSeparation

/-! Enunciado absoluto de la dimensión y objetivo sobre las piezas coloreadas. -/

namespace PlanarWL

def vertexColored {V : Type*} (G : SimpleGraph V) (color : V → ℕ) : Graph V :=
  ⟨G, color, fun _ _ => 0⟩

/-- Identificación absoluta. Solo la primera entrada tiene que ser planar.
Los números de vértices y las coloraciones iniciales son arbitrarios. -/
def IdentifiesPlanars (test : {n m : ℕ} → Graph (Fin n) → Graph (Fin m) → Prop) : Prop :=
  ∀ {n m} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (c : Fin n → ℕ) (d : Fin m → ℕ),
    Planar G → test (vertexColored G c) (vertexColored H d) →
      Nonempty (Iso (vertexColored G c) (vertexColored H d))

/-- Dimensión exacta para la convención del proyecto (dimensiones positivas). -/
def PlanarDimensionTwo : Prop :=
  IdentifiesPlanars TwoEquivalent ∧ ¬ IdentifiesPlanars OneEquivalent

theorem one_does_not_identify_planars : ¬ IdentifiesPlanars OneEquivalent := by
  intro identifies
  obtain ⟨G,H,hG,_,eqv,ne⟩ := planar_lower_bound
  exact ne (identifies G H (fun _ => 0) (fun _ => 0) hG eqv)

/-- Convención del teorema principal del artículo. Ambos grafos son simples,
con colores iniciales uniformes, y el candidato puede ser cualquier grafo finito. -/
def IdentifiesUncoloredPlanars
    (test : {V W : Type} → [Fintype V] → [Fintype W] → Graph V → Graph W → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    Planar G → test (uncolored G) (uncolored H) → Nonempty (G ≃g H)

def UncoloredPlanarDimensionTwo : Prop :=
  IdentifiesUncoloredPlanars TwoEquivalent ∧ ¬ IdentifiesUncoloredPlanars OneEquivalent

/-- Multiconjunto de nombres estables de los pares ordenados, con sus
multiplicidades y un vocabulario común a las dos entradas. -/
noncomputable def stableHistogram {V : Type*} [Fintype V] (G : Graph V) : Multiset StableColor :=
  bag (fun p : V × V => profile G p.1 p.2)

theorem twoEquivalent_iff_stableHistogram {V W : Type*} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) :
    TwoEquivalent G H ↔ stableHistogram G = stableHistogram H :=
  twoEquivalent_iff.trans (bag_eq_iff (fun p : V × V => profile G p.1 p.2)
    (fun p : W × W => profile H p.1 p.2)).symm

theorem one_does_not_identify_uncolored_planars : ¬ IdentifiesUncoloredPlanars OneEquivalent := by
  intro identifies
  obtain ⟨G,H,hG,_,eqv,ne⟩ := planar_lower_bound
  obtain ⟨f⟩ := identifies G H hG eqv
  apply ne
  refine ⟨⟨f.toEquiv,fun _ => rfl,fun x y => ?_⟩⟩
  classical
  have same : H.Adj (f.toEquiv x) (f.toEquiv y) ↔ G.Adj x y := f.map_rel_iff
  simp only [Graph.edge,uncolored,same]

/-- Identificación absoluta y levantamiento de órbitas de las piezas
3-conexas de una clase, permitiendo colores de arcos orientados. -/
def TriconnectedPiecesFor (P : {I : Type} → SimpleGraph I → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), P G.graph → ThreeConnected G.graph →
    (TwoEquivalent G H → Nonempty (Iso G H)) ∧ LiftsOrbits G H

def TriconnectedPieces : Prop := TriconnectedPiecesFor (@Planar)

end PlanarWL
