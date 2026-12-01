import PlanarWL.TwoBoundaryAssembly
import PlanarWL.BlockGluing
import PlanarWL.Dimension

/-! Reducción por un conjunto central de clases diagonales. La fuente
proporciona la descomposición y la pertenencia de sus piezas a la clase. -/

namespace PlanarWL
open scoped Classical
open PairGluing

/-- Fuera del torso central, cada componente tiene dos contactos.
Añadir la arista entre ellos da un ciclo o una pieza 3-conexa de la clase. -/
def TerminalFamilyFor (M : {I : Type} → SimpleGraph I → Prop) {V : Type} [Fintype V] (G : Graph V) : Prop :=
  ∃ keep : StableColor → Prop, let S : Set V := {x | keep (profile G x x)}
    (∃ x, x ∉ S) ∧ M (ContactTorso.graph G.graph S) ∧
    ∀ C : (G.graph.induce Sᶜ).ConnectedComponent, ∃ P : TwoBoundary.Piece G.graph S,
      P.comp = C ∧ (PairDetection.CycleOrder P.augmented ∨ (M P.augmented ∧ ThreeConnected P.augmented))

abbrev TerminalFamily {V : Type} [Fintype V] (G : Graph V) := TerminalFamilyFor (@Planar) G

theorem identifies_of_terminal_family_for {M : {I : Type} → SimpleGraph I → Prop} (pieces : TriconnectedPiecesFor M)
    {V W : Type} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
    (family : TerminalFamilyFor M G) (smaller : CutBlocks.IdentifiesBelow M (Fintype.card V))
    (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  obtain ⟨keep,⟨x,hx⟩,central,data⟩ := family
  let S : Set V := {a | keep (profile G a a)}
  let T : Set W := {b | keep (profile H b b)}
  have mark : MarkedTogether G H S T := fun {_ _} h => Iff.of_eq (congrArg keep h)
  choose P covers familyType using data
  apply TwoBoundary.restore_from_coded_torso mark eqv P covers _ (fun code h =>
    smaller (ContactTorso.colored G S code) (ContactTorso.colored H T code) (Fintype.card_subtype_lt (x := x) hx) central h)
  intro C Q
  rcases familyType C with cycle | ⟨hp,ht⟩
  · exact PairDetection.cycle_order_orbits (TwoBoundary.decorated G (P C)) (TwoBoundary.decorated H Q) cycle
  · exact (pieces (TwoBoundary.decorated G (P C)) (TwoBoundary.decorated H Q) hp ht).2

theorem identifies_of_terminal_family (pieces : TriconnectedPieces)
    {V W : Type} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
    (family : TerminalFamily G) (smaller : CutBlocks.IdentifiesBelow (@Planar) (Fintype.card V))
    (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_terminal_family_for pieces family smaller eqv

end PlanarWL
