import PlanarWL.SeriesComponents
import PlanarWL.TerminalReduction
import PlanarWL.TwoTrees

namespace PlanarWL
namespace DegreeTwo
open scoped Classical
open PairGluing TwoBoundary

variable {V W : Type*} {K : SimpleGraph V}

def branchSet (K : SimpleGraph V) : Set V := {x | ¬ Bivalent K x}
abbrev branchCore (K : SimpleGraph V) := ContactTorso.graph K (branchSet K)

theorem branch_marked [Fintype V] [Fintype W] (G : Graph V) (H : Graph W) :
    MarkedTogether G H (branchSet G.graph) (branchSet H.graph) := fun {_ _} h => (bivalent_agrees h).not

/-- Si hay una clase no eliminada, hay dos vértices de ella o un vértice
de color diagonal único al que se aplica el paso de eliminación anterior. -/
theorem two_branches_of_no_singleton [Fintype V] (G : Graph V) (single : ∀ a, ¬ CutBlocks.SingletonDiagonal G a)
    (someBranch : ∃ x, x ∈ branchSet G.graph) : ∃ s t : branchSet G.graph, s ≠ t := by
  obtain ⟨x,hx⟩ := someBranch
  by_contra! one
  apply single x
  intro z h
  exact congrArg Subtype.val (one ⟨z,((branch_marked G G) h).mpr hx⟩ ⟨x,hx⟩)

theorem identifies_of_series_core [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)
    (cut : ∀ a, (G.graph.induce {v | v ≠ a}).Preconnected) (s t : branchSet G.graph) (st : s ≠ t)
    (core : ∀ code, TwoEquivalent (ContactTorso.colored G (branchSet G.graph) code)
      (ContactTorso.colored H (branchSet H.graph) code) →
        Nonempty (Iso (ContactTorso.colored G (branchSet G.graph) code) (ContactTorso.colored H (branchSet H.graph) code)))
    (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  choose P covers cycle using component_cycle cut (fun _ h => not_not.mp h) s t st
  exact restore_from_coded_torso (branch_marked G H) eqv P covers
    (fun C Q => PairDetection.cycle_order_orbits _ _ (cycle C)) core

/-- La reducción de caminos da identificación absoluta si el núcleo admite
un orden de eliminación perfecto con a lo sumo dos vecinos posteriores. -/
theorem identifies_of_series_two_elimination {I J : Type} [Fintype I] [Fintype J] (G : Graph I) (H : Graph J)
    (cut : ∀ a, (G.graph.induce {v | v ≠ a}).Preconnected) (s t : branchSet G.graph) (st : s ≠ t)
    (o : TwoEliminationOrder (branchCore G.graph)) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_series_core G H cut s t st (fun _ => identifies_of_two_elimination _ _ o) eqv

/-- Las componentes de grado dos aportan ciclos. El núcleo de caminos
es el único torso que debe pertenecer a la clase. -/
theorem terminal_family_of_series_for {M : {I : Type} → SimpleGraph I → Prop} {I : Type} [Fintype I] (G : Graph I)
    (cut : ∀ a, (G.graph.induce {v | v ≠ a}).Preconnected) (x : I) (two : Bivalent G.graph x)
    (s t : branchSet G.graph) (st : s ≠ t) (core : M (branchCore G.graph)) : TerminalFamilyFor M G := by
  let keep (c : StableColor) := ∃ v ∈ branchSet G.graph, profile G v v = c
  have sets : {v | keep (profile G v v)} = branchSet G.graph := by
    ext v
    exact ⟨fun ⟨u,hu,h⟩ => (branch_marked G G h).mp hu,fun hv => ⟨v,hv,rfl⟩⟩
  refine ⟨keep,?_⟩
  dsimp only
  rw [sets]
  refine ⟨⟨x,fun h => h two⟩,core,fun C => ?_⟩
  obtain ⟨P,h,cycle⟩ := component_cycle cut (fun _ h => not_not.mp h) s t st C
  exact ⟨P,h,Or.inl cycle⟩

theorem terminal_family_of_series {I : Type} [Fintype I] (G : Graph I)
    (cut : ∀ a, (G.graph.induce {v | v ≠ a}).Preconnected) (x : I) (two : Bivalent G.graph x)
    (s t : branchSet G.graph) (st : s ≠ t) (planar : Planar (branchCore G.graph)) : TerminalFamily G :=
  terminal_family_of_series_for G cut x two s t st planar

end DegreeTwo
end PlanarWL
