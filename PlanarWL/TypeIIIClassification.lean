import PlanarWL.TypeIIIPoleComponents
import PlanarWL.TypeIIIRingComponents
import PlanarWL.TypeIIITriangle

/-! Teorema 30 de Kiefer y Neuen a partir del catálogo de la sección 3.
El catálogo se formula para un grafo conexo por sí mismo y admite
multiplicidades arbitrariamente grandes. Se demuestran la primera conclusión
del lema 28, la restricción al color ambiente y las exclusiones del teorema 30. -/

namespace PlanarWL.Article

open Core
open scoped Classical

/-- Catálogo anterior a las restricciones que impone el grafo ambiente.
La condición de Euler descarta las estrellas y los ciclos simples. -/
inductive PreliminaryModel {X : Type} (J : SimpleGraph X) : Prop where
  | poles (m : ℕ) (iso : completeBipartiteGraph (Fin 2) (Fin m) ≃g J)
  | cycle (n k : ℕ) (size : 3 ≤ n) (positive : 0 < k) (iso : subdivision (SimpleGraph.cycleGraph n) k ≃g J)
  | original (s : Solid) (iso : s.graph ≃g J)
  | subdivided (s : Solid) (model : s ∈ solidsFig2aToG) (k : ℕ) (positive : 0 < k) (iso : subdivision s.graph k ≃g J)

/-- Consecuencia no coloreada del teorema 8 y de la discusión tras la
definición 18. Se permite distinguir las dos orientaciones de una arista. -/
def KieferNeuenComponentCatalogue : Prop := ∀ {X : Type} [Fintype X] (J : SimpleGraph X),
  Planar J → J.Connected → Fintype.card X < J.edgeFinset.card →
  (∃ a b, J.Adj a b ∧ ∀ i j, J.Adj i j → edgeNames (uncolored J) a b (profile (uncolored J) i j)) →
  PreliminaryModel J

/-- La primera conclusión del lema 28, sobre la unión de todas las
componentes activas del color. -/
def KieferNeuenTypeIIIConnected : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ a b, G.graph.Adj a b →
    TypeIIIColor (skeleton G a b) → (activeSkeleton G a b).Preconnected

variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

private theorem skeleton_profile (ab : G.graph.Adj a b) {x y u v : V}
    (colors : profile G x y = profile G u v) :
    profile (uncolored (skeleton G a b)) x y = profile (uncolored (skeleton G a b)) u v := by
  let K := skeleton G a b
  funext n
  change two (uncolored K) n x y = two (uncolored K) n u v
  induction n generalizing x y u v with
  | zero =>
    have adj : K.Adj x y ↔ K.Adj u v := by
      change (_ ∧ edgeNames _ _ _ _) ↔ (_ ∧ edgeNames _ _ _ _)
      rw [colors]
      exact and_congr_left fun same => ⟨fun _ => names_are_edges ab same,fun _ => names_are_edges ab (colors ▸ same)⟩
    change atom (uncolored K) x y = atom (uncolored K) u v
    simp only [atom,uncolored,Graph.edge,propext adj,propext (profile_diagonal colors)]
  | succ n ih =>
    obtain ⟨σ,hσ⟩ := match_witnesses colors
    exact Prod.ext (ih colors) (bag_congr σ fun z => Prod.ext (ih (hσ z).1) (ih (hσ z).2))

/-- Todas las aristas de una componente tienen un único color intrínseco
hasta inversión. Se borran las demás aristas y se recalcula 2-WL. -/
theorem component_preliminary_model (catalogue : KieferNeuenComponentCatalogue) (planar : Planar G.graph)
    (ab : G.graph.Adj a b) (branched : TypeIIIColor (skeleton G a b)) (C : ActiveComponent (skeleton G a b)) :
    PreliminaryModel ((skeleton G a b).induce C.val.supp) := by
  let K := skeleton G a b
  let J := K.induce C.val.supp
  obtain ⟨p,draw⟩ := planar
  have drawn : Planar J := ⟨_,Tutte.restrict_drawing (G:=J) (J:=G.graph) (Function.Embedding.subtype _) (fun h => h.1) draw⟩
  apply catalogue J drawn C.val.connected_induce_supp (branched C)
  obtain ⟨x,hx,y,hxy⟩ := C.property
  let x' : C.val.supp := ⟨x,hx⟩
  let y' : C.val.supp := ⟨y,(C.val.mem_supp_congr_adj hxy).mp hx⟩
  refine ⟨x',y',hxy,?_⟩
  intro i j hij
  have lift {i j u v : C.val.supp} (eq : profile G i j = profile G u v) :
      profile (uncolored J) i j = profile (uncolored J) u v :=
    component_profile (G:=uncolored K) (H:=uncolored K) C.val C.val (skeleton_profile ab eq)
  have names : profile G i j = profile G x' y' ∨ profile G i j = profile G y' x' := by
    change profile G i j = profile G x y ∨ profile G i j = profile G y x
    rcases hxy.2 with h|h
    · rw [h,profile_reverse h]
      exact hij.2
    · rw [h,profile_reverse h]
      exact hij.2.symm
  exact names.imp lift lift

private theorem shape_of_preliminary (planar : Planar G.graph) (three : ThreeConnected G.graph)
    (ab : G.graph.Adj a b) (branched : TypeIIIColor (skeleton G a b))
    (model : PreliminaryModel (activeSkeleton G a b)) : TypeIIIShape (activeSkeleton G a b) := by
  cases model with
  | poles m iso => exact .poles m (typeIII_pole_size ab branched iso) iso
  | cycle n k size pos iso =>
    obtain rfl := typeIII_cycle_multiplicity planar three ab branched size pos iso
    exact .ring n size iso
  | original s iso =>
    by_cases h : s ∈ solidsFig2aToG
    · exact .originalUnicolored s h iso
    · apply TypeIIIShape.originalBicolored s _ iso
      cases s <;> simp_all [solidsFig2aToG,platonicSolids]
  | subdivided s h k pos iso =>
    let o : Occurrence G (subdivision s.graph k) := ⟨a,b,ab,iso⟩
    have upper := typeIII_solid_multiplicity s o planar three
    rcases (show k = 1 ∨ k = 2 from by omega) with rfl|rfl
    · exact .single s h iso
    · by_cases platonic : s ∈ platonicSolids
      · exact .double s platonic iso
      · have rectified : s = .cuboctahedron ∨ s = .icosidodecahedron := by
          simpa only [solidsFig2aToG,Finset.mem_insert,platonic,or_false] using h
        exact (no_double_rectified rectified o planar three).elim

/-- Las seis alternativas del teorema 30 se deducen de dos resultados
anteriores de Kiefer y Neuen. -/
theorem kieferNeuenTypeIII_of_components (catalogue : KieferNeuenComponentCatalogue)
    (connected : KieferNeuenTypeIIIConnected) : KieferNeuenTypeIII := by
  intro V _ G planar three a b ab branched
  let K := skeleton G a b
  have step : K.Adj a b := ⟨ab,Or.inl rfl⟩
  let C : ActiveComponent K := ⟨K.connectedComponentMk a,a,rfl,b,step⟩
  let S := {v | ∃ u, K.Adj u v}
  have same : C.val.supp = S := by
    ext v
    constructor
    · intro h
      obtain ⟨u,vu⟩ := C.exists_adj h
      exact ⟨u,vu.symm⟩
    · intro h
      let i : S := ⟨v,h⟩
      let j : S := ⟨a,b,step.symm⟩
      have reach := (connected G planar three a b ab branched i j).map (SimpleGraph.Embedding.induce S).toHom
      exact SimpleGraph.ConnectedComponent.eq.mpr reach
  have model := component_preliminary_model catalogue planar ab branched C
  apply shape_of_preliminary planar three ab branched
  change PreliminaryModel (K.induce S)
  rwa [←same]

/-- Primera conclusión del lema 28. Si hubiese dos componentes activas,
la componente seleccionada en la afirmación 29 tendría uno de los modelos
del catálogo preliminar. Cada uno contradice la planaridad o la 3-conexión. -/
theorem kieferNeuenTypeIIIConnected_of_catalogue (catalogue : KieferNeuenComponentCatalogue) :
    KieferNeuenTypeIIIConnected := by
  intro V _ G planar three a b ab branched
  by_contra disconnected
  obtain ⟨C,root,active,others⟩ := typeIII_outer_component ab three disconnected
  let d : ComponentExterior G a b := ⟨ab,C,root,active,others⟩
  cases component_preliminary_model catalogue planar ab branched d.comp with
  | poles _ iso => exact d.no_poles iso branched planar three
  | cycle _ _ size pos iso => exact d.no_cycle size pos iso branched planar three
  | original s iso => exact d.no_original s iso planar three
  | subdivided s _ _ pos iso => exact d.no_subdivided s pos iso planar three

/-- Teorema 30, incluidos la conexidad del soporte y los seis casos, a
partir del catálogo anterior de grafos planares conexos de un color de arista. -/
theorem kieferNeuenTypeIII_of_catalogue (catalogue : KieferNeuenComponentCatalogue) : KieferNeuenTypeIII :=
  kieferNeuenTypeIII_of_components catalogue (kieferNeuenTypeIIIConnected_of_catalogue catalogue)

end PlanarWL.Article
