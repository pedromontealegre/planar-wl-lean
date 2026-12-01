import PlanarWL.ArticleRelative
import PlanarWL.SeparatorDistances
import PlanarWL.ManuscriptExamples
import PlanarWL.TwoColorCounterexample
import PlanarWL.FaryOccupiedBend
import PlanarWL.FaryWoodTriangulated
import PlanarWL.CoreIdentification
import PlanarWL.KieferReduction
import PlanarWL.Poles
import PlanarWL.LowerBound

/-! Dimensión WL de los grafos planares. La cota inferior tiene prueba
cerrada. La vía por separadores usa la detección de pares por 2-WL,
el cierre por menores de la planaridad y la identificación de las piezas 3-conexas. -/

namespace PlanarWL

theorem hexagon_dimension_two : Planar hexagon ∧
    (∀ {m} (H : Graph (Fin m)), TwoEquivalent (uncolored hexagon) H →
      Nonempty (Iso (uncolored hexagon) H)) ∧
    OneEquivalent (uncolored hexagon) (uncolored twoTriangles) ∧
    ¬ Nonempty (Iso (uncolored hexagon) (uncolored twoTriangles)) :=
  ⟨planar_hexagon, fun {_} _ h => cycleGraph_identified 3 _ rfl h,
    oneEquivalent_hexagon_triangles, hexagon_not_iso_triangles⟩

/-- Objetivo intermedio, con grafos de tipo finito para poder instanciarlo
directamente sobre el soporte de una componente. -/
def IdentifiesConnectedPlanars : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V → ℕ) (d : W → ℕ), Planar G → G.Connected →
    TwoEquivalent (vertexColored G c) (vertexColored H d) →
      Nonempty (Iso (vertexColored G c) (vertexColored H d))

theorem identifiesPlanars_of_connected (connected : IdentifiesConnectedPlanars) : IdentifiesPlanars TwoEquivalent := by
  intro n m G H c d planar eqv
  apply identifies_of_components eqv
  intro C D finC finD hcomp
  exact @connected C.supp D.supp finC finD (G.induce C.supp) (H.induce D.supp) (fun x => c x) (fun y => d y)
    (planar_induce planar C.supp) C.connected_induce_supp hcomp

/-- Paso de la inducción del lema 7.38 de Kiefer. La entrada es conexa, carece
de vértices de corte y tiene un separador de exactamente dos vértices.
Ya se han aplicado las supresiones planares de grado dos y el ensamblaje
de familias terminales sobre un torso menor. -/
def KieferPlanarReduction : Prop := TriconnectedPieces →
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), Planar G.graph →
    G.graph.Connected → (∀ a, ¬ CutBlocks.Cut G.graph a) → (∀ a, ¬ CutBlocks.SingletonDiagonal G a) →
    HasSeparatingPair G.graph → (¬ HasCoveringColumns G) → (¬ PairGluing.Suppressible G) →
    (¬ PairDetection.CycleOrder G.graph) → (¬ TerminalFamily G) →
    TwoEquivalent G H → Nonempty (Iso G H)

/-- Ensamblaje restante cuando se proporciona un separador correspondiente
en cada entrada, con el color estable de la pareja orientada. -/
def MatchedPairAssembly : Prop := TriconnectedPieces →
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), Planar G.graph →
    G.graph.Connected → (∀ a, ¬ CutBlocks.Cut G.graph a) → (∀ a, ¬ CutBlocks.SingletonDiagonal G a) →
    (¬ HasCoveringColumns G) → (¬ PairGluing.Suppressible G) → (¬ PairDetection.CycleOrder G.graph) → (¬ TerminalFamily G) →
    ∀ (a b : V) (c d : W), PairDetection.Separates G.graph a b → PairDetection.Separates H.graph c d →
      profile G a b = profile H c d → Nonempty (Iso G H)

theorem kieferReduction_of_matched (_rigid : PairDetection.TwoColorCycleRigidity)
    (assemble : MatchedPairAssembly) : KieferPlanarReduction := by
  intro pieces V W _ _ G H pl con cut single pair cover suppression cycle family eqv
  obtain ⟨a,b,sep⟩ := (hasSeparatingPair_iff _).mp pair
  obtain ⟨f,hf⟩ := twoEquivalent_iff.mp eqv
  have pair' := hf (a,b)
  exact assemble pieces G H pl con cut single cover suppression cycle family a b _ _ sep
    (PairDetection.detects_separating_pair pair' sep) pair'

theorem identifies_of_pair_reduction (glue : KieferPlanarReduction) (pieces : TriconnectedPieces) :
    IdentifiesPlanars TwoEquivalent := by
  classical
  have base : CutBlocks.ReducedStepFor (@Planar) := by
    intro V W _ _ G H planar con cut singleton suppression smaller eqv
    by_cases size : 4 ≤ Fintype.card V
    · by_cases pair : HasSeparatingPair G.graph
      · by_cases covers : HasCoveringColumns G
        · exact (orbits_of_covering_columns covers).identifies eqv
        · by_cases cycle : PairDetection.CycleOrder G.graph
          · exact (PairDetection.cycle_order_orbits G H cycle).identifies eqv
          · by_cases family : TerminalFamily G
            · exact identifies_of_terminal_family pieces family smaller eqv
            · exact glue pieces G H planar con cut singleton pair covers suppression cycle family eqv
      · exact (pieces G H planar (threeConnected_of_no_pair size con.preconnected cut pair)).1 eqv
    · exact small_graphs_identified (by omega) eqv
  intro n m G H c d planar eqv
  exact CutBlocks.identifies_of_reduced_step (@Planar) (fun _ S h => planar_induce h S) base
    (vertexColored G c) (vertexColored H d) planar eqv

/-- Existencia estructural pendiente. Solo se cuantifica sobre el grafo fuente. -/
def TerminalFamilyExistence : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V), Planar G.graph → G.graph.Connected →
    (∀ a, ¬ CutBlocks.Cut G.graph a) → (∀ a, ¬ CutBlocks.SingletonDiagonal G a) →
    HasSeparatingPair G.graph → (¬ HasCoveringColumns G) → (¬ PairGluing.Suppressible G) →
    (¬ PairDetection.CycleOrder G.graph) → TerminalFamily G

theorem kieferReduction_of_terminal_families (select : TerminalFamilyExistence) : KieferPlanarReduction := by
  intro _ V W _ _ G H pl con cut single pair cover supp cycle family _
  exact (family (select G pl con cut single pair cover supp cycle)).elim

/-- Planaridad rectilínea al reemplazar los caminos de grado dos por aristas. -/
def SeriesCorePlanarity : Prop :=
  ∀ {V : Type} [Fintype V] (K : SimpleGraph V), Planar K → K.Connected →
    (∀ a, ¬ CutBlocks.Cut K a) → Planar (DegreeTwo.branchCore K)

/-- Problema restante de selección cuando ningún vértice tiene grado dos. -/
def TerminalFamiliesWithoutDegreeTwo : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V), Planar G.graph → G.graph.Connected →
    (∀ a, ¬ CutBlocks.Cut G.graph a) → (∀ a, ¬ CutBlocks.SingletonDiagonal G a) →
    HasSeparatingPair G.graph → (¬ HasCoveringColumns G) → (∀ x, ¬ DegreeTwo.Bivalent G.graph x) → TerminalFamily G

theorem terminalFamilies_of_series (draw : SeriesCorePlanarity) (select : TerminalFamiliesWithoutDegreeTwo) :
    TerminalFamilyExistence := by
  intro V _ G pl con cut single pair cover _ cycle
  by_cases low : ∃ x, DegreeTwo.Bivalent G.graph x
  · obtain ⟨x,hx⟩ := low
    have survivor : ∃ z, z ∈ DegreeTwo.branchSet G.graph := by
      by_contra! h
      exact cycle (DegreeTwo.cycle_order_of_bivalent con (fun z => not_not.mp (h z)))
    obtain ⟨s,t,st⟩ := DegreeTwo.two_branches_of_no_singleton G single survivor
    exact DegreeTwo.terminal_family_of_series G (fun a => not_not.mp (cut a)) x hx s t st (draw _ pl con cut)
  · exact select G pl con cut single pair cover (fun x h => low ⟨x,h⟩)

theorem seriesCorePlanarity_of_minor_closure (minor : PlanarMinorClosure) : SeriesCorePlanarity := by
  classical
  intro V _ K pl _ cut
  exact minor _ K pl (DegreeTwo.branchCore_minor K cut).some

/-- La familia terminal de la inducción general también satisface la
formulación intermedia para grafos planares. -/
theorem kieferReduction_of_minor_closure (minor : PlanarMinorClosure) :
    KieferPlanarReduction := by
  intro _ V W _ _ G H pl con cut single pair _ _ cycle noFamily _
  exact (noFamily (terminal_family_from_pair minor G pl con cut single
    ((hasSeparatingPair_iff _).mp pair) cycle)).elim

theorem kieferPlanarReduction : KieferPlanarReduction := kieferReduction_of_minor_closure planarMinorClosure

theorem kieferReduction_of_structure (_rigid : PairDetection.TwoColorCycleRigidity) (minor : PlanarMinorClosure) :
    KieferPlanarReduction := kieferReduction_of_minor_closure minor

/-- Casos de las piezas que quedan después de los criterios ya demostrados. -/
def RemainingPieces : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), Planar G.graph → ThreeConnected G.graph →
    (¬ ∃ a, Function.Injective (profile G a)) → (¬ HasCoveringColumns G) →
    (¬ ∃ vis p, CycleTrace G vis p ∧ OmitsAtMostTwo (Set.range p)) →
    (¬ HasDrawnWordCycle G) →
    (¬ HasPlaneAfterTwo G) → (¬ HasMetricArcs G) →
    (¬ HasMirrorRoot G) → (¬ HasPropagatingFrame G) → ∀ z w, profile G z z = profile H w w →
      ∃ f : Iso G H, f.bij z = w

theorem pieces_of_remaining (rest : RemainingPieces) : TriconnectedPieces := by
  classical
  intro V W _ _ G H hp h₃
  have orbits : LiftsOrbits G H := by
    intro z w diag
    by_cases hr : ∃ a, Function.Injective (profile G a)
    · obtain ⟨a, ha⟩ := hr
      exact orbit_of_injectiveRow ha diag
    by_cases cover : HasCoveringColumns G
    · exact orbits_of_covering_columns cover z w diag
    by_cases hc : ∃ vis p, CycleTrace G vis p ∧ OmitsAtMostTwo (Set.range p)
    · obtain ⟨vis,p,trace,small⟩ := hc
      exact orbit_of_cycle_omitting_two trace small diag
    by_cases drawn : HasDrawnWordCycle G
    · exact orbits_of_drawn_word_cycle drawn z w diag
    by_cases hp₂ : HasPlaneAfterTwo G
    · exact orbits_of_plane_after_two hp₂ z w diag
    by_cases metric : HasMetricArcs G
    · exact orbits_of_metric_arcs metric z w diag
    by_cases hm : HasMirrorRoot G
    · exact orbits_of_mirror_root hm z w diag
    by_cases frame : HasPropagatingFrame G
    · exact orbits_of_propagating_frame frame z w diag
    exact rest G H hp h₃ hr cover hc drawn hp₂ metric hm frame z w diag
  exact ⟨orbits.identifies, orbits⟩

/-- Implicación verificada. Cerrar la demostración general exige dar términos
de ambos parámetros. -/
theorem planarDimensionTwo_of_remaining (glue : KieferPlanarReduction) (rest : RemainingPieces) :
    PlanarDimensionTwo :=
  ⟨identifies_of_pair_reduction glue (pieces_of_remaining rest),one_does_not_identify_planars⟩

theorem planarDimensionTwo_of_matched (rigid : PairDetection.TwoColorCycleRigidity)
    (assemble : MatchedPairAssembly) (rest : RemainingPieces) : PlanarDimensionTwo :=
  planarDimensionTwo_of_remaining (kieferReduction_of_matched rigid assemble) rest

theorem planarDimensionTwo_of_terminal_families (select : TerminalFamilyExistence) (rest : RemainingPieces) :
    PlanarDimensionTwo :=
  planarDimensionTwo_of_remaining (kieferReduction_of_terminal_families select) rest

theorem planarDimensionTwo_of_structure (rigid : PairDetection.TwoColorCycleRigidity) (minor : PlanarMinorClosure)
    (rest : RemainingPieces) : PlanarDimensionTwo :=
  planarDimensionTwo_of_remaining (kieferReduction_of_structure rigid minor) rest

end PlanarWL
