import PlanarWL.MinimalFragments
import PlanarWL.TorsoMinors
import PlanarWL.SeriesReduction

/-! Reducción del lema 7.38 de Kiefer en dimensión dos. Se considera
una clase de grafos finitos cerrada por menores y un candidato arbitrario. -/

namespace PlanarWL

def HasSeparatingPair {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b : V, a ≠ b ∧ ¬ (G.induce {v | v ≠ a ∧ v ≠ b}).Preconnected

theorem hasSeparatingPair_iff {V : Type*} (K : SimpleGraph V) :
    HasSeparatingPair K ↔ ∃ a b, PairDetection.Separates K a b := by
  have sets (a b : V) : ({a,b} : Set V)ᶜ = {v | v ≠ a ∧ v ≠ b} := by ext; simp
  constructor
  · rintro ⟨a,b,ne,h⟩
    exact ⟨a,b,ne,(sets a b) ▸ h⟩
  · rintro ⟨a,b,ne,h⟩
    exact ⟨a,b,ne,(sets a b).symm ▸ h⟩

theorem threeConnected_of_no_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    (size : 4 ≤ Fintype.card V) (pre : G.Preconnected) (cut : ∀ a, ¬ CutBlocks.Cut G a)
    (pairs : ¬HasSeparatingPair G) : ThreeConnected G := by
  classical
  refine ⟨size,fun D small => ?_⟩
  rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 by omega) with zero | one | two
  · obtain rfl := Finset.card_eq_zero.mp zero
    rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp]
    exact G.induceUnivIso.preconnected_iff.mpr pre
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp one
    rw [show {v : V | v ∉ ({a} : Finset V)} = {v | v ≠ a} by ext v; simp]
    exact not_not.mp (cut a)
  · obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp two
    have ok : (G.induce {v | v ≠ a ∧ v ≠ b}).Preconnected := by_contra fun h => pairs ⟨a,b,ne,h⟩
    rw [show {v : V | v ∉ ({a,b} : Finset V)} = {v | v ≠ a ∧ v ≠ b} by ext v; simp]
    exact ok

/-- El torso de los vértices de grado distinto de dos es un menor del
grafo sin vértices de corte, incluso si queda a lo sumo un vértice. -/
theorem DegreeTwo.branchCore_minor {V : Type} [Fintype V] (K : SimpleGraph V)
    (cut : ∀ a, ¬ CutBlocks.Cut K a) : Nonempty (MinorModel (DegreeTwo.branchCore K) K) := by
  classical
  let S := DegreeTwo.branchSet K
  by_cases two : ∃ s t : S, s ≠ t
  · obtain ⟨s,t,st⟩ := two
    choose P covers _ using DegreeTwo.component_cycle (fun a => not_not.mp (cut a))
      (fun _ h => not_not.mp h) s t st
    exact ⟨TwoBoundary.torsoMinor P covers⟩
  · have unique (x y : S) : x = y := by_contra fun ne => two ⟨x,y,ne⟩
    have eq : DegreeTwo.branchCore K = K.induce S := by
      ext x y
      rw [unique x y]
      simp
    exact eq ▸ ⟨MinorModel.induce K S⟩

/-- Tras eliminar las clases diagonales unitarias y tratar el caso del
ciclo, un par separador da un torso propio en el caso biconexo. Las
piezas retiradas son ciclos o piezas 3-conexas de la clase. -/
theorem terminal_family_from_pair {M : {I : Type} → SimpleGraph I → Prop}
    (closed : MinorClosed M)
    {V : Type} [Fintype V] (G : Graph V) (source : M G.graph) (con : G.graph.Connected)
    (cut : ∀ a, ¬ CutBlocks.Cut G.graph a) (single : ∀ a, ¬ CutBlocks.SingletonDiagonal G a)
    (sep : ∃ a b, PairDetection.Separates G.graph a b) (cycle : ¬ PairDetection.CycleOrder G.graph) :
    TerminalFamilyFor M G := by
  classical
  by_cases low : ∃ x, DegreeTwo.Bivalent G.graph x
  · obtain ⟨x,hx⟩ := low
    have survivor : ∃ z, z ∈ DegreeTwo.branchSet G.graph := by
      by_contra! h
      exact cycle (DegreeTwo.cycle_order_of_bivalent con (fun z => not_not.mp (h z)))
    obtain ⟨s,t,st⟩ := DegreeTwo.two_branches_of_no_singleton G single survivor
    exact DegreeTwo.terminal_family_of_series_for G (fun a => not_not.mp (cut a)) x hx s t st
      (closed _ G.graph source (DegreeTwo.branchCore_minor G.graph cut).some)
  · have dense (x) : ¬ DegreeTwo.Bivalent G.graph x := fun h => low ⟨x,h⟩
    exact TerminalSelection.terminal_family_from_contacts G source con cut sep dense
      (TwoBoundary.selected_members_of_minor_closed closed)
      (Fragments.exists_two_contacts con.preconnected (fun a => not_not.mp (cut a)) dense sep)

theorem terminal_family_of_separating_pair {M : {I : Type} → SimpleGraph I → Prop}
    (_rigid : PairDetection.TwoColorCycleRigidity) (closed : MinorClosed M)
    {V : Type} [Fintype V] (G : Graph V) (source : M G.graph) (con : G.graph.Connected)
    (cut : ∀ a, ¬ CutBlocks.Cut G.graph a) (single : ∀ a, ¬ CutBlocks.SingletonDiagonal G a)
    (sep : ∃ a b, PairDetection.Separates G.graph a b) (cycle : ¬ PairDetection.CycleOrder G.graph) :
    TerminalFamilyFor M G := terminal_family_from_pair closed G source con cut single sep cycle

/-- Lema 7.38 en dimensión dos. La inducción conserva los colores de vértices
 y de arcos. Solo la fuente debe pertenecer a la clase cerrada por menores. -/
theorem identifies_from_triconnected_pieces {M : {I : Type} → SimpleGraph I → Prop}
    (closed : MinorClosed M) (pieces : TriconnectedPiecesFor M)
    {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)
    (source : M G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  classical
  apply CutBlocks.identifies_of_reduced_step_finite M (fun K S h => closed _ K h (MinorModel.induce K S)) _ G H source eqv
  intro I J _ _ A B member connected cut single _ smaller same
  by_cases size : 4 ≤ Fintype.card I
  · by_cases pair : HasSeparatingPair A.graph
    · by_cases cycle : PairDetection.CycleOrder A.graph
      · exact (PairDetection.cycle_order_orbits A B cycle).identifies same
      · have family := terminal_family_from_pair closed A member connected cut single
          ((hasSeparatingPair_iff _).mp pair) cycle
        exact identifies_of_terminal_family_for pieces family smaller same
    · exact (pieces A B member (threeConnected_of_no_pair size connected.preconnected cut pair)).1 same
  · exact small_graphs_identified (by omega) same

theorem identifies_of_minor_closed {M : {I : Type} → SimpleGraph I → Prop}
    (_rigid : PairDetection.TwoColorCycleRigidity) (closed : MinorClosed M) (pieces : TriconnectedPiecesFor M)
    {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)
    (source : M G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_from_triconnected_pieces closed pieces G H source eqv

end PlanarWL
