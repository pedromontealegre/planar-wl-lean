import PlanarWL.SkeletonOccurrence
import PlanarWL.Dimension
import PlanarWL.CyclePower
import PlanarWL.RowIsometry
import PlanarWL.PolyhedralProjector
import PlanarWL.PolyhedralPins
import PlanarWL.PolyhedralDisks
import PlanarWL.CoreIdentification
import PlanarWL.Lens
import PlanarWL.AxialTransport
import PlanarWL.TutteCollar
import PlanarWL.TutteWeights
import PlanarWL.TutteDisks
import PlanarWL.DrawnCycleCut
import PlanarWL.ContactMinor
import PlanarWL.SkeletonContacts
import PlanarWL.HarmonicPlacement
import PlanarWL.PatchSeparation
import PlanarWL.PoleDisks
import PlanarWL.RingDisks

/-! Reducción de dimWL_planares_articulo.tex a las familias geométricas
de las piezas 3-conexas. Sus construcciones se reúnen en ArticleRelative.
El candidato de la identificación absoluta es arbitrario. -/

namespace PlanarWL.Article

variable {V : Type} [Fintype V] {G : Graph V}

/-- 1-WL tras individualizar a y colorear cada par con su color estable
de 2-WL. Es el refinamiento que define Disc en el corolario 26. -/
def PointedColor : ℕ → Type
  | 0 => Option StableColor
  | r+1 => PointedColor r × Multiset (PointedColor r × StableColor × StableColor)

noncomputable def pointedRound (G : Graph V) (a : V) : (r : ℕ) → V → PointedColor r
  | 0, x => by classical exact if a=x then none else some (profile G x x)
  | r+1, x => by
    classical
    exact (pointedRound G a r x,bag fun z : {v : V // v ≠ x} =>
      (pointedRound G a r z,profile G x z,profile G z x))

def DiscreteAtRoot (G : Graph V) (a : V) : Prop :=
  ∃ r, Function.Injective (pointedRound G a r)

/-- El refinamiento que cuenta todo el universo determina el del grafo
completo sin lazos. El color de la pareja reconoce el testigo diagonal. -/
theorem pointedRound_of_rooted {W : Type} [Fintype W] {H : Graph W} {a : V} {b : W} (r : ℕ) :
    ∀ {x y}, rooted G a r x = rooted H b r y → pointedRound G a r x = pointedRound H b r y := by
  classical
  induction r with
  | zero =>
    intro x y eq
    have flag : x = a ↔ y = b := by simpa only [rooted,decide_eq_decide] using congrArg Prod.fst eq
    have label : profile G x x = profile H y y := congrArg Prod.snd eq
    by_cases same : a = x
    · simp only [pointedRound,if_pos same,if_pos (flag.mp same.symm).symm]
    · have other : b ≠ y := fun h => same (flag.mpr h.symm).symm
      simp only [pointedRound,if_neg same,if_neg other,label]
  | succ r ih =>
    intro x y eq
    let g (z : V) := (rooted G a r z,profile G x z,profile G z x)
    let h (z : W) := (rooted H b r z,profile H y z,profile H z y)
    obtain ⟨e,he⟩ := (bag_eq_iff g h).mp (congrArg Prod.snd eq)
    have labels (z) : (profile G x z,profile G z x) = (profile H y (e z),profile H (e z) y) :=
      congrArg (fun t : RootColor r × StableColor × StableColor => t.2) (he z)
    let f : {z : V // z ≠ x} ≃ {w : W // w ≠ y} :=
      Equiv.subtypeEquiv e (fun z => (profile_diagonal (congrArg Prod.snd (labels z))).not)
    exact Prod.ext (ih (congrArg Prod.fst eq)) (bag_congr f fun z =>
      Prod.ext (ih (congrArg Prod.fst (he z))) (labels z))

/-- La fila anclada de 2-WL determina todas las rondas de la
individualización, también al comparar con una segunda entrada. -/
theorem pointedRound_of_row {W : Type} [Fintype W] {H : Graph W} {a x : V} {b y : W} (r : ℕ)
    (eq : profile G a x = profile H b y) : pointedRound G a r x = pointedRound H b r y :=
  pointedRound_of_rooted r (rooted_of_row eq r)

theorem row_of_discreteAtRoot {a : V} (discrete : DiscreteAtRoot G a) : Function.Injective (profile G a) := by
  obtain ⟨r,injective⟩ := discrete
  exact fun _ _ colors => injective (pointedRound_of_row r colors)

/-- Se marca el soporte y se conservan los dos nombres orientados del color.
El parámetro `m` de una familia es el número de ciclos y `n` su longitud. -/
structure TypeII (G : Graph V) where
  a : V
  b : V
  edge : G.graph.Adj a b
  m : ℕ
  n : ℕ
  present : 0 < m
  size : 3 ≤ n
  cycle : Fin m → ZMod n → V
  inject : ∀ i, Function.Injective (cycle i)
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (cycle i)) (Set.range (cycle j))
  visible : ∀ i, VisibleCycle G (edgeNames G a b) (fun k : ℤ => cycle i k)
  cover : ∀ x, (∃ y, (skeleton G a b).Adj y x) ↔ ∃ i, x ∈ Set.range (cycle i)

theorem TypeII.next_edge (d : TypeII G) (i : Fin d.m) (j : ZMod d.n) : G.graph.Adj (d.cycle i j) (d.cycle i (j+1)) := by
  letI : NeZero d.n := ⟨by have := d.size; omega⟩
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective j
  have e := names_are_edges d.edge (((d.visible i).neighbors (k+1) (d.cycle i k)).mpr (Or.inl (by simp)))
  simpa using e

private theorem cycle_connected {n : ℕ} (c : ZMod n → V) [NeZero n] {a b : V}
    (ab : G.graph.Adj a b) (vis : VisibleCycle G (edgeNames G a b) (fun k : ℤ => c k)) :
    (G.graph.induce (Set.range c)).Connected := by
  let K := G.graph.induce (Set.range c)
  let point (i : ℤ) : Set.range c := ⟨c i,i,rfl⟩
  have next (i : ℤ) : K.Adj (point i) (point (i+1)) := names_are_edges ab
    ((vis.neighbors (i+1) (c i)).mpr (Or.inl (by simp)))
  have fromZero (i : ℤ) : K.Reachable (point 0) (point i) := by
    induction i using Int.induction_on with
    | hz => exact .refl _
    | hp k ih => exact ih.trans (next k).reachable
    | hn k ih =>
      apply ih.trans
      simpa using (next (-(k:ℤ)-1)).symm.reachable
  have all (x : Set.range c) : K.Reachable (point 0) x := by
    obtain ⟨x,i,rfl⟩ := x
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
    exact fromZero k
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨point 0,all⟩

/-- El dato planar que necesita la reconstrucción del tipo II es el dibujo
de Tutte en cada disco. Las posiciones se calculan en el grafo original. -/
def TypeII.disks (d : TypeII G) : Prop :=
  letI : NeZero d.n := ⟨by have := d.size; omega⟩
  ∀ i k, Drawing (G.graph.induce {v | v ∉ Set.range (d.cycle i) ∧
    diskIndex G.graph (Set.range (d.cycle i)) v = k}) (fun v => harmonicPolygon G (d.cycle i) v)

theorem TypeII.orbits {W : Type} [Fintype W] (d : TypeII G) (H : Graph W)
    (three : ThreeConnected G.graph) (minor : ¬ HasK33ContactModel G.graph) (disks : d.disks) :
    LiftsOrbits G H := by
  classical
  letI : NeZero d.n := ⟨by have := d.size; omega⟩
  letI : Nonempty (Fin d.m) := ⟨⟨0,d.present⟩⟩
  let mark (t : StableColor) := ∃ y x, profile G y y = t ∧ (skeleton G d.a d.b).Adj x y
  have union (v : V) : v ∈ markedSet G mark ↔ ∃ i, v ∈ Set.range (d.cycle i) := by
    rw [← d.cover v]
    constructor
    · rintro ⟨y,x,h,adj⟩
      obtain ⟨e,he⟩ := match_witnesses h
      have color : edgeNames G d.a d.b (profile G (e x) v) := (he x).2 ▸ adj.2
      exact ⟨e x,names_are_edges d.edge color,color⟩
    · rintro ⟨x,adj⟩
      exact ⟨v,x,rfl,adj⟩
  exact typeII_liftsOrbits d.cycle d.size d.inject mark _ d.visible
    (fun i => cycle_connected _ d.edge (d.visible i)) d.disjoint union three minor disks

/-- Las subdivisiones permitidas en el teorema 30 de Kiefer y Neuen. -/
def admissible (s : Core.Solid) (k : ℕ) : Prop :=
  match s with
  | .rhombicDodecahedron | .rhombicTriacontahedron => k = 0
  | .cuboctahedron | .icosidodecahedron => k ≤ 1
  | _ => k ≤ 2

inductive Classified (G : Graph V) : Prop where
  | typeI (root : ∃ a, DiscreteAtRoot G a) : Classified G
  | cycles (family : TypeII G) : Classified G
  | poles (m : ℕ) (size : 3 ≤ m) (skeleton : Occurs G (completeBipartiteGraph (Fin 2) (Fin m))) : Classified G
  | ring (n : ℕ) (size : 3 ≤ n) (skeleton : Occurs G (subdivision (SimpleGraph.cycleGraph n) 2)) : Classified G
  | polyhedron (s : Core.Solid) (k : ℕ) (allowed : admissible s k) (skeleton : Occurs G (subdivision s.graph k)) :
      Classified G

/-- Especializaciones de las dos referencias de la sección 1. -/
def KieferNeuenClassification : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → Classified G

def Kiefer738Planar : Prop := TriconnectedPieces → IdentifiesUncoloredPlanars TwoEquivalent

def ExcludesContactMinor : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ¬ HasK33ContactModel G.graph

def CycleTutteDrawings : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ d : TypeII G, d.disks

/-- Corte topológico de la sección 3. Se especifica la cara exterior del
disco en un dibujo libre, antes de resolver las ecuaciones armónicas. -/
def CycleFacialDisks : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  ThreeConnected G.graph → ∀ (p : V → ℝ × ℝ), Drawing G.graph p → ∀ (d : TypeII G) (i : Fin d.m) (k : ℕ),
    letI : NeZero d.n := ⟨by have := d.size; omega⟩
    let pin : ZMod d.n ↪ V := ⟨d.cycle i,d.inject i⟩
    Tutte.CutRegions G.graph p pin → ¬ Tutte.HasExteriorRegion G.graph pin k p →
      Tutte.OuterCycle (Tutte.cutGraph G.graph pin k) (Tutte.diskPin G.graph pin k)

theorem cycle_drawings_of_tutte (faces : CycleFacialDisks) (tutte : Tutte.RegularDiskTutte) : CycleTutteDrawings := by
  intro V _ G planar three d
  letI : NeZero d.n := ⟨by have := d.size; omega⟩
  intro i k
  obtain ⟨p,draw⟩ := planar
  let pin : ZMod d.n ↪ V := ⟨d.cycle i,d.inject i⟩
  have outer : Tutte.OuterCycle (Tutte.cutGraph G.graph pin k) (Tutte.diskPin G.graph pin k) := by
    by_cases outside : Tutte.HasExteriorRegion G.graph pin k p
    · exact Tutte.outer_of_exterior_region draw (d.next_edge i) outside
    · exact faces G three p draw d i k (Tutte.cutRegions draw (d.next_edge i)) outside
  let disk := Tutte.facialDiskOfOuter (pin := pin) (d.next_edge i) outer
  exact Tutte.component_drawing_of_tutte tutte G three ⟨d.cycle i,d.inject i⟩ d.size k disk

def PoleDrawings : Prop := ∀ {V : Type} [Fintype V] (G : Graph V), Planar G.graph → ThreeConnected G.graph →
  ∀ m (size : 3 ≤ m) (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m))),
    letI : NeZero m := ⟨by omega⟩
    o.partMarks → ∃ d : PoleDisks G m, d.poleMark = o.marks.corner ∧ d.equatorMark = o.marks.middle ∧
      ({d.north,d.south} : Set V) = Set.range (fun i => o.vertex (.inl i)) ∧
      Set.range d.equator = Set.range (fun j => o.vertex (.inr j))

def RingDrawings : Prop := ∀ {V : Type} [Fintype V] (G : Graph V), Planar G.graph → ThreeConnected G.graph →
  ∀ n (size : 3 ≤ n) (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)),
    letI : NeZero n := ⟨by omega⟩
    o.matchesSubdivision o.marks → ∃ d : RingDisks G n, d.marks = o.marks

def PolyhedralDrawings : Prop := ∀ {V : Type} [Fintype V] (G : Graph V), Planar G.graph → ThreeConnected G.graph →
  ∀ s k, admissible s k → ∀ o : Occurrence G (subdivision s.graph k),
    o.matchesSubdivision o.marks → ∃ d : Core.PolyhedralDisks G s k, d.marks = o.marks ∧ ∀ i, d.corners i = o.vertex (.inl i)

/-- Secciones 4–7, para cada pieza de la fuente, y cualquier candidato.
Las obligaciones geométricas se refieren únicamente a la fuente planar. -/
theorem triconnected_of_article_sections (kn : KieferNeuenClassification) (minor : ExcludesContactMinor)
    (tutte : CycleTutteDrawings) (poles : PoleDrawings) (ring : RingDrawings) (poly : PolyhedralDrawings) :
    TriconnectedPieces := by
  intro V W _ _ G H planar three
  have orbits : LiftsOrbits G H := by
    cases kn G planar three with
    | typeI root =>
      obtain ⟨a,discrete⟩ := root
      exact fun _ _ => orbit_of_injectiveRow (row_of_discreteAtRoot discrete)
    | cycles d => exact d.orbits H three (minor G planar) (tutte G planar three d)
    | poles m size model =>
      letI : NeZero m := ⟨by omega⟩
      obtain ⟨o⟩ := model
      obtain ⟨disk,_⟩ := poles G planar three m size o (pole_marks m size o)
      rcases disk.cases size three with mirror | plane
      · exact orbits_of_mirror_root mirror
      · exact orbits_of_plane_after_two plane
    | ring n size model =>
      letI : NeZero n := ⟨by omega⟩
      obtain ⟨o⟩ := model
      obtain ⟨disk,_⟩ := ring G planar three n size o (ring_marks n size o)
      exact orbits_of_mirror_root (disk.mirror size)
    | polyhedron s k allowed model =>
      obtain ⟨o⟩ := model
      obtain ⟨disk,_,_⟩ := poly G planar three s k allowed o (polyhedral_marks s k o)
      rcases disk.cases with mirror | ⟨_,frame⟩
      · exact orbits_of_mirror_root mirror
      · exact orbits_of_propagating_frame frame
  exact ⟨orbits.identifies,orbits⟩

/-- Composición final del artículo. Cada premisa abierta figura en el tipo. -/
theorem planarDimensionTwo_of_article (kiefer : Kiefer738Planar) (kn : KieferNeuenClassification)
    (minor : ForbidsK33Minor) (faces : CycleFacialDisks) (tutte : Tutte.RegularDiskTutte)
    (poles : PoleDrawings) (ring : RingDrawings) (poly : PolyhedralDrawings) : UncoloredPlanarDimensionTwo := by
  have exclude : ExcludesContactMinor := fun G planar h => minor G.graph planar (contact_minor h)
  exact ⟨kiefer (triconnected_of_article_sections kn exclude (cycle_drawings_of_tutte faces tutte) poles ring poly),
    one_does_not_identify_uncolored_planars⟩

/-- Primera frase del teorema principal, con su hipótesis sobre el histograma
estable y su conclusión en la notación de isomorfismo de grafos de mathlib. -/
theorem iso_of_stableHistogram (kiefer : Kiefer738Planar) (kn : KieferNeuenClassification)
    (minor : ForbidsK33Minor) (faces : CycleFacialDisks) (tutte : Tutte.RegularDiskTutte)
    (poles : PoleDrawings) (ring : RingDrawings) (poly : PolyhedralDrawings)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) :
    Nonempty (G ≃g H) :=
  (planarDimensionTwo_of_article kiefer kn minor faces tutte poles ring poly).1 G H planar
    ((twoEquivalent_iff_stableHistogram _ _).mpr same)

end PlanarWL.Article
