import PlanarWL.Article
import PlanarWL.KieferReduction
import PlanarWL.PlanarMinorClosure
import PlanarWL.OneColorClassification
import PlanarWL.FacialTriple
import PlanarWL.BipartiteMinorEuler
import PlanarWL.PlaneFacialCycles
import PlanarWL.AlternatingDiskPaths
import PlanarWL.WhitneyOriginalMap
import PlanarWL.PlaneDualContraction
import PlanarWL.FaryWood
import PlanarWL.RegularTutte
import PlanarWL.WeightedTutte
import PlanarWL.ConvexModels
import PlanarWL.IzmestievTheorem
import PlanarWL.CornerRelation
import PlanarWL.PoleConstruction
import PlanarWL.RingConnectivity
import PlanarWL.PolyhedralMirror
import PlanarWL.PolyhedralGluing
import PlanarWL.SingleGluing
import PlanarWL.PolyhedralAxialArcs
import PlanarWL.RingFacialSide
import PlanarWL.CornerStabilizers
import PlanarWL.RingPlaneMap

/-! Demostración de las secciones 3 a 7 del artículo. La identificación
usa el teorema ponderado de Tutte para grafos 3-conexos. -/

namespace PlanarWL.Article

/-- En los grafos sin colores del artículo, el isomorfismo que construye
la reducción por separadores da un isomorfismo de grafos simples. -/
theorem kiefer738Planar_of_minor_closure (closed : PlanarMinorClosure) : Kiefer738Planar := by
  intro pieces V W _ _ G H planar same
  obtain ⟨f⟩ := identifies_from_triconnected_pieces (M := @Planar) closed pieces (uncolored G) (uncolored H) planar same
  exact ⟨⟨f.bij,fun {x y} => (f.adj x y).symm⟩⟩

/-- Resultado 5. Reducción planar a la identificación y las órbitas de piezas 3-conexas. -/
theorem kiefer738Planar : Kiefer738Planar := kiefer738Planar_of_minor_closure planarMinorClosure

theorem kiefer738Planar_of_structure (_rigid : PairDetection.TwoColorCycleRigidity)
    (closed : PlanarMinorClosure) : Kiefer738Planar := kiefer738Planar_of_minor_closure closed

/-- Enunciados externos usados para un ciclo y sus componentes. Cada campo
se refiere a grafos o polígonos arbitrarios, sin hipótesis sobre colores. -/
structure PlaneTheorems : Prop where
  tutte : Tutte.BarycentricEmbedding
  excludesK33 : ForbidsK33Minor

/-- El corte de la sección 3. Se puede elegir como exterior la cara libre
de la componente para todo ciclo de la familia de tipo II. -/
theorem cycleFaces_of_jordan_fary (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace) :
    CycleFacialDisks := by
  intro V _ G _ p draw d i k
  dsimp only
  intro _ _
  letI : NeZero d.n := ⟨by have := d.size; omega⟩
  exact Tutte.cut_outer_of_jordan_fary jordan fary draw d.size (c := ⟨d.cycle i,d.inject i⟩) (d.next_edge i) k

/-- Sección 4. Dos vértices con igual color diagonal estable se corresponden
por un isomorfismo coloreado. Solo se exige planaridad a la fuente. -/
theorem TypeII.orbits_of_plane_theorems (books : PlaneTheorems)
    {V W : Type} [Fintype V] [Fintype W] {G : Graph V} (d : TypeII G) (H : Graph W)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) : LiftsOrbits G H :=
  d.orbits H three (fun contact => books.excludesK33 G.graph planar (contact_minor contact))
    (cycle_drawings_of_tutte (cycleFaces_of_jordan_fary Tutte.polygonJordan Tutte.faryWithChosenFace)
      (Tutte.regularDiskTutte_of_barycentric books.tutte) G planar three d)

structure PublishedResults : Prop extends PlaneTheorems where
  kiefer : Kiefer738Planar
  kieferNeuen : KieferNeuenClassification
  izmestiev : Core.IzmestievPolarVolume

/-- El Gram de las esquinas de una aparición clasificada es coherente en
el grafo ambiente. La única entrada externa de la sección 6.1 es el teorema
del volumen polar. -/
theorem cornerGram_of_polar_volume (izm : Core.IzmestievPolarVolume)
    {V : Type} [Fintype V] {G : Graph V} (s : Core.Solid) (k : ℕ) (o : Occurrence G (subdivision s.graph k)) :
    let p := s.cornerPoint o.corners
    Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)) := by
  obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
  have marks := polyhedral_marks s k o
  exact s.cornerPointGram hess o.corners o.marks o.cornerEdge marks.1 (o.cornerEdge_iff marks)

/-- La tabla del Gram de las esquinas se transporta de manera única a
cualquier candidato con el mismo histograma de 2-WL. -/
theorem cornerGram_on_candidate (izm : Core.IzmestievPolarVolume)
    {V W : Type} [Fintype V] [Fintype W] {G : Graph V} (H : Graph W)
    (s : Core.Solid) (k : ℕ) (o : Occurrence G (subdivision s.graph k)) (eqv : TwoEquivalent G H) :
    let p := s.cornerPoint o.corners
    ∃! B : Matrix W W ℝ, Agrees G H (fun x y => dot3 (p x) (p y)) B :=
  existsUnique_transport eqv (cornerGram_of_polar_volume izm s k o)

/-- Para la nube explícita de las secciones 6.2 y 7 se requiere un mismo
parámetro positivo que dé inyectividad y el transporte de las filas. -/
def PolyhedralPatches : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ s k, admissible s k →
  ∀ o : Occurrence G (subdivision s.graph k), ∃ t : ℝ, 0 < t ∧
    let p := s.cloud G o.corners o.marks (decide (k=2)) t
    Function.Injective p ∧ Core.PatchTransport G k p

theorem polyhedralDrawings_of_izmestiev (izm : Core.IzmestievPolarVolume)
    (patches : PolyhedralPatches) : PolyhedralDrawings := by
  intro V _ G planar three s k allowed o marks
  obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
  obtain ⟨t,positive,injective,transport⟩ := patches G planar three s k allowed o
  let d : Core.PolyhedralDisks G s k := ⟨o.corners,o.marks,o.cornerEdge,marks.1,o.cornerEdge_iff marks,
    hess,t,positive,injective,transport⟩
  exact ⟨d,rfl,fun _ => rfl⟩

/-- Reducción intermedia al anillo y a los parches poliédricos. -/
theorem planarDimensionTwo_relative (books : PublishedResults)
    (ring : RingDrawings) (patches : PolyhedralPatches) : UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_of_article books.kiefer books.kieferNeuen books.excludesK33
    (cycleFaces_of_jordan_fary Tutte.polygonJordan Tutte.faryWithChosenFace) (Tutte.regularDiskTutte_of_barycentric books.tutte)
    (pole_drawings_of_plane_theorems Tutte.polygonJordan Tutte.faryWithChosenFace (Tutte.regularDiskTutte_of_barycentric books.tutte) books.excludesK33)
    ring (polyhedralDrawings_of_izmestiev books.izmestiev patches)

theorem iso_of_stableHistogram_relative (books : PublishedResults)
    (ring : RingDrawings) (patches : PolyhedralPatches)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) :
    Nonempty (G ≃g H) :=
  (planarDimensionTwo_relative books ring patches).1 G H planar ((twoEquivalent_iff_stableHistogram _ _).mpr same)

open Filter
open scoped Topology

/-- Los contornos delimitan los lados de sus poligonales. El subgrafo de
cada lado, la extensión inyectiva de Tutte y el pegado se deducen en Lean. -/
def RingPatchGeometry : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ n (size : 3 ≤ n),
  ∀ o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2),
    letI : NeZero n := ⟨by omega⟩
    ∃ r : RingFaceIncidence o size, ∀ f (long : 3 ≤ (r.map.face f).length), r.toRingRegions.IsFacialSide long

theorem ring_drawings_of_patch_geometry (books : PlaneTheorems) (euler : BipartiteMinorEdgeBound)
    (tutte : Tutte.ConvexBarycentricEmbedding) (geometry : RingPatchGeometry) :
    RingDrawings := by
  intro V _ G planar three n size o
  letI : NeZero n := ⟨by omega⟩
  intro _
  obtain ⟨r,side⟩ := geometry G planar three n size o
  have excludes : ¬HasK33ContactModel G.graph := fun model => books.excludesK33 G.graph planar (contact_minor model)
  obtain ⟨d,faces,disks⟩ := r.geometry euler planar three excludes
    (fun f long => r.toRingRegions.faceCut_of_side Tutte.polygonJordan Tutte.faryWithChosenFace long (side f long))
  have near := d.injective_of_large_disks Tutte.polygonJordan Tutte.faryWithChosenFace (Tutte.regularDiskTutte_of_barycentric books.tutte)
    euler size planar three excludes faces (fun s => (disks s).some.injective d tutte size three)
  obtain ⟨t,inject,positive⟩ := (near.and self_mem_nhdsWithin).exists
  exact d.disks euler planar three size faces t positive inject

/-- En las subdivisiones simples y los tres núcleos de los caminos de
esquinas, la segunda alternativa solo usa la geometría de los rayos de
los clavos y las normales que contienen ambos extremos de un arco. -/
def PolyhedralRowGeometry {V : Type} [Fintype V] (G : Graph V) (F : Set V) (s : Core.Solid) (k : ℕ) (p : V → Point3) : Prop :=
  let rays := Core.MirrorPatch G p ∨ Core.PinRayArcCover G F p
  match k with
  | 0 => if s.usesCornerPaths then rays else Core.PatchTransport G 0 p
  | 1 => rays
  | _+2 => Core.MirrorPatch G p

/-- Enunciado intermedio de la sección 7. La inyectividad del dibujo de la
sección 6.2 se obtiene para todos los núcleos y subdivisiones admisibles. -/
def PolyhedralRowCases : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ s k, admissible s k → k≤1 →
  ∀ o : Occurrence G (subdivision s.graph k),
    ∃ᶠ t in 𝓝[>] (0 : ℝ), PolyhedralRowGeometry G (markedSet G o.marks.skeleton) s k
      (s.cloud G o.corners o.marks (decide (k=2)) t)

abbrev PolyhedralPatchGeometry := PolyhedralRowCases

/-- Los resultados geométricos utilizados en el artículo están demostrados. -/
structure PublishedDiskResults where

/-- Teorema ponderado de Tutte aplicado en la reducción al disco. -/
theorem PublishedDiskResults.weightedTutte (_books : PublishedDiskResults) : Tutte.ThreeConnectedWeightedTutte :=
  Tutte.threeConnectedWeightedTutte

/-- El catálogo y la clasificación del soporte de tipo III están demostrados. -/
theorem PublishedDiskResults.typeIIIShapes (_books : PublishedDiskResults) : KieferNeuenTypeIII :=
  kieferNeuenTypeIII

/-- Constructor compatible con las pruebas que suministraban el Tutte 3-conexo. -/
def PublishedDiskResults.of_weightedTutte : (tutte : Tutte.ThreeConnectedWeightedTutte) → PublishedDiskResults :=
  fun _ => {}

/-- El catálogo intrínseco de la sección 3 de Kiefer y Neuen y el teorema
ponderado de Tutte bastan para aplicar la identificación del artículo. -/
def PublishedDiskResults.of_catalogue (_catalogue : KieferNeuenComponentCatalogue)
    (tutte : Tutte.ThreeConnectedWeightedTutte) : PublishedDiskResults :=
  .of_weightedTutte tutte

/-- Teorema del hessiano de la sección 6.1 para los nueve modelos concretos. -/
theorem PublishedDiskResults.izmestiev (_books : PublishedDiskResults) : Core.IzmestievPolarVolume :=
  Core.izmestievPolarVolume

/-- El cierre por menores procede del dibujo de la contracción de cada arista. -/
theorem PublishedDiskResults.minorClosed (_books : PublishedDiskResults) : PlanarMinorClosure :=
  planarMinorClosure

/-- Especialización del lema 7.38 a la clase de los grafos planares. -/
theorem PublishedDiskResults.kiefer (_books : PublishedDiskResults) : Kiefer738Planar := kiefer738Planar

/-- El mapa facial del resultado 10 se obtiene del propio dibujo. -/
theorem PublishedDiskResults.facialCycles (_books : PublishedDiskResults) : Tutte.PlaneSubdivisionFaces :=
  Tutte.planeSubdivisionFaces

/-- En una cara del anillo, Jordan impide que dos caminos disjuntos tengan extremos alternados. -/
theorem PublishedDiskResults.alternatingPaths (_books : PublishedDiskResults) : Tutte.AlternatingDiskPaths :=
  Tutte.alternatingDiskPaths

/-- El contorno facial del resultado 12 expone una faceta del politopo del artículo. -/
theorem PublishedDiskResults.whitney (_books : PublishedDiskResults) : WhitneyPolyhedralFaces :=
  whitneyPolyhedralFaces

/-- El borrado de un camino de cada lente usa la contracción dual demostrada en el resultado 13. -/
theorem PublishedDiskResults.dualDeletion (_books : PublishedDiskResults) : Tutte.PlaneDualDeletion :=
  Tutte.planeDualDeletion

/-- Las caras distintas de los parches satisfacen el resultado 14 en el propio dibujo. -/
theorem PublishedDiskResults.facialIntersections (_books : PublishedDiskResults) : WhitneyFaceIntersections :=
  whitneyFaceIntersections

/-- Los parches del núcleo usan el mapa facial del dibujo original demostrado en el resultado 15. -/
theorem PublishedDiskResults.originalFaces (_books : PublishedDiskResults) : WhitneyOriginalFaces :=
  whitneyOriginalFaces

/-- Resultado 8 para un menor de la fuente planar, usando el cierre por
menores y el mapa facial del resultado 10. -/
theorem PublishedDiskResults.bipartiteEuler (books : PublishedDiskResults) : BipartiteMinorEdgeBound :=
  bipartiteMinorEdgeBound_of_euler books.minorClosed books.facialCycles

/-- La cota de Euler para los menores bipartitos excluye el menor K₃,₃
que producen los modelos de contacto del artículo. -/
theorem PublishedDiskResults.excludesK33 (books : PublishedDiskResults) : ForbidsK33Minor :=
  forbidsK33_of_bipartiteMinorEdgeBound books.bipartiteEuler

/-- El anillo exterior permite deducir el resultado 9 del teorema
ponderado para grafos 3-conexos. -/
theorem PublishedDiskResults.convexTutte (books : PublishedDiskResults) : Tutte.ConvexBarycentricEmbedding :=
  Tutte.convexBarycentricEmbedding_of_threeConnected books.weightedTutte

/-- El mismo teorema de Tutte proporciona los dibujos de los discos
regulares de la sección 3 y de los parches convexos de la sección 6. -/
theorem PublishedDiskResults.tutte (books : PublishedDiskResults) : Tutte.BarycentricEmbedding :=
  Tutte.barycentricEmbedding_of_convex books.convexTutte

/-- Los resortes de Tutte separan los colores de 1-WL tras individualizar la terna facial. -/
theorem PublishedDiskResults.facialTriple (books : PublishedDiskResults) : KieferNeuenFacialTriple :=
  kieferNeuenFacialTriple_of_barycentric books.tutte

/-- Clasificación del resultado 6 para la entrada con colores de arcos. -/
theorem PublishedDiskResults.kieferNeuen (books : PublishedDiskResults) : KieferNeuenClassification :=
  kieferNeuenClassification_of_published books.facialTriple books.facialCycles books.typeIIIShapes

theorem PublishedDiskResults.toPlaneTheorems (books : PublishedDiskResults) : PlaneTheorems :=
  ⟨books.tutte, books.excludesK33⟩

theorem PublishedDiskResults.toPublishedResults (books : PublishedDiskResults) : PublishedResults :=
  ⟨books.toPlaneTheorems, books.kiefer, books.kieferNeuen, books.izmestiev⟩

/-- Secciones 6.2 y 7 para todas las subdivisiones dobles admisibles,
incluidas ocupaciones arbitrarias de sus caras. -/
theorem double_drawings_of_plane_theorems (books : PublishedDiskResults)
    {V : Type} [Fintype V] {G : Graph V} {s : Core.Solid} (o : Occurrence G (subdivision s.graph 2))
    (allowed : admissible s 2) (planar : Planar G.graph) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let p := s.cloud G o.corners o.marks true t
      Function.Injective p ∧ Core.MirrorPatch G p := by
  have excluded : ¬HasK33ContactModel G.graph := fun model => books.excludesK33 G.graph planar (contact_minor model)
  have near := double_cloud_injective o allowed books.facialCycles Tutte.polygonJordan Tutte.faryWithChosenFace books.tutte books.convexTutte
    books.dualDeletion books.whitney books.facialIntersections planar three excluded
  filter_upwards [near,double_mirror_eventually o books.facialCycles Tutte.polygonJordan books.whitney books.izmestiev planar three]
    with t inject mirror using ⟨inject,mirror inject⟩

/-- Sección 6.2 completa. El mismo parámetro positivo separa todos los
vértices de cualquier aparición, incluidas sus componentes interiores. -/
theorem polyhedral_cloud_injective (books : PublishedDiskResults)
    {V : Type} [Fintype V] {G : Graph V} {s : Core.Solid} {k : ℕ} (o : Occurrence G (subdivision s.graph k))
    (allowed : admissible s k) (planar : Planar G.graph) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (s.cloud G o.corners o.marks (decide (k=2)) t) := by
  have exclude : ¬HasK33ContactModel G.graph := fun model => books.excludesK33 G.graph planar (contact_minor model)
  rcases k with _|(_|k)
  · have inject := original_cloud_injective o books.originalFaces Tutte.polygonJordan Tutte.faryWithChosenFace books.tutte books.convexTutte planar three exclude
    exact Eventually.of_forall (fun t => (o.cloud_unsubdivided t) ▸ inject)
  · exact single_cloud_injective o allowed books.facialCycles Tutte.polygonJordan Tutte.faryWithChosenFace books.tutte books.convexTutte
      books.whitney books.facialIntersections planar three exclude
  · have zero : k=0 := by cases s <;> simp only [admissible] at allowed <;> omega
    subst k
    exact (double_drawings_of_plane_theorems books o allowed planar three).mono (fun _ h => h.1)

theorem polyhedral_patches_of_patch_geometry (books : PublishedDiskResults) (geometry : PolyhedralPatchGeometry) : PolyhedralPatches := by
  intro V _ G planar three s k allowed o
  by_cases small : k≤1
  swap
  · have le : k≤2 := by cases s <;> simp only [admissible] at allowed <;> omega
    obtain rfl : k=2 := by omega
    obtain ⟨t,⟨inject,mirror⟩,positive⟩ := ((double_drawings_of_plane_theorems books o allowed planar three).and self_mem_nhdsWithin).exists
    exact ⟨t,positive,inject,Or.inl mirror⟩
  have transport := geometry G planar three s k allowed small o
  have near := polyhedral_cloud_injective books o allowed planar three
  obtain ⟨t,row,inject,positive⟩ := (transport.and_eventually (near.and self_mem_nhdsWithin)).exists
  refine ⟨t,positive,inject,?_⟩
  have notDouble : ¬k=2 := by omega
  have nz : ∀ x, s.cloud G o.corners o.marks (decide (k=2)) t x≠0 := by
    simpa only [notDouble,decide_false] using small_cloud_nonzero o small three books.facialCycles books.whitney books.originalFaces planar positive.le
  rcases k with _|(_|k)
  · by_cases uses : s.usesCornerPaths=true
    · simp only [PolyhedralRowGeometry,uses,ite_true] at row
      rcases row with mirror|rays
      · exact Or.inl mirror
      · exact o.corner_paths_transport uses inject nz rays
    · simpa only [PolyhedralRowGeometry,if_neg uses] using row
  · rcases row with mirror|rays
    · exact Or.inl mirror
    · exact o.simple_patch_transport positive inject nz rays
  · omega

theorem planarDimensionTwo_of_patch_geometry (books : PublishedDiskResults)
    (ring : RingPatchGeometry) (poly : PolyhedralPatchGeometry) : UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_relative books.toPublishedResults
    (ring_drawings_of_patch_geometry books.toPlaneTheorems books.bipartiteEuler books.convexTutte ring)
    (polyhedral_patches_of_patch_geometry books poly)

theorem ring_drawings_of_plane_theorems (books : PublishedDiskResults) : RingDrawings := by
  apply ring_drawings_of_patch_geometry books.toPlaneTheorems books.bipartiteEuler books.convexTutte
  intro V _ G planar _ n size o
  letI : NeZero n := ⟨by omega⟩
  exact ring_face_incidence_of_plane books.facialCycles books.alternatingPaths size planar o

/-- Las dos familias infinitas del tipo III se construyen a partir de la
bibliografía. Esta reducción compone ambas construcciones con el caso poliédrico. -/
theorem planarDimensionTwo_of_polyhedral_geometry (books : PublishedDiskResults) (poly : PolyhedralPatchGeometry) :
    UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_relative books.toPublishedResults (ring_drawings_of_plane_theorems books)
    (polyhedral_patches_of_patch_geometry books poly)

theorem iso_of_stableHistogram_of_polyhedral_geometry (books : PublishedDiskResults) (poly : PolyhedralPatchGeometry)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  (planarDimensionTwo_of_polyhedral_geometry books poly).1 G H planar ((twoEquivalent_iff_stableHistogram _ _).mpr same)

/-- Reducción de la identificación al transporte de las filas de la sección 7. -/
theorem iso_of_stableHistogram_of_polyhedral_rows (books : PublishedDiskResults) (rows : PolyhedralRowCases)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  iso_of_stableHistogram_of_polyhedral_geometry books rows G H planar same

/-- Sección 7, párrafos finales, para seis núcleos sin subdividir.
En ausencia de raíz especular se requiere una alineación que transporte
los colores de todos los arcos, para cualquier ocupación de sus caras. -/
def PolyhedralAxialCases : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ s : Core.Solid, s.usesCornerPaths=false →
  ∀ o : Occurrence G (subdivision s.graph 0),
    let p := s.cloud G o.corners o.marks false 0
    ¬Core.MirrorPatch G p → ∃ a, ∀ x y, G.graph.Adj x y → FrameArc G p a x y

theorem polyhedral_rows_of_axial_cases (books : PublishedDiskResults) (axial : PolyhedralAxialCases) : PolyhedralRowCases := by
  intro V _ G planar three s k allowed small o
  have notDouble : ¬k=2 := by omega
  have near := polyhedral_cloud_injective books o allowed planar three
  simp only [notDouble,decide_false] at near ⊢
  apply Filter.Eventually.frequently
  filter_upwards [near,self_mem_nhdsWithin] with t inject positive
  change 0<t at positive
  have covered := polyhedral_pin_ray_cover o small three books.facialCycles books.whitney books.originalFaces
    books.izmestiev planar positive inject
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · by_cases paths : s.usesCornerPaths=true
    · simpa only [PolyhedralRowGeometry,paths,ite_true] using covered
    · simp only [PolyhedralRowGeometry,if_neg paths]
      rw [o.cloud_unsubdivided t]
      by_cases mirror : Core.MirrorPatch G (s.cloud G o.corners o.marks false 0)
      · exact Or.inl mirror
      · obtain ⟨a,arcs⟩ := axial G planar three s (Bool.eq_false_iff.mpr paths) o mirror
        exact Or.inr ⟨by decide,a,small_cloud_nonzero o small three books.facialCycles books.whitney
          books.originalFaces planar le_rfl a,arcs⟩
  · exact covered

/-- Dos grafos simples finitos con iguales histogramas estables de 2-WL
son isomorfos cuando el primero es planar, bajo los teoremas previos y
el caso axial sin subdividir del artículo. -/
theorem iso_of_stableHistogram_of_axial_cases (books : PublishedDiskResults) (axial : PolyhedralAxialCases)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  iso_of_stableHistogram_of_polyhedral_rows books (polyhedral_rows_of_axial_cases books axial) G H planar same

/-- Párrafos finales de la sección 7. Una raíz común recupera los colores
de cada arista de los seis núcleos axiales, con todas sus ocupaciones. -/
theorem polyhedral_axial_cases_of_published (books : PublishedDiskResults) : PolyhedralAxialCases := by
  intro V _ G planar three s active o
  dsimp only
  intro noMirror
  have excluded : ¬HasK33ContactModel G.graph := fun model => books.excludesK33 G.graph planar (contact_minor model)
  have inject := original_cloud_injective o books.originalFaces Tutte.polygonJordan Tutte.faryWithChosenFace books.tutte books.convexTutte
    planar three excluded
  have nz := small_cloud_nonzero o (by decide) three books.facialCycles books.whitney books.originalFaces planar
    (t:=0) le_rfl
  obtain ⟨p,draw⟩ := planar
  have sub := original_skeleton o draw
  have embed : Drawing s.graph (p ∘ o.corners) := Tutte.restrict_drawing o.corners (fun h => sub.edges h) draw
  obtain ⟨m,⟨map⟩⟩ := books.originalFaces s.graph s.vertexMatrix s.polytopeModel.origin
    s.polytopeModel.vertices s.polytopeModel.edges _ embed
  exact ⟨axialAnchor o,axial_arcs_of_original_map o active three books.izmestiev inject nz noMirror draw map⟩

/-- Teorema de dimensión del artículo relativo a los resultados publicados. -/
theorem planarDimensionTwo_of_published (books : PublishedDiskResults) : UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_of_polyhedral_geometry books (polyhedral_rows_of_axial_cases books (polyhedral_axial_cases_of_published books))

/-- Si un grafo simple finito es planar, su histograma estable de 2-WL
determina su clase de isomorfismo entre todos los grafos simples finitos. -/
theorem iso_of_stableHistogram_of_published (books : PublishedDiskResults)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : Planar G) (same : stableHistogram (uncolored G)=stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  (planarDimensionTwo_of_published books).1 G H planar ((twoEquivalent_iff_stableHistogram _ _).mpr same)

/-- Identificación desde el catálogo intrínseco de un color de arista y
Tutte ponderado. La conexidad del soporte y su clasificación en el grafo
ambiente se deducen durante la demostración. -/
theorem iso_of_stableHistogram_of_catalogue (catalogue : KieferNeuenComponentCatalogue)
    (tutte : Tutte.ThreeConnectedWeightedTutte) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (planar : Planar G)
    (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  iso_of_stableHistogram_of_published (.of_catalogue catalogue tutte) G H planar same

/-- Dimensión WL de la clase de grafos planares finitos, suponiendo el
teorema ponderado de Tutte para grafos 3-conexos. -/
theorem planarDimensionTwo_of_weightedTutte (tutte : Tutte.ThreeConnectedWeightedTutte) : UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_of_published (.of_weightedTutte tutte)

/-- Un grafo planar finito queda identificado entre todos los grafos
simples finitos por el histograma estable de 2-WL, usando Tutte ponderado. -/
theorem iso_of_stableHistogram_of_weightedTutte (tutte : Tutte.ThreeConnectedWeightedTutte)
    {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (planar : Planar G)
    (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  iso_of_stableHistogram_of_published (.of_weightedTutte tutte) G H planar same

/-- La dimensión WL de la clase de grafos simples planares finitos es dos. -/
theorem planarDimensionTwo : UncoloredPlanarDimensionTwo :=
  planarDimensionTwo_of_published {}

/-- El histograma estable de 2-WL de un grafo planar identifica su clase de
isomorfismo entre todos los grafos simples finitos, con color inicial uniforme. -/
theorem iso_of_stableHistogram_of_planar {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (planar : Planar G)
    (same : stableHistogram (uncolored G) = stableHistogram (uncolored H)) : Nonempty (G ≃g H) :=
  planarDimensionTwo.1 G H planar ((twoEquivalent_iff_stableHistogram _ _).mpr same)

end PlanarWL.Article
