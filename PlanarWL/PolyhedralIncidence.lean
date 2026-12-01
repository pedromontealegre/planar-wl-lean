import PlanarWL.FacialAverages
import PlanarWL.PlaneDualDeletion

/-! Contracción simultánea de las lentes de la sección 6.2. Se retiene
el camino cero en cada haz. En el dual las aristas borradas forman
estrellas cuyas hojas son las lentes, de modo que dos caras grandes
distintas nunca se fusionan. -/

namespace PlanarWL.Article

open Core Tutte Filter PolyhedralPins
open scoped Classical Topology
variable {s : Solid} {V : Type} [Fintype V] {G : Graph V}
local notation "Ks" => subdivision s.graph 1
local notation "Kd" => subdivision s.graph 2
local notation "SingleNode" => Fin s.order ⊕ (s.graph.edgeSet × Fin 1)
local notation "DoubleNode" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

private def laneZero : (s.graph.edgeSet × Fin 1) ↪ (s.graph.edgeSet × Fin 2) where
  toFun w := (w.1,0)
  inj' _ _ h := Prod.ext (congrArg (fun w : s.graph.edgeSet × Fin 2 => w.1) h) (Subsingleton.elim _ _)

private theorem keep_edge (x y : SingleNode) :
    (Ks).Adj x y ↔ (Kd).Adj (Sum.map id laneZero x) (Sum.map id laneZero y) := by
  cases x <;> cases y <;> simp [subdivision,laneZero]

private theorem single_connected : (Ks).Preconnected := by
  have corners (a b : Fin s.order) : (Ks).Reachable (.inl a) (.inl b) := by
    have walk := (s.graph.reachable_iff_reflTransGen _ _).mp (s.preconnected a b)
    induction walk with
    | refl => exact .refl _
    | @tail i j _ edge ih =>
      let w : SingleNode := .inr (⟨s(i,j),edge⟩,0)
      exact ih.trans ((SimpleGraph.Adj.reachable (show (Ks).Adj (.inl i) w from Sym2.mem_mk_left ..)).trans
        (SimpleGraph.Adj.reachable (show (Ks).Adj w (.inl j) from Sym2.mem_mk_right ..)))
  have endpt (x : SingleNode) : ∃ i, (Ks).Reachable x (.inl i) := by
    obtain i|⟨e,k⟩ := x
    · exact ⟨i,.refl _⟩
    · obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
      have hit : a ∈ e.val := ends ▸ Sym2.mem_mk_left ..
      exact ⟨a,SimpleGraph.Adj.reachable (show (Ks).Adj (.inr (e,k)) (.inl a) from hit)⟩
  intro x y
  obtain ⟨i,hx⟩ := endpt x
  obtain ⟨j,hy⟩ := endpt y
  exact hx.trans ((corners i j).trans hy.symm)

/-- En la contracción dual la única arista borrada que toca la lente de
un haz la une a la cara grande de su intermedio uno. La etiqueta dada por
esa cara es constante en cada componente de las aristas duales borradas. -/
private theorem deleted_label {m : ℕ} {q : DoubleNode → ℝ × ℝ} (map : SubdivisionFaceMap Kd q m)
    (lens : s.graph.edgeSet → Fin m) (side : s.graph.edgeSet → Fin 2 ↪ Fin m)
    (rim : ∀ e w k, (map.face (lens e)).OnRim (.inr (w,k)) ↔ w=e)
    (inc : ∀ e k, side e k≠lens e ∧ (map.face (side e k)).OnRim (.inr (e,k))) :
    ∃ label : Fin m → Fin m, (∀ e k, label (side e k)=side e k) ∧
      ∀ i j, Relation.ReflTransGen (fun f g => ∃ w ∉ Set.range (laneZero (s:=s)),
        (map.face f).OnRim (.inr w) ∧ (map.face g).OnRim (.inr w)) i j → label i=label j := by
  have unique : Function.Injective lens := by
    intro e w same
    have belongs := (rim e e 1).mpr rfl
    rw [same] at belongs
    exact (rim w e 1).mp belongs
  have outside (e k) : ¬ ∃ w, lens w=side e k := by
    rintro ⟨w,eq⟩
    have h := (inc e k).2
    rw [←eq] at h
    exact (inc e k).1 ((rim w e k).mp h ▸ eq.symm)
  let label (i : Fin m) := if h : ∃ w, lens w=i then side h.choose 1 else i
  have big (e k) : label (side e k)=side e k := by simp only [label,dif_neg (outside e k)]
  have small (e) : label (lens e)=side e 1 := by
    have h : ∃ w, lens w=lens e := ⟨e,rfl⟩
    simp only [label,dif_pos h,unique h.choose_spec]
  have value (i e) (atI : (map.face i).OnRim (.inr (e,1))) : label i=side e 1 := by
    let F := Finset.univ.filter fun j => (map.face j).OnRim (.inr (e,(1:Fin 2)))
    have mem (j) : j ∈ F ↔ (map.face j).OnRim (.inr (e,1)) := by simp [F]
    have both : {lens e,side e 1} ⊆ F := Finset.insert_subset_iff.mpr
      ⟨(mem _).mpr ((rim e e 1).mpr rfl),Finset.singleton_subset_iff.mpr ((mem _).mpr (inc e 1).2)⟩
    have list : F={lens e,side e 1} := Eq.symm (Finset.eq_of_subset_of_card_le both (by
      rw [Finset.card_pair (inc e 1).1.symm]; exact (map.twice (e,1)).le))
    have inside := (mem i).mpr atI
    rw [list,Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with rfl|rfl
    · exact small e
    · exact big e 1
  refine ⟨label,big,?_⟩
  intro i j path
  induction path with
  | refl => rfl
  | @tail j l _ edge ih =>
    obtain ⟨⟨e,k⟩,off,left,right⟩ := edge
    have isOne : k=1 := by
      fin_cases k
      · exact (off ⟨(e,0),rfl⟩).elim
      · rfl
    subst k
    exact ih.trans ((value j e left).trans (value l e right).symm)

/-- Dos caras grandes distintas permanecen distintas al borrar simultáneamente
un camino por arista. En el mapa poliédrico obtenido no pueden compartir
tres esquinas originales. -/
theorem double_distinct_face_corners {m : ℕ} {p : DoubleNode → ℝ × ℝ} (draw : Drawing Kd p)
    (map : SubdivisionFaceMap Kd p m) (dual : PlaneDualDeletion) (whitney : WhitneyFaceIntersections)
    (lens : s.graph.edgeSet → Fin m) (side : s.graph.edgeSet → Fin 2 ↪ Fin m)
    (rim : ∀ e w k, (map.face (lens e)).OnRim (.inr (w,k)) ↔ w=e)
    (inc : ∀ e k, side e k≠lens e ∧ (map.face (side e k)).OnRim (.inr (e,k))) :
    ∀ e k w l, side e k≠side w l →
      let shared := fun i => (map.face (side e k)).OnRim (.inl i) ∧ (map.face (side w l)).OnRim (.inl i)
      ∀ a b, a≠b → shared a → shared b → ∀ i, shared i → i=a ∨ i=b := by
  let incl := Sum.map (id : Fin s.order → _) (laneZero (s:=s))
  let q := p ∘ incl
  let T := drawingTrace Ks q
  have one : Function.Injective incl := Sum.map_injective.mpr ⟨Function.injective_id,laneZero.injective⟩
  have drawn : Drawing Ks q := restrict_drawing ⟨incl,one⟩ (fun {x y} h => (keep_edge x y).mp h) draw
  have trace : T ⊆ drawingTrace Kd p := by
    rintro z (⟨x,rfl⟩|⟨x,y,xy,on⟩)
    · exact Or.inl ⟨incl x,rfl⟩
    · exact Or.inr ⟨incl x,incl y,(keep_edge x y).mp xy,on⟩
  have anchor (i : Fin m) : ∃ z ∉ drawingTrace Kd p,
      map.region i=connectedComponentIn (drawingTrace Kd p)ᶜ z := by
    let f := map.face i
    obtain ⟨z,out,region,_⟩ := map.side i (by have := f.two; omega : 3 ≤ f.length*2) f.rim f.rim_step f.rim_range
    exact ⟨z,out,region⟩
  choose z off atZ using anchor
  let R (i : Fin m) := connectedComponentIn Tᶜ (z i)
  have inRegion (i) : z i ∈ map.region i := atZ i ▸ mem_connectedComponentIn (off i)
  have corner (i b) (on : (map.face i).OnRim (.inl b)) : q (.inl b) ∈ frontier (R i) := by
    have original := (map.boundary i _).mpr on
    have nested : map.region i ⊆ R i := by
      rw [atZ]; exact connectedComponentIn_mono _ (Set.compl_subset_compl.mpr trace)
    exact ⟨closure_mono nested original.1,
      fun h => connectedComponentIn_subset _ _ (interior_subset h) (Or.inl ⟨.inl b,rfl⟩)⟩
  have mid (w : s.graph.edgeSet × Fin 2) : ∃ a b : Fin s.order, a≠b ∧ ∀ v, (Kd).Adj (.inr w) (.inl v) ↔ v=a ∨ v=b := by
    obtain ⟨a,b,ends⟩ : ∃ a b, w.1.val=s(a,b) := Sym2.inductionOn w.1.val fun a b => ⟨a,b,rfl⟩
    have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ w.1.property)
    exact ⟨a,b,edge.ne,fun v => by change v ∈ w.1.val ↔ _; rw [ends,Sym2.mem_iff]⟩
  have paths := dual Kd p draw (fun _ _ h => (by decide : (2:ℕ)≠0) h.1) (fun _ _ => id) mid
    map laneZero Ks single_connected keep_edge
  obtain ⟨label,large,equal⟩ := deleted_label map lens side rim inc
  intro e k w l distinct shared a b ne ha hb i hi
  have diff : R (side e k) ≠ R (side w l) := by
    intro same
    have eq := equal _ _ (paths _ _ _ _ (inRegion _) (inRegion _) same)
    rw [large,large] at eq
    exact distinct eq
  apply whitney s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges
    q drawn _ (fun h => off _ (trace h)) _ (fun h => off _ (trace h)) diff a b ne
  · exact ⟨corner _ _ ha.1,corner _ _ ha.2⟩
  · exact ⟨corner _ _ hb.1,corner _ _ hb.2⟩
  · exact ⟨corner _ _ hi.1,corner _ _ hi.2⟩

/-- Las dos caras grandes de cada haz permanecen distintas en el mismo
dibujo de la subdivisión simple. Allí las únicas esquinas que comparten
son los extremos del haz. -/
theorem double_sides_intersection {m : ℕ} {p : DoubleNode → ℝ × ℝ} (draw : Drawing Kd p)
    (map : SubdivisionFaceMap Kd p m) (dual : PlaneDualDeletion) (whitney : WhitneyFaceIntersections)
    (lens : s.graph.edgeSet → Fin m) (side : s.graph.edgeSet → Fin 2 ↪ Fin m)
    (rim : ∀ e w k, (map.face (lens e)).OnRim (.inr (w,k)) ↔ w=e)
    (inc : ∀ e k, side e k≠lens e ∧ (map.face (side e k)).OnRim (.inr (e,k))) :
    ∀ e i, (map.face (side e 0)).OnRim (.inl i) → (map.face (side e 1)).OnRim (.inl i) → i ∈ e.val := by
  intro e i left right
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
  have shared (v : Fin s.order) (hv : v ∈ e.val) :=
    And.intro (ends_on_rim _ e (inc e 0).2 v hv) (ends_on_rim _ e (inc e 1).2 v hv)
  have chooseEnds := double_distinct_face_corners draw map dual whitney lens side rim inc e 0 e 1
    ((side e).injective.ne (by decide)) a b edge.ne (shared a (ends ▸ Sym2.mem_mk_left ..))
    (shared b (ends ▸ Sym2.mem_mk_right ..)) i ⟨left,right⟩
  rw [ends,Sym2.mem_iff]
  exact chooseEnds

/-- Los cuatro clavos de cada lente de una aparición arbitraria son
afínmente independientes para todos los parámetros positivos suficientemente
pequeños. La conclusión usa las dos caras del mismo mapa contraído. -/
theorem double_lens_independent (o : Occurrence G Kd) (faces : PlaneSubdivisionFaces) (jordan : PolygonJordan)
    (dual : PlaneDualDeletion) (whitney : WhitneyPolyhedralFaces) (intersections : WhitneyFaceIntersections)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (e : s.graph.edgeSet) (a b : Fin s.order), e.val=s(a,b) →
      let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
      AffineIndependent ℝ ![s.vertexMatrix a,s.vertexMatrix b,P (o.midVertex (e,0)),P (o.midVertex (e,1))] := by
  obtain ⟨p,draw⟩ := planar
  have sub : Drawing Kd (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  obtain ⟨m,map,data⟩ := double_contact_faces o faces jordan draw three
  have ends (e : s.graph.edgeSet) : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  choose a b ab using ends
  choose lens side sides using fun (e : s.graph.edgeSet) => data e (a e) (b e) (ab e)
  have inc e k := (sides e).2.1 k
  have common := double_sides_intersection sub map dual intersections lens side
    (fun e w k => ((sides e).1 _).trans (lens_middle e (ab e) w k)) inc
  apply eventually_all.mpr
  intro e
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases eq : e.val=s(i,j)
  swap
  · exact Eventually.of_forall (fun _ h => (eq h).elim)
  let f (k) := map.face (side e k)
  have contacts (k x) (hx : 0 < outsideBundle G o.marks (o.midVertex (e,k)) x) :
      ∃ z, o.vertex z=x ∧ (f k).OnRim z ∧ z ∉ Set.range (lensRim e eq) := by
    obtain ⟨z,h,on,away⟩ := (sides e).2.2 k x hx
    refine ⟨z,h,on,fun hit => away ?_⟩
    obtain c|⟨w,l⟩ := z
    · exact (lens_corner e (ab e)).mpr ((lens_corner e eq).mp hit)
    · exact (lens_middle e (ab e) w l).mpr ((lens_middle e eq w l).mp hit)
  have exposed (k) : ExposedCorners s.vertexMatrix (Set.range (f k).corner) := by
    have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
    have sum := o.outsideBundle_positive (polyhedral_marks s 2 o) size three (e,k)
    obtain ⟨x,hx⟩ : ∃ x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x := by
      by_contra! none
      exact (not_le_of_gt sum) (Finset.sum_nonpos fun x _ => none x)
    obtain ⟨z,_,on,away⟩ := contacts k x hx
    exact double_face_exposed whitney sub map _ (long_of_outside o (f k) e eq (inc e k).2 on away)
  filter_upwards [double_lens_of_common_edge o three e eq f (fun k => (inc e k).2) contacts exposed (common e)] with t good
  exact fun _ => good

/-- Clavos del haz de una arista original. El conjunto contiene sus dos
esquinas y todos sus intermedios. -/
def Occurrence.edgePins {k : ℕ} (o : Occurrence G (subdivision s.graph k)) (e : s.graph.edgeSet) : Set V :=
  o.vertex '' {z | match z with
    | .inl i => i ∈ e.val
    | .inr w => w.1=e}

/-- Los dos soportes de primer impacto están en una arista original. -/
def Occurrence.CommonEdgeSupport {k : ℕ} (o : Occurrence G (subdivision s.graph k)) (x y : V) : Prop :=
  ∃ e, ∀ u, 0 < boundaryWeights G (markedSet G o.marks.skeleton) x u ∨
    0 < boundaryWeights G (markedSet G o.marks.skeleton) y u → u ∈ o.edgePins e

/-- La independencia afín en el soporte de dos filas conserva su
separación al pasar de las medidas al dibujo tridimensional. -/
theorem separates_at_pins {k : ℕ} (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ)
    {I : Type} (pin : I → V) (on : ∀ i, pin i ∈ markedSet G o.marks.skeleton)
    (aff : AffineIndependent ℝ (fun i => coordinateMatrix (s.cloud G o.corners o.marks double t) (pin i)))
    (three : ThreeConnected G.graph) (rows : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton)))
    {x y : V} (ne : x≠y)
    (support : ∀ u, 0<boundaryWeights G (markedSet G o.marks.skeleton) x u ∨ 0<boundaryWeights G (markedSet G o.marks.skeleton) y u →
      u ∈ Set.range pin) : s.cloud G o.corners o.marks double t x≠s.cloud G o.corners o.marks double t y := by
  let F := markedSet G o.marks.skeleton
  let raw := coefficients G o.marks double t * coordinateMatrix (s.cornerPoint o.corners)
  let P := coordinateMatrix (s.cloud G o.corners o.marks double t)
  let idx (u : Set.range pin) := u.property.choose
  have inv (u : Set.range pin) : pin (idx u)=u.val := u.property.choose_spec
  let emb : Set.range pin ↪ I := ⟨idx,fun u v h => Subtype.ext ((inv u).symm.trans ((congrArg pin h).trans (inv v)))⟩
  have reindex : (fun v : Set.range pin => raw v.val)=(fun i => P (pin i)) ∘ emb := by
    funext v
    change raw v.val=P (pin (idx v))
    rw [←inv v]
    exact funext (fun c => (cloud_at_pin o double t (on _) c).symm)
  have independent : AffineIndependent ℝ (fun v : Set.range pin => raw v.val) := by
    rw [reindex]; exact aff.comp_embedding emb
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have marked : o.corners 0 ∈ F := Or.inl ((polyhedral_marks s k o).1 _ |>.mpr ⟨0,rfl⟩)
  have reaches (v : V) : ∃ u ∈ F, G.graph.Reachable v u := ⟨_,marked,G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  intro equal
  have coords : P x=P y := congrArg (fun v : Point3 => ![v.1,v.2.1,v.2.2]) equal
  change coordinateMatrix _ x=coordinateMatrix _ y at coords
  rw [cloud_as_harmonic,cloud_as_harmonic] at coords
  exact ne (harmonicPlacement_separates raw independent reaches rows support coords)

/-- En una arista doble la independencia de los clavos conserva la distinción
de las filas de primer impacto, incluso para vértices interiores de dos
parches diferentes. -/
theorem double_separates_on_edge (o : Occurrence G Kd) (rows : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton)))
    (three : ThreeConnected G.graph) {x y : V} (ne : x≠y) (support : o.CommonEdgeSupport x y) {t : ℝ}
    (indep : ∀ (e : s.graph.edgeSet) (a b : Fin s.order), e.val=s(a,b) →
      let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
      AffineIndependent ℝ ![s.vertexMatrix a,s.vertexMatrix b,P (o.midVertex (e,0)),P (o.midVertex (e,1))]) :
    s.cloud G o.corners o.marks true t x ≠ s.cloud G o.corners o.marks true t y := by
  obtain ⟨e,within⟩ := support
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  let pin : Fin 4 → V := ![o.corners a,o.corners b,o.midVertex (e,0),o.midVertex (e,1)]
  have member : o.edgePins e ⊆ Set.range pin := by
    rintro _ ⟨i|⟨w,k⟩,h,rfl⟩
    · change i ∈ e.val at h
      rw [ends,Sym2.mem_iff] at h
      rcases h with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · change w=e at h
      subst w
      fin_cases k
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
  have atCorner (c) : P (o.corners c)=s.vertexMatrix c := by
    funext j; fin_cases j <;> simp [P,coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]
  have inF (z) : o.vertex z ∈ markedSet G o.marks.skeleton := by
    rw [o.subdivision_support (polyhedral_marks s 2 o)]; exact ⟨z,rfl⟩
  have align : (fun i => P (pin i)) = (![s.vertexMatrix a,s.vertexMatrix b,P (o.midVertex (e,0)),P (o.midVertex (e,1))] : Fin 4 → Lens.Vec) := by
    funext i; fin_cases i
    · exact atCorner a
    · exact atCorner b
    · rfl
    · rfl
  exact separates_at_pins o true t pin (fun j => by fin_cases j <;> exact inF _)
    (align ▸ indep e a b ends) three rows ne (fun u h => member (within u h))

end PlanarWL.Article
