import PlanarWL.SpaceGram

/-! Raíces fuera del plano ecuatorial y transporte de filas por dos marcas,
en las secciones 4, 5 y 7 del manuscrito. -/

namespace PlanarWL
variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

private def horizontalSize (a : Point3) := a.1^2 + a.2.1^2
private noncomputable def verticalFrame (a x : Point3) : Point3 :=
  (a.1*x.1 + a.2.1*x.2.1, Real.sqrt (horizontalSize a) * x.2.2, a.1*x.2.1 - a.2.1*x.1)

private theorem frame_dot (a x y : Point3) :
    dot3 (verticalFrame a x) (verticalFrame a y) = horizontalSize a * dot3 x y := by
  have square := Real.sq_sqrt (add_nonneg (sq_nonneg a.1) (sq_nonneg a.2.1))
  unfold dot3 verticalFrame horizontalSize
  dsimp
  linear_combination (x.2.2 * y.2.2) * square

private theorem test_points {u v : Point3} (eq : ∀ t, dot3 u t = dot3 v t) : u = v :=
  Prod.ext (by simpa [dot3] using eq (1,0,0))
    (Prod.ext (by simpa [dot3] using eq (0,1,0)) (by simpa [dot3] using eq (0,0,1)))

/-- El Gram total y el producto de alturas son observables por separado.
Una raíz con altura y proyección horizontal no nulas deja en cada fibra
solo la ambigüedad de la reflexión en el plano vertical de la raíz. -/
theorem mirror_root_of_layers (p : V → Point3) (ip : Function.Injective p)
    (total : Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)))
    (vertical : Agrees G G (fun i j => (p i).2.2 * (p j).2.2) (fun i j => (p i).2.2 * (p j).2.2))
    (a : V) (height : (p a).2.2 ≠ 0) (projected : (p a).1 ≠ 0 ∨ (p a).2.1 ≠ 0) : HasMirrorRoot G := by
  let q := fun x => verticalFrame (p a) (p x)
  have nz : horizontalSize (p a) ≠ 0 := by
    rcases projected with h | h <;> unfold horizontalSize <;>
      nlinarith [sq_pos_of_ne_zero h,sq_nonneg (p a).1,sq_nonneg (p a).2.1]
  have jq : Function.Injective q := by
    intro x y h
    apply ip
    apply test_points
    intro t
    apply mul_left_cancel₀ nz
    rw [← frame_dot,← frame_dot]
    exact congrArg (fun v => dot3 v (verticalFrame (p a) t)) h
  have cq : Agrees G G (fun i j => dot3 (q i) (q j)) (fun i j => dot3 (q i) (q j)) := by
    intro i j k l pair
    simp only [q,frame_dot,total pair]
  refine ⟨a,q,?_,jq,cq,?_⟩
  · intro zero
    apply nz
    simpa [q,verticalFrame,horizontalSize,pow_two] using congrArg Prod.fst zero
  · intro x y pair
    have xx : dot3 (q x) (q x) = dot3 (q y) (q y) := cq (profile_right_endpoint (profile_reverse pair))
    have zz : (p x).2.2 = (p y).2.2 := mul_right_cancel₀ height (vertical pair)
    have dot : dot3 (p x) (p a) = dot3 (p y) (p a) := total pair
    have first : (q x).1 = (q y).1 := by
      change _ * _ + _ * _ = _ * _ + _ * _
      unfold dot3 at dot
      rw [zz] at dot
      linarith only [dot]
    have second : (q x).2.1 = (q y).2.1 := congrArg (Real.sqrt (horizontalSize (p a)) * ·) zz
    have last : (q x).2.2^2 = (q y).2.2^2 := by
      unfold dot3 at xx
      rw [first,second] at xx
      linarith only [xx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp last with hy | hy
    · exact Or.inl (Prod.ext first (Prod.ext second hy))
    · exact Or.inr (Prod.ext first (Prod.ext second hy))

private theorem unique_on_axis {a b v : Point3} (ha : a ≠ 0) (axis : RowFrame.minor a b = 0)
    (av : dot3 a v = dot3 a b) (vv : dot3 v v = dot3 b b) : v = b := by
  have other : RowFrame.minor a v = 0 := by simpa only [RowFrame.minor,av,vv] using axis
  apply test_points
  intro t
  apply mul_left_cancel₀ (RowFrame.self_pos ha).ne'
  rw [RowFrame.dot_on_axis other,RowFrame.dot_on_axis axis,av]

theorem column_of_collinear {p : V → Point3} (ip : Function.Injective p)
    (coh : Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)))
    {a b : V} (ha : p a ≠ 0) (axis : RowFrame.minor (p a) (p b) = 0)
    {e : V ≃ W} (column : Column G H e a) : Column G H e b :=
  column_of_singleton column (fun _ same => ip (unique_on_axis ha axis (coh (profile_reverse same))
    (coh (profile_right_endpoint (profile_reverse same)))))

theorem pair_of_collinear {p : V → Point3} {q : W → Point3} (ip : Function.Injective p)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {e : V ≃ W} (aligned : ∀ i j, dot3 (p i) (p j) = dot3 (q (e i)) (q (e j)))
    {a b : V} (diag : profile G a a = profile H (e a) (e a)) (ha : p a ≠ 0)
    (axis : RowFrame.minor (p a) (p b) = 0) : profile G a b = profile H (e a) (e b) := by
  obtain ⟨f,hf⟩ := match_witnesses diag
  obtain ⟨v,hv⟩ := f.surjective (e b)
  have same := (hf v).1
  rw [hv] at same
  obtain rfl := ip (unique_on_axis ha axis ((coh same).trans (aligned a b).symm)
    ((coh (profile_right_endpoint same)).trans (aligned b b).symm))
  exact same

/-- El grupo considerado conserva el Gram de origen y todos los colores de
la diagonal. Basta que el estabilizador de las dos marcas sea trivial. -/
def FixesOnlyIdentity (G : Graph V) (p : V → Point3) (a b : V) : Prop :=
  ∀ k : V ≃ V, k a = a → k b = b →
    (∀ i, profile G i i = profile G (k i) (k i)) →
    (∀ i j, dot3 (p i) (p j) = dot3 (p (k i)) (p (k j))) → ∀ i, k i = i

theorem column_of_trivial_stabilizer {p : V → Point3} {q : W → Point3}
    (ip : Function.Injective p) (iq : Function.Injective q)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {e : V ≃ W} (aligned : ∀ i j, dot3 (p i) (p j) = dot3 (q (e i)) (q (e j)))
    {a b : V} (hb : p b ≠ 0) (col : Column G H e a) (rigid : FixesOnlyIdentity G p a b) :
    Column G H e b := by
  obtain ⟨f,fb,fa,row,gram⟩ := row_gram_alignment ip iq coh hb (col b)
  let k := f.trans e.symm
  have ek (i) : e (k i) = f i := e.apply_symm_apply _
  have dg (i) : profile G i i = profile H (e i) (e i) := profile_right_endpoint (profile_reverse (col i))
  have df (i) : profile G i i = profile H (f i) (f i) := profile_right_endpoint (profile_reverse (row i))
  have idk := rigid k (by simp [k,fa]) (by simp [k,fb])
    (fun i => (df i).trans (by simpa only [ek] using (dg (k i)).symm))
    (fun i j => (gram i j).trans (by simpa only [ek] using (aligned (k i) (k j)).symm))
  have equal (i) : f i = e i := (ek i).symm.trans (congrArg e (idk i))
  exact fun i => by simpa only [equal] using row i

/-- Si las isometrías que fijan dos marcas dejan invariante el color del
arco considerado, se transporta ese arco aunque el estabilizador sea grande. -/
theorem pair_of_stabilizer {p : V → Point3} {q : W → Point3}
    (ip : Function.Injective p) (iq : Function.Injective q)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {e : V ≃ W} (aligned : ∀ i j, dot3 (p i) (p j) = dot3 (q (e i)) (q (e j)))
    (diag : ∀ i, profile G i i = profile H (e i) (e i))
    {a x y : V} (hx : p x ≠ 0) (mark : profile G x a = profile H (e x) (e a))
    (fixed : ∀ k : V ≃ V, k a = a → k x = x → (∀ i, profile G i i = profile G (k i) (k i)) →
      (∀ i j, dot3 (p i) (p j) = dot3 (p (k i)) (p (k j))) → profile G x (k y) = profile G x y) :
    profile G x y = profile H (e x) (e y) := by
  obtain ⟨f,fx,fa,row,gram⟩ := row_gram_alignment ip iq coh hx mark
  let k := e.trans f.symm
  have fk (i) : f (k i) = e i := f.apply_symm_apply _
  have df (i) : profile G i i = profile H (f i) (f i) := profile_right_endpoint (profile_reverse (row i))
  have eq := fixed k (f.injective ((fk a).trans fa.symm)) (f.injective ((fk x).trans fx.symm))
    (fun i => (diag i).trans (by simpa only [fk] using (df (k i)).symm))
    (fun i j => (aligned i j).trans (by simpa only [fk] using (gram (k i) (k j)).symm))
  exact eq.symm.trans (by simpa only [fx,fk] using profile_reverse (row (k y)))

/-- Una biyección que conserva los arcos del origen conserva también las
ausencias de aristas si ambos grafos son 2-WL equivalentes. -/
theorem iso_of_source_edge_colors (e : V ≃ W) (eqv : TwoEquivalent G H)
    (vertices : ∀ x, G.vertex x = H.vertex (e x))
    (arcs : ∀ x y, G.graph.Adj x y → G.edge x y = H.edge (e x) (e y)) :
    ∃ f : Iso G H, f.bij = e := by
  classical
  let A := Finset.univ.filter (fun t : V × V => G.graph.Adj t.1 t.2)
  let B := Finset.univ.filter (fun t : V × V => H.graph.Adj (e t.1) (e t.2))
  have inA (t : V × V) : t ∈ A ↔ G.graph.Adj t.1 t.2 := by simp [A]
  have inB (t : V × V) : t ∈ B ↔ H.graph.Adj (e t.1) (e t.2) := by simp [B]
  have subset : A ⊆ B := by
    intro t ht
    have adj := (inA t).mp ht
    apply (inB t).mpr
    rw [H.adj_iff_edge,← arcs t.1 t.2 adj,← G.adj_iff_edge]
    exact adj
  obtain ⟨f,hf⟩ := twoEquivalent_iff.mp eqv
  let g := f.trans (e.prodCongr e).symm
  have member (t : V × V) : t ∈ A ↔ g t ∈ B := by
    rw [inA,inB]
    simpa [g] using adj_of_atom (profile_atom (hf t))
  have card := Fintype.card_congr (g.subtypeEquiv (p := (· ∈ A)) (q := (· ∈ B)) member)
  have same : A = B := Finset.eq_of_subset_of_card_le subset (by simpa only [Fintype.card_coe] using card.ge)
  refine ⟨⟨e,vertices,fun x y => ?_⟩,rfl⟩
  by_cases h : G.graph.Adj x y
  · exact arcs x y h
  · have noH : ¬H.graph.Adj (e x) (e y) :=
      fun hh => h ((inA (x,y)).mp (same.symm ▸ (inB (x,y)).mpr hh))
    simp [Graph.edge,h,noH]

theorem iso_of_source_arcs (e : V ≃ W) (eqv : TwoEquivalent G H)
    (vertices : ∀ x, G.vertex x = H.vertex (e x))
    (arcs : ∀ x y, G.graph.Adj x y → profile G x y = profile H (e x) (e y)) :
    ∃ f : Iso G H, f.bij = e := iso_of_source_edge_colors e eqv vertices
      (fun x y h => congrArg Atom.edge (profile_atom (arcs x y h)))

def CoversEdges (G : SimpleGraph V) (S : Set V) : Prop := ∀ x y, G.Adj x y → x ∈ S ∨ y ∈ S

/-- Los dos vértices de una cubierta pueden elegirse solo en el origen.
También sirve un ciclo visible que toque todas las aristas. -/
def HasCoveringColumns (G : Graph V) : Prop :=
  (∃ a b : V, CoversEdges G.graph {a,b}) ∨
    ∃ r p, CycleTrace G r p ∧ CoversEdges G.graph (Set.range p)

theorem orbits_of_covering_columns (cover : HasCoveringColumns G) : LiftsOrbits G H := by
  intro z w diag
  have glue (e : V ≃ W) (ez : e z = w) {S : Set V} (s : S) (edges : CoversEdges G.graph S)
      (columns : ∀ a ∈ S, Column G H e a) : ∃ f : Iso G H, f.bij z = w := by
    obtain ⟨f,hf⟩ := iso_of_source_arcs e (twoEquivalent_of_diagonal diag)
      (fun x => congrArg Atom.source (profile_atom (columns s s.property x))) (by
        intro x y adj
        rcases edges x y adj with hx | hy
        · exact profile_reverse (columns x hx y)
        · exact columns y hy x)
    exact ⟨f,hf ▸ ez⟩
  rcases cover with ⟨a,b,edges⟩ | ⟨r,p,trace,edges⟩
  · obtain ⟨e,ez,ca,cb⟩ := align_two_columns a b diag
    apply glue e ez ⟨a,Set.mem_insert _ _⟩ edges
    rintro x (hx | hx)
    · exact hx ▸ ca
    · exact (Set.mem_singleton_iff.mp hx) ▸ cb
  · obtain ⟨e,ez,zero,one⟩ := align_two_columns (p 0) (p 1) diag
    apply glue e ez (S := Set.range p) ⟨p 0,0,rfl⟩ edges
    rintro _ ⟨i,rfl⟩
    exact cycle_columns trace zero one i

def FrameStep (G : Graph V) (p : V → Point3) (a b : V) : Prop :=
  (p a ≠ 0 ∧ RowFrame.minor (p a) (p b) = 0) ∨ (p b ≠ 0 ∧ FixesOnlyIdentity G p a b)

/-- Columnas alcanzables desde una raíz. En una subdivisión simple también
se pueden recuperar de una vez las esquinas a partir de los intermedios. -/
inductive FrameColumn (G : Graph V) (p : V → Point3) (a : V) : V → Prop
  | root : FrameColumn G p a a
  | step {u v} : FrameColumn G p a u → FrameStep G p u v → FrameColumn G p a v
  | corners (B : Set V) (core : SimpleGraph B) (connected : core.Preconnected) (vis : StableColor → Prop)
      (mid : (u v : B) → core.Adj u v → V)
      (known : ∀ u v edge, FrameColumn G p a (mid u v edge))
      (ends : ∀ u v edge x, vis (profile G x (mid u v edge)) ↔ x = u.val ∨ x = v.val)
      (varies : ∀ x, ∃ u v : B, dot3 (p x) (p u) ≠ dot3 (p x) (p v)) (b : B) : FrameColumn G p a b

/-- Reglas de recuperación de un color de pareja con datos de origen.
La última regla de estabilizador incluye los espejos de banderas y
la fijación de dos ejes prescritos de la sección 7. -/
inductive FrameArc (G : Graph V) (p : V → Point3) (a : V) : V → V → Prop
  | column {v} (known : FrameColumn G p a v) (x : V) : FrameArc G p a x v
  | collinear {x y} (nonzero : p x ≠ 0) (axis : RowFrame.minor (p x) (p y) = 0) : FrameArc G p a x y
  | stabilizer {u x y} (known : FrameColumn G p a u) (nonzero : p x ≠ 0)
      (fixed : ∀ k : V ≃ V, k u = u → k x = x → (∀ i, profile G i i = profile G (k i) (k i)) →
        (∀ i j, dot3 (p i) (p j) = dot3 (p (k i)) (p (k j))) → profile G x (k y) = profile G x y) :
      FrameArc G p a x y
  | reverse {x y} : FrameArc G p a x y → FrameArc G p a y x

/-- Condición en el origen para el argumento de propagación de la sección 7. -/
def HasPropagatingFrame (G : Graph V) : Prop :=
  ∃ (p : V → Point3) (a : V), Function.Injective p ∧ p a ≠ 0 ∧
    Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)) ∧
    ∀ x y, G.graph.Adj x y → FrameArc G p a x y

theorem orbits_of_propagating_frame (frame : HasPropagatingFrame G) : LiftsOrbits G H := by
  obtain ⟨p,a,ip,ha,source,covers⟩ := frame
  intro z w diag
  have eqv := twoEquivalent_of_diagonal diag
  obtain ⟨q,iq,coh⟩ := transport_space_cloud p ip source eqv
  obtain ⟨k,hk⟩ := match_witnesses diag
  obtain ⟨e,_,ez,col,aligned⟩ := row_gram_alignment ip iq coh ha (hk a).2
  have dd (x) := profile_right_endpoint (profile_reverse (col x))
  let color (v : V × V) := profile G v.1 v.2
  let entry (v : V × V) := dot3 (p v.1) (p v.2)
  have factors : entry.FactorsThrough color := fun _ _ h => source h
  let scalar := Function.extend color entry (fun _ => 0)
  have sourceVal (i j : V) : scalar (profile G i j) = dot3 (p i) (p j) := factors.extend_apply _ (i,j)
  have targetVal (u v : W) : scalar (profile H u v) = dot3 (q u) (q v) := by
    obtain ⟨t,ht⟩ := twoEquivalent_iff.mp eqv
    obtain ⟨⟨i,j⟩,h⟩ := t.surjective (u,v)
    have pair := ht (i,j)
    rw [h] at pair
    exact (congrArg scalar pair).symm.trans ((sourceVal i j).trans (coh pair))
  have columns {b} (path : FrameColumn G p a b) : Column G H e b := by
    induction path with
    | root => exact col
    | step _ pass ih =>
      rcases pass with ⟨hn,hc⟩ | ⟨hn,ht⟩
      · exact column_of_collinear ip source hn hc ih
      · exact column_of_trivial_stabilizer ip iq coh aligned hn ih ht
    | corners B core con vis mid _ ends varies b ih =>
      exact corner_columns core con (⟨Subtype.val,Subtype.val_injective⟩ : B ↪ V) vis
        (fun u v h => ⟨mid u v h,ih u v h,ends u v h⟩) scalar
        (fun x v => (sourceVal x v).trans ((aligned x v).trans (targetVal _ _).symm))
        (fun x => by simpa only [sourceVal] using varies x) b
  have pairs {x y} (rule : FrameArc G p a x y) : profile G x y = profile H (e x) (e y) := by
    induction rule with
    | column known x => exact columns known x
    | collinear nz axis => exact pair_of_collinear ip coh aligned (dd _) nz axis
    | stabilizer known nz fixed => exact pair_of_stabilizer ip iq coh aligned dd nz (columns known _) fixed
    | reverse _ forward => exact profile_reverse forward
  obtain ⟨f,hf⟩ := iso_of_source_arcs e eqv (fun x => congrArg Atom.source (profile_atom (dd x))) (fun x y adj => by
    exact pairs (covers x y adj))
  exact ⟨f,hf ▸ ez⟩

end PlanarWL
