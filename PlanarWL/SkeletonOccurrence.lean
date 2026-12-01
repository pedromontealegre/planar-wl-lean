import PlanarWL.PolyhedralPins
import PlanarWL.CoreIdentification

/-! Reconocimiento de las esquinas, los intermedios y sus incidencias
en el soporte clasificado de las secciones 5 y 6. -/

namespace PlanarWL.Article

variable {V : Type} [Fintype V] {G : Graph V}

/-- Color de una arista junto con su traspuesto, en la entrada coloreada. -/
def edgeNames (G : Graph V) (a b : V) (t : StableColor) : Prop :=
  t = profile G a b ∨ t = profile G b a

theorem names_are_edges {a b x y : V} (ab : G.graph.Adj a b)
    (color : edgeNames G a b (profile G x y)) : G.graph.Adj x y := by
  rcases color with h | h
  · exact (adj_of_atom (profile_atom h)).mpr ab
  · exact (adj_of_atom (profile_atom h)).mpr ab.symm

def skeleton (G : Graph V) (a b : V) : SimpleGraph V where
  Adj x y := G.graph.Adj x y ∧ edgeNames G a b (profile G x y)
  symm := by
    rintro x y ⟨adj,h | h⟩
    · exact ⟨adj.symm,Or.inr (profile_reverse h)⟩
    · exact ⟨adj.symm,Or.inl (profile_reverse h)⟩
  loopless := fun x h => G.graph.loopless x h.1

/-- s caminos paralelos de longitud dos por arista. En s = 0 se mantiene el
grafo de esquinas. Cada intermedio recuerda una arista no orientada. -/
def subdivision {B : Type} (K : SimpleGraph B) (s : ℕ) : SimpleGraph (B ⊕ (K.edgeSet × Fin s)) where
  Adj
    | .inl x, .inl y => s = 0 ∧ K.Adj x y
    | .inl x, .inr u => x ∈ u.1.val
    | .inr u, .inl x => x ∈ u.1.val
    | .inr _, .inr _ => False
  symm := by
    rintro (x | x) (y | y) h
    · exact ⟨h.1,h.2.symm⟩
    all_goals exact h
  loopless := by
    rintro (x | x) h
    · exact K.loopless x h.2
    · exact h

/-- La aparición conserva el color de soporte elegido y la numeración de sus vértices. -/
structure Occurrence {B : Type} (G : Graph V) (K : SimpleGraph B) where
  a : V
  b : V
  edge : G.graph.Adj a b
  iso : K ≃g (skeleton G a b).induce {v | ∃ u, (skeleton G a b).Adj u v}

def Occurrence.vertex {B : Type} {K : SimpleGraph B} (o : Occurrence G K) : B ↪ V :=
  ⟨fun i => (o.iso i).val,fun _ _ eq => o.iso.injective (Subtype.ext eq)⟩

def Occurs {B : Type} (G : Graph V) (K : SimpleGraph B) : Prop := Nonempty (Occurrence G K)

/-- Las marcas usadas para calcular T proceden de los vértices y las
incidencias del esqueleto clasificado, también para k = 0. -/
def Occurrence.matchesSubdivision {B : Type} {K : SimpleGraph B} {k : ℕ}
    (o : Occurrence G (subdivision K k)) (m : PolyhedralPins.Marks) : Prop :=
  (∀ v, m.corner (profile G v v) ↔ ∃ i, o.vertex (.inl i) = v) ∧
  (∀ v, m.middle (profile G v v) ↔ ∃ w, o.vertex (.inr w) = v) ∧
  ∀ w i, m.incident (profile G (o.vertex (.inr w)) (o.vertex (.inl i))) ↔ i ∈ w.1.val

def ThreeNeighbors {B : Type} (K : SimpleGraph B) (x : B) : Prop :=
  ∃ a b c, K.Adj x a ∧ K.Adj x b ∧ K.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem map_three {B C : Type} {K : SimpleGraph B} {L : SimpleGraph C} {x : B} {y : C}
    (f : B ↪ C) (maps : ∀ u, K.Adj x u → L.Adj y (f u)) : ThreeNeighbors K x → ThreeNeighbors L y := by
  rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
  exact ⟨f a,f b,f c,maps _ ha,maps _ hb,maps _ hc,f.injective.ne ab,f.injective.ne ac,f.injective.ne bc⟩

private theorem color_preserves_neighbors {a b x y : V} (edge : G.graph.Adj a b)
    (h : profile G x x = profile G y y) :
    ∃ e : V ≃ V, ∀ z, (skeleton G a b).Adj x z ↔ (skeleton G a b).Adj y (e z) := by
  obtain ⟨e,he⟩ := match_witnesses h
  refine ⟨e,fun z => ?_⟩
  have eq := congrArg (edgeNames G a b) (he z).1
  exact ⟨fun adj => ⟨names_are_edges edge (eq ▸ adj.2),eq ▸ adj.2⟩,
    fun adj => ⟨names_are_edges edge (eq ▸ adj.2),eq ▸ adj.2⟩⟩

open scoped Classical in
theorem skeleton_degree_of_diagonal {a b x y : V} (edge : G.graph.Adj a b)
    (h : profile G x x = profile G y y) : (skeleton G a b).degree x = (skeleton G a b).degree y := by
  obtain ⟨e,he⟩ := color_preserves_neighbors edge h
  simp only [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.subtypeEquiv he)

def Occurrence.marks {B : Type} {K : SimpleGraph B} (o : Occurrence G K) : PolyhedralPins.Marks where
  corner t := ∃ v, profile G v v = t ∧ ThreeNeighbors (skeleton G o.a o.b) v
  middle t := ∃ v, profile G v v = t ∧ (∃ y, (skeleton G o.a o.b).Adj v y) ∧ ¬ ThreeNeighbors (skeleton G o.a o.b) v
  incident := edgeNames G o.a o.b

theorem Occurrence.corner_iff {B : Type} {K : SimpleGraph B} (o : Occurrence G K) (v : V) :
    o.marks.corner (profile G v v) ↔ ThreeNeighbors (skeleton G o.a o.b) v := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨u,same,three⟩
  obtain ⟨e,he⟩ := color_preserves_neighbors o.edge same
  exact map_three e.toEmbedding (fun z => (he z).mp) three

theorem Occurrence.middle_iff {B : Type} {K : SimpleGraph B} (o : Occurrence G K) (v : V) :
    o.marks.middle (profile G v v) ↔ (∃ y, (skeleton G o.a o.b).Adj v y) ∧ ¬ ThreeNeighbors (skeleton G o.a o.b) v := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨u,same,⟨z,adj⟩,few⟩
  obtain ⟨e,he⟩ := color_preserves_neighbors o.edge same
  exact ⟨⟨e z,(he z).mp adj⟩,fun h => few ((o.corner_iff u).mp ⟨v,same.symm,h⟩)⟩

theorem Occurrence.support {B : Type} {K : SimpleGraph B} (o : Occurrence G K) (v : V) :
    (∃ u, (skeleton G o.a o.b).Adj v u) ↔ v ∈ Set.range o.vertex := by
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨i,eq⟩ := o.iso.surjective ⟨v,u,e.symm⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨u,e⟩ := (o.iso i).property
    exact ⟨u,e.symm⟩

private theorem Occurrence.branches {B : Type} {K : SimpleGraph B} (o : Occurrence G K) (i : B) :
    ThreeNeighbors (skeleton G o.a o.b) (o.vertex i) ↔ ThreeNeighbors K i := by
  have edge (u v : B) : (skeleton G o.a o.b).Adj (o.vertex u) (o.vertex v) ↔ K.Adj u v := o.iso.map_rel_iff
  refine ⟨?_,map_three o.vertex (fun j => (edge i j).mpr)⟩
  rintro ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩
  obtain ⟨a,rfl⟩ := (o.support x).mp ⟨_,hx.symm⟩
  obtain ⟨b,rfl⟩ := (o.support y).mp ⟨_,hy.symm⟩
  obtain ⟨c,rfl⟩ := (o.support z).mp ⟨_,hz.symm⟩
  exact ⟨a,b,c,(edge i _).mp hx,(edge i _).mp hy,(edge i _).mp hz,
    fun h => xy (congrArg o.vertex h),fun h => xz (congrArg o.vertex h),fun h => yz (congrArg o.vertex h)⟩

private theorem middle_has_two {B : Type} (K : SimpleGraph B) {k : ℕ} (w : K.edgeSet × Fin k) :
    ¬ ThreeNeighbors (subdivision K k) (.inr w) := by
  have pair (e : Sym2 B) : ∃ a b, e = s(a,b) := Sym2.inductionOn e fun a b => ⟨a,b,rfl⟩
  obtain ⟨u,v,ends⟩ := pair w.1.val
  have either (x) (h : (subdivision K k).Adj (.inr w) x) : x = Sum.inl u ∨ x = Sum.inl v := by
    cases x with
    | inl i => simpa only [Sum.inl.injEq] using (Sym2.mem_iff.mp (ends ▸ (show i ∈ w.1.val from h)))
    | inr j => exact False.elim h
  rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
  rcases either a ha with rfl | rfl <;> rcases either b hb with rfl | rfl <;> rcases either c hc with rfl | rfl <;> simp_all

def Occurrence.partMarks {B C : Type} {K : SimpleGraph (B ⊕ C)} (o : Occurrence G K) : Prop :=
  (∀ v, o.marks.corner (profile G v v) ↔ ∃ i, o.vertex (.inl i) = v) ∧
  (∀ v, o.marks.middle (profile G v v) ↔ ∃ w, o.vertex (.inr w) = v)

private theorem Occurrence.part_marks {B C : Type} {K : SimpleGraph (B ⊕ C)} (o : Occurrence G K)
    (branch : ∀ i, ThreeNeighbors K (.inl i)) (few : ∀ w, ¬ ThreeNeighbors K (.inr w)) : o.partMarks := by
  have isCorner (v : V) : o.marks.corner (profile G v v) ↔ ∃ i, o.vertex (.inl i) = v := by
    rw [o.corner_iff]
    refine ⟨?_,fun ⟨i,eq⟩ => eq ▸ (o.branches _).mpr (branch i)⟩
    intro h
    obtain ⟨a,rfl⟩ := (o.support v).mp (by obtain ⟨x,_,_,e,_⟩ := h; exact ⟨x,e⟩)
    cases a with
    | inl i => exact ⟨i,rfl⟩
    | inr w => exact False.elim (few w ((o.branches _).mp h))
  refine ⟨isCorner,fun v => ?_⟩
  rw [o.middle_iff,o.support,← o.corner_iff,isCorner]
  constructor
  · rintro ⟨⟨i | w,rfl⟩,off⟩
    · exact False.elim (off ⟨i,rfl⟩)
    · exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨_,rfl⟩,fun ⟨i,eq⟩ => Sum.noConfusion (o.vertex.injective eq)⟩

/-- Los colores estables reconocen las esquinas, los intermedios y las
incidencias en todo el grafo, también si hay vértices fuera del soporte. -/
theorem Occurrence.subdivision_marks {B : Type} {K : SimpleGraph B} {k : ℕ}
    (o : Occurrence G (subdivision K k)) (branch : ∀ i, ThreeNeighbors (subdivision K k) (.inl i)) :
    o.matchesSubdivision o.marks := by
  obtain ⟨corners,mids⟩ := o.part_marks branch (middle_has_two K)
  refine ⟨corners,mids,fun w i => ?_⟩
  have edge : (skeleton G o.a o.b).Adj (o.vertex (.inr w)) (o.vertex (.inl i)) ↔ i ∈ w.1.val := o.iso.map_rel_iff
  exact ⟨fun h => edge.mp ⟨names_are_edges o.edge h,h⟩,fun h => (edge.mpr h).2⟩

theorem pole_marks (m : ℕ) (size : 3 ≤ m) (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m))) :
    o.partMarks := by
  apply o.part_marks
  · intro i
    let f (j : Fin 3) : Fin 2 ⊕ Fin m := .inr (Fin.castLE size j)
    have inj : Function.Injective f := by
      intro a b h
      have e : Fin.castLE size a = Fin.castLE size b := Sum.inr.inj h
      exact Fin.castLE_injective size e
    have adj (j) : (completeBipartiteGraph (Fin 2) (Fin m)).Adj (.inl i) (f j) := by simp [completeBipartiteGraph,f]
    exact ⟨f 0,f 1,f 2,adj 0,adj 1,adj 2,inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩
  · intro w
    let K := completeBipartiteGraph (Fin 2) (Fin m)
    have either (x) (e : K.Adj (.inr w) x) : x = Sum.inl 0 ∨ x = Sum.inl 1 := by
      cases x with
      | inl i => fin_cases i <;> simp
      | inr j => simp [K,completeBipartiteGraph] at e
    rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
    rcases either a ha with rfl | rfl <;> rcases either b hb with rfl | rfl <;> rcases either c hc with rfl | rfl <;> simp_all

private def parallelNeighbor {B : Type} (K : SimpleGraph B) (i : B) (k : ℕ) :
    K.neighborSet i × Fin k ↪ B ⊕ (K.edgeSet × Fin k) where
  toFun w := Sum.inr (⟨s(i,w.1.val),w.1.property⟩,w.2)
  inj' := by
    rintro ⟨⟨u,hu⟩,j⟩ ⟨⟨v,hv⟩,l⟩ e
    have eq := Sum.inr.inj e
    have edge : s(i,u) = s(i,v) := congrArg (fun z : K.edgeSet × Fin k => z.1.val) eq
    have mem : u ∈ s(i,v) := edge ▸ Sym2.mem_mk_right i u
    have same := (Sym2.mem_iff.mp mem).resolve_left hu.ne.symm
    have idx : j = l := congrArg Prod.snd eq
    subst v l
    rfl

private theorem three_from_parallel {B : Type} {K : SimpleGraph B} (i : B) (k : ℕ)
    [Fintype (K.neighborSet i)] (many : 2 < Fintype.card (K.neighborSet i) * k) :
    ThreeNeighbors (subdivision K k) (.inl i) := by
  have h : 2 < Fintype.card (K.neighborSet i × Fin k) := by simpa using many
  obtain ⟨a,b,c,ab,ac,bc⟩ := Fintype.two_lt_card_iff.mp h
  let f := parallelNeighbor K i k
  have e (w) : (subdivision K k).Adj (.inl i) (f w) := Sym2.mem_mk_left _ _
  exact ⟨f a,f b,f c,e a,e b,e c,f.injective.ne ab,f.injective.ne ac,f.injective.ne bc⟩

theorem polyhedral_marks (s : Core.Solid) (k : ℕ) (o : Occurrence G (subdivision s.graph k)) :
    o.matchesSubdivision o.marks := by
  classical
  have degrees (r : Core.Solid) : ∀ i, 2 < (r.neighbors i).card := by cases r <;> decide
  apply o.subdivision_marks
  intro i
  have many := degrees s i
  cases k with
  | zero =>
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
    exact ⟨.inl a,.inl b,.inl c,⟨rfl,ha⟩,⟨rfl,hb⟩,⟨rfl,hc⟩,fun eq => ab (Sum.inl.inj eq),
      fun eq => ac (Sum.inl.inj eq),fun eq => bc (Sum.inl.inj eq)⟩
  | succ k =>
    apply three_from_parallel
    have h : s.graph.neighborFinset i = s.neighbors i := Finset.ext fun _ => SimpleGraph.mem_neighborFinset _ _ _
    rw [SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree,h]
    exact many.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))

theorem ring_marks (n : ℕ) (size : 3 ≤ n) (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)) :
    o.matchesSubdivision o.marks := by
  classical
  obtain ⟨l,rfl⟩ : ∃ l, n = l+3 := ⟨n-3,by omega⟩
  apply o.subdivision_marks
  intro i
  apply three_from_parallel
  rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.cycleGraph_degree_three_le]
  decide

end PlanarWL.Article
