import PlanarWL.Palette
import PlanarWL.Components

/-! Supresión y reinserción de vértices de grado dos. La relación de aristas
del torso incluye las parejas de extremos de los vértices suprimidos. Cada
arco del torso lleva el color estable de su pareja en el grafo original. -/

namespace PlanarWL
namespace PairGluing
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

def MarkedTogether (G : Graph V) (H : Graph W) (S : Set V) (T : Set W) : Prop :=
  ∀ ⦃x u⦄, profile G x x = profile H u u → (x ∈ S ↔ u ∈ T)

def TwoNeighbors (K : SimpleGraph V) (x a b : V) : Prop :=
  a ≠ b ∧ ∀ y, K.Adj x y ↔ y = a ∨ y = b

/-- Todos los vértices que se suprimen tienen sus dos vecinos en el torso. -/
def Attachments (K : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∉ S, ∃ a b : S, TwoNeighbors K x a b

def Linked (K : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  a ≠ b ∧ (K.Adj a b ∨ ∃ x ∉ S, K.Adj a x ∧ K.Adj x b)

def Torso (K : SimpleGraph V) (S : Set V) : SimpleGraph S where
  Adj a b := Linked K S a b
  symm := by
    rintro a b ⟨ne,edge | ⟨x,hx,left,right⟩⟩
    · exact ⟨ne.symm,Or.inl edge.symm⟩
    · exact ⟨ne.symm,Or.inr ⟨x,hx,right.symm,left.symm⟩⟩
  loopless := fun _ h => h.1 rfl

noncomputable def codedGraph (G : Graph V) (S : Set V) (K : SimpleGraph S) (code : StableColor → ℕ) : Graph S :=
  ⟨K,fun a => code (profile G a a),fun a b => code (profile G a b)⟩

noncomputable abbrev torsoGraph (G : Graph V) (S : Set V) (code : StableColor → ℕ) : Graph S :=
  codedGraph G S (Torso G.graph S) code

private theorem linked_agrees {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {a b : V} {c d : W} (pair : profile G a b = profile H c d) :
    Linked G.graph S a b ↔ Linked H.graph T c d := by
  obtain ⟨f,hf⟩ := match_witnesses pair
  unfold Linked
  refine and_congr (not_congr (profile_diagonal pair)) (or_congr (adj_of_atom (profile_atom pair)) ?_)
  constructor
  · rintro ⟨x,hx,ax,xb⟩
    exact ⟨f x,(mark (profile_right_endpoint (hf x).1)).not.mp hx,
      (adj_of_atom (profile_atom (hf x).1)).mp ax,(adj_of_atom (profile_atom (hf x).2)).mp xb⟩
  · rintro ⟨y,hy,cy,yd⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,(mark (profile_right_endpoint (hf x).1)).not.mpr hy,
      (adj_of_atom (profile_atom (hf x).1)).mpr cy,(adj_of_atom (profile_atom (hf x).2)).mpr yd⟩

/-- Para comparar dos estructuras sobre conjuntos marcados basta transportar
sus tipos atómicos desde los perfiles ambientes. -/
theorem marked_profile {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (A : Graph S) (B : Graph T)
    (atoms : ∀ ⦃a b : S⦄ ⦃c d : T⦄, profile G a b = profile H c d → atom A a b = atom B c d)
    {a b : S} {c d : T} (pair : profile G a b = profile H c d) : profile A a b = profile B c d := by
  funext n
  change two _ n a b = two _ n c d
  induction n generalizing a b c d with
  | zero => exact atoms pair
  | succ n ih =>
    obtain ⟨f,hf⟩ := match_witnesses pair
    let e := f.subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T))
      (fun x => mark (profile_right_endpoint (hf x).1))
    exact Prod.ext (ih pair) (bag_congr e fun z => Prod.ext (ih (hf z).1) (ih (hf z).2))

theorem coded_profile {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {A : SimpleGraph S} {B : SimpleGraph T}
    (edges : ∀ ⦃a b : S⦄ ⦃c d : T⦄, profile G a b = profile H c d → (A.Adj a b ↔ B.Adj c d))
    (code : StableColor → ℕ) {a b : S} {c d : T} (pair : profile G a b = profile H c d) :
    profile (codedGraph G S A code) a b = profile (codedGraph H T B code) c d := by
  refine marked_profile mark _ _ (fun {a b c d} h => ?_) pair
  have diag : a = b ↔ c = d := by simpa only [Subtype.ext_iff] using profile_diagonal h
  have edge := edges (a := a) (b := b) (c := c) (d := d) h
  simp only [atom,Graph.edge,codedGraph,diag,edge,h,profile_reverse h,
    profile_right_endpoint h,profile_right_endpoint (profile_reverse h)]
  by_cases same : c = d <;> by_cases adj : B.Adj c d <;> simp [same,adj]

theorem coded_equivalent {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {A : SimpleGraph S} {B : SimpleGraph T}
    (edges : ∀ ⦃a b : S⦄ ⦃c d : T⦄, profile G a b = profile H c d → (A.Adj a b ↔ B.Adj c d))
    (code : StableColor → ℕ) (eqv : TwoEquivalent G H) :
    TwoEquivalent (codedGraph G S A code) (codedGraph H T B code) := by
  obtain ⟨f,hf⟩ := diagonal_matching eqv
  let k := f.subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T)) fun x => mark (hf x)
  choose g hg using fun x => match_witnesses (hf x)
  let r (x : S) := (g x).subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T))
    fun i => mark (profile_right_endpoint (hg x i).1)
  exact twoEquivalent_iff.mpr ⟨Equiv.prodShear k r,fun p => coded_profile mark edges code (hg p.1 p.2).1⟩

theorem torso_profile {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (code : StableColor → ℕ) {a b : S} {c d : T} (pair : profile G a b = profile H c d) :
    profile (torsoGraph G S code) a b = profile (torsoGraph H T code) c d :=
  coded_profile mark (fun {_ _ _ _} h => linked_agrees mark h) code pair

theorem torso_equivalent {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (code : StableColor → ℕ) (eqv : TwoEquivalent G H) :
    TwoEquivalent (torsoGraph G S code) (torsoGraph H T code) :=
  coded_equivalent mark (fun {_ _ _ _} h => linked_agrees mark h) code eqv

omit [Fintype V] in
theorem TwoNeighbors.from_incident {K : SimpleGraph V} {x c d a b : V}
    (data : TwoNeighbors K x c d) (ne : a ≠ b) (ha : K.Adj x a) (hb : K.Adj x b) :
    TwoNeighbors K x a b := by
  rcases (data.2 a).mp ha with rfl | rfl <;> rcases (data.2 b).mp hb with h | h <;> subst_vars
  all_goals first | exact (ne rfl).elim | exact data | exact ⟨ne,fun y => (data.2 y).trans or_comm⟩

theorem two_neighbors_transport {x a b : V} {u c d : W} (data : TwoNeighbors G.graph x a b)
    (diag : profile G x x = profile H u u) (ne : c ≠ d) (hc : H.graph.Adj u c) (hd : H.graph.Adj u d) :
    TwoNeighbors H.graph u c d := by
  obtain ⟨g,hg⟩ := match_witnesses diag
  have bound : TwoNeighbors H.graph u (g a) (g b) := by
    refine ⟨g.injective.ne data.1,?_⟩
    intro w
    obtain ⟨y,rfl⟩ := g.surjective w
    simpa only [EmbeddingLike.apply_eq_iff_eq] using ((adj_of_atom (profile_atom (hg y).1)).symm.trans (data.2 y))
  exact bound.from_incident ne hc hd

theorem pair_on_coded_edge {S : Set V} {T : Set W} {A : SimpleGraph S} {B : SimpleGraph T} {code : StableColor → ℕ}
    (decode : Set.InjOn code (palette G H)) (k : Iso (codedGraph G S A code) (codedGraph H T B code))
    {a b : S} (edge : A.Adj a b) : profile G a b = profile H (k.bij a) (k.bij b) := by
  have edge' := (k.adj a b).mp edge
  have colors := k.edge a b
  change B.Adj _ _ at edge'
  simp only [Graph.edge,codedGraph,if_pos edge,if_pos edge',Option.some.injEq,Prod.mk.injEq] at colors
  exact decode (source_in_palette G H _ _) (target_in_palette G H _ _) colors.1

private noncomputable def signature {I : Type*} (G : Graph V) (i : I → V) (x : V) :=
  (G.vertex x,fun a => G.edge x (i a))

omit [Fintype V] in
private theorem signature_adj {I : Type*} {i : I → V} {x r : V}
    (same : signature G i x = signature G i r) (a : I) : G.graph.Adj x (i a) ↔ G.graph.Adj r (i a) := by
  have edge : G.edge x (i a) = G.edge r (i a) := congrFun (congrArg Prod.snd same) a
  rw [G.adj_iff_edge,G.adj_iff_edge,edge]

/-- Para una misma firma se usa la misma biyección de testigos. Así se
conserva la multiplicidad aun con extremos indistinguibles y arcos orientados. -/
private theorem match_signature {S : Set V} {T : Set W} {code : StableColor → ℕ}
    (mark : MarkedTogether G H S T) (data : Attachments G.graph S)
    (decode : Set.InjOn code (palette G H)) (k : Iso (torsoGraph G S code) (torsoGraph H T code))
    (r : {v // v ∉ S}) : ∃ f : V ≃ W, ∀ x : {v // v ∉ S}, signature G ((↑) : S → V) x = signature G ((↑) : S → V) r →
      f x ∉ T ∧ signature G ((↑) : S → V) x = signature H (fun a : S => (k.bij a).val) (f x) := by
  obtain ⟨a,b,neighbors⟩ := data r r.property
  have left := (neighbors.2 a).mpr (Or.inl rfl)
  have right := (neighbors.2 b).mpr (Or.inr rfl)
  have linked : (Torso G.graph S).Adj a b := ⟨neighbors.1,Or.inr ⟨r,r.property,left.symm,right⟩⟩
  obtain ⟨f,hf⟩ := match_witnesses (pair_on_coded_edge decode k linked)
  refine ⟨f,fun x same => ?_⟩
  have diag := profile_right_endpoint (hf x).1
  have ax := (signature_adj same a).mpr left
  have bx := (signature_adj same b).mpr right
  obtain ⟨c,d,hcd⟩ := data x x.property
  have hG := hcd.from_incident neighbors.1 ax bx
  have pairA := profile_reverse (hf x).1
  have pairB := (hf x).2
  have ne : (k.bij a).val ≠ (k.bij b).val := fun h => neighbors.1 (congrArg Subtype.val (k.bij.injective (Subtype.ext h)))
  have hH := two_neighbors_transport hG diag ne ((adj_of_atom (profile_atom pairA)).mp ax)
    ((adj_of_atom (profile_atom pairB)).mp bx)
  refine ⟨(mark diag).not.mp x.property,Prod.ext (congrArg Atom.source (profile_atom diag)) (funext fun i => ?_)⟩
  by_cases ia : i = a
  · subst i; exact congrArg Atom.edge (profile_atom pairA)
  by_cases ib : i = b
  · subst i; exact congrArg Atom.edge (profile_atom pairB)
  have g : ¬ G.graph.Adj x i := fun e => ((hG.2 i).mp e).elim (fun h => ia (Subtype.ext h)) (fun h => ib (Subtype.ext h))
  have h : ¬ H.graph.Adj (f x) (k.bij i) := fun e => ((hH.2 _).mp e).elim
    (fun z => ia (k.bij.injective (Subtype.ext z))) (fun z => ib (k.bij.injective (Subtype.ext z)))
  simp [signature,Graph.edge,g,h]

theorem attachments_target {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (data : Attachments G.graph S) (eqv : TwoEquivalent G H) : Attachments H.graph T := by
  obtain ⟨e,he⟩ := diagonal_matching eqv
  intro u hu
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨a,b,nb⟩ := data x ((mark (he x)).not.mpr hu)
  obtain ⟨f,hf⟩ := match_witnesses (he x)
  refine ⟨⟨f a,(mark (profile_right_endpoint (hf a).1)).mp a.property⟩,
    ⟨f b,(mark (profile_right_endpoint (hf b).1)).mp b.property⟩,?_⟩
  exact two_neighbors_transport nb (he x) (f.injective.ne nb.1)
    ((adj_of_atom (profile_atom (hf a).1)).mp ((nb.2 _).mpr (Or.inl rfl)))
    ((adj_of_atom (profile_atom (hf b).1)).mp ((nb.2 _).mpr (Or.inr rfl)))

omit [Fintype V] in
private theorem outside_not_adj {K : SimpleGraph V} {S : Set V} (data : Attachments K S)
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) : ¬ K.Adj x y := by
  obtain ⟨a,b,nb⟩ := data x hx
  rintro adj
  rcases (nb.2 y).mp adj with h | h
  · exact hy (h ▸ a.property)
  · exact hy (h ▸ b.property)

omit [Fintype V] in
theorem edge_reverse (G : Graph V) (x y : V) : G.edge y x = (G.edge x y).map Prod.swap := by
  by_cases adj : G.graph.Adj x y <;> simp [Graph.edge,G.graph.adj_comm y x,adj]

private theorem original_edge {S : Set V} {T : Set W} {code : StableColor → ℕ}
    (decode : Set.InjOn code (palette G H)) (k : Iso (torsoGraph G S code) (torsoGraph H T code))
    (a b : S) : G.edge a b = H.edge (k.bij a) (k.bij b) := by
  by_cases edge : (Torso G.graph S).Adj a b
  · exact congrArg Atom.edge (profile_atom (pair_on_coded_edge decode k edge))
  · have g : ¬ G.graph.Adj a b := fun h => edge ⟨h.ne,Or.inl h⟩
    have h : ¬ H.graph.Adj (k.bij a) (k.bij b) := fun h =>
      edge ((k.adj _ _).mpr ⟨h.ne,Or.inl h⟩)
    simp [Graph.edge,g,h]

/-- Un isomorfismo del torso con sus etiquetas levanta a un isomorfismo
global. Los dos extremos de cada inserción pueden compartir un color. -/
theorem restore {S : Set V} {T : Set W} {code : StableColor → ℕ}
    (eqv : TwoEquivalent G H) (mark : MarkedTogether G H S T) (data : Attachments G.graph S)
    (decode : Set.InjOn code (palette G H)) (k : Iso (torsoGraph G S code) (torsoGraph H T code)) :
    ∃ e : Iso G H, ∀ a : S, e.bij a = (k.bij a).val := by
  classical
  let sg (x : {x // x ∉ S}) := signature G ((↑) : S → V) x
  let sh (u : W) := signature H (fun a : S => (k.bij a).val) u
  let tag (x : {x // x ∉ S}) : Set.range sg := ⟨sg x,x,rfl⟩
  have localMatch (t : Set.range sg) : ∃ f : V ≃ W, ∀ x : {x // x ∉ S}, sg x = t.val →
      f x ∉ T ∧ sg x = sh (f x) := by
    obtain ⟨r,hr⟩ := t.property
    obtain ⟨f,hf⟩ := match_signature mark data decode k r
    exact ⟨f,fun x hx => hf x (hx.trans hr.symm)⟩
  choose f hf using localMatch
  let outside (x : {x // x ∉ S}) : {u // u ∉ T} := ⟨f (tag x) x,(hf (tag x) x rfl).1⟩
  have label (x : {x // x ∉ S}) : sg x = sh (outside x) := (hf (tag x) x rfl).2
  have inj : Function.Injective outside := by
    intro x y eq
    have tags : tag x = tag y := Subtype.ext ((label x).trans ((congrArg (fun z => sh z.val) eq).trans (label y).symm))
    have images : (f (tag x)) x = (f (tag y)) y := congrArg Subtype.val eq
    rw [tags] at images
    exact Subtype.ext ((f (tag y)).injective images)
  obtain ⟨m,hm⟩ := diagonal_matching eqv
  let ambient := m.subtypeEquiv (p := fun x => x ∉ S) (q := fun u => u ∉ T) fun x => (mark (hm x)).not
  let o := Equiv.ofBijective outside ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,Fintype.card_congr ambient⟩)
  let e := (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr k.bij o).trans (Equiv.sumCompl (· ∈ T)))
  have on (a : S) : e a = (k.bij a).val := by
    simp [e,Equiv.sumCompl_apply_symm_of_pos _ _ a.property]
  have off (x : {x // x ∉ S}) : e x = (outside x).val := by
    simp [e,Equiv.sumCompl_apply_symm_of_neg _ _ x.property,o]
  have onVertex (a : S) : G.vertex a = H.vertex (e a) := by
    rw [on a]
    have d := decode (source_in_palette G H a a) (target_in_palette G H _ _) (k.vertex a)
    exact congrArg Atom.source (profile_atom d)
  have cross (x : {x // x ∉ S}) (a : S) : G.edge x a = H.edge (e x) (e a) := by
    rw [on,off]
    exact congrFun (congrArg Prod.snd (label x)) a
  have target := attachments_target mark data eqv
  refine ⟨⟨e,?_,?_⟩,on⟩
  · intro x
    by_cases hx : x ∈ S
    · exact onVertex ⟨x,hx⟩
    · rw [off ⟨x,hx⟩]
      exact congrArg Prod.fst (label ⟨x,hx⟩)
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [on ⟨x,hx⟩,on ⟨y,hy⟩]
      exact original_edge decode k ⟨x,hx⟩ ⟨y,hy⟩
    · rw [edge_reverse G y x,edge_reverse H (e y) (e x),cross ⟨y,hy⟩ ⟨x,hx⟩]
    · exact cross ⟨x,hx⟩ ⟨y,hy⟩
    · rw [off ⟨x,hx⟩,off ⟨y,hy⟩]
      simp [Graph.edge,outside_not_adj data hx hy,
        outside_not_adj target (outside ⟨x,hx⟩).property (outside ⟨y,hy⟩).property]

end PairGluing
end PlanarWL
