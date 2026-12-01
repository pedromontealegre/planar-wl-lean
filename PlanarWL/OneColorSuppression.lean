import PlanarWL.OneEdgeColor

/-! Supresión de los vértices de grado dos en la discusión posterior a
la definición 18. Las esquinas son los vértices de grado distinto de dos. -/

namespace PlanarWL.Article
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

/-- Una arista de referencia orientada desde una esquina hacia un intermedio. -/
structure BivalentSide (J : SimpleGraph V) where
  corner : V
  middle : V
  edge : J.Adj corner middle
  large : 2 < J.degree corner
  two : J.degree middle = 2
  one : OneEdgeColor J

namespace BivalentSide

theorem exists_of_degree_two (one : OneEdgeColor J) (con : J.Connected)
    (many : Fintype.card V < J.edgeFinset.card) {m : V} (two : J.degree m = 2) :
    Nonempty (BivalentSide J) := by
  obtain ⟨c,mc⟩ := one.incident con m
  obtain ⟨_,x,big⟩ := one.degree_bounds con many
  obtain ⟨y,xy⟩ := one.incident con x
  rcases one.endpoint_degrees mc xy with h|h
  · omega
  · exact ⟨⟨c,m,mc.symm,h.1 ▸ big,two,one⟩⟩

variable (d : BivalentSide J)

abbrev Corners (J : SimpleGraph V) := ↥{x : V | J.degree x ≠ 2}
abbrev Middles (J : SimpleGraph V) := ↥{x : V | J.degree x = 2}

include d

theorem opposite {a b : V} (h : J.Adj a b) : J.degree a ≠ 2 ↔ J.degree b = 2 := by
  have := d.two
  have := d.large
  rcases d.one.endpoint_degrees d.edge h with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem oriented {a : Corners J} {m : Middles J} (h : J.Adj a.val m.val) :
    profile (uncolored J) a.val m.val = profile (uncolored J) d.corner d.middle := by
  rcases d.one.compare d.edge h with l|r
  · exact l
  · exact (a.property ((OneEdgeColor.degree_agrees (profile_right_endpoint (profile_reverse r))).trans d.two)).elim

/-- Dos esquinas son adyacentes cuando tienen un intermedio común. -/
def core (J : SimpleGraph V) : SimpleGraph (Corners J) where
  Adj a b := a ≠ b ∧ ∃ z, J.Adj a.val z ∧ J.Adj z b.val
  symm := by rintro a b ⟨ne,z,az,zb⟩; exact ⟨ne.symm,z,zb.symm,az.symm⟩
  loopless := fun _ h => h.1 rfl

theorem ends (m : Middles J) :
    ∃ a b : Corners J, a ≠ b ∧ ∀ x : V, J.Adj m.val x ↔ x = a.val ∨ x = b.val := by
  obtain ⟨a,b,ne,nb⟩ := (DegreeTwo.bivalent_iff_degree J m.val).mpr m.property
  exact ⟨⟨a,(d.opposite ((nb a).mpr (Or.inl rfl)).symm).mpr m.property⟩,
    ⟨b,(d.opposite ((nb b).mpr (Or.inr rfl)).symm).mpr m.property⟩,
    fun eq => ne (congrArg Subtype.val eq),nb⟩

/-- Para una arista del núcleo, la biyección del par esquina-intermedio
lleva la otra esquina al único vecino que queda del intermedio. -/
theorem corner_pair {a b c e : Corners J} (ab : (core J).Adj a b) (ce : (core J).Adj c e) :
    profile (uncolored J) a.val b.val = profile (uncolored J) c.val e.val := by
  obtain ⟨ane,x,ax,xb⟩ := ab
  obtain ⟨cne,y,cy,ye⟩ := ce
  let m : Middles J := ⟨x,(d.opposite ax).mp a.property⟩
  let n : Middles J := ⟨y,(d.opposite cy).mp c.property⟩
  have same := (d.oriented (a:=a) (m:=m) ax).trans (d.oriented (a:=c) (m:=n) cy).symm
  obtain ⟨σ,hσ⟩ := match_witnesses same
  have ac : σ a.val = c.val := ((profile_diagonal (hσ a.val).1).mp rfl).symm
  have nb := (DegreeTwo.bivalent_iff_degree J y).mpr n.property
  obtain ⟨_,_,pair⟩ := nb
  have both := pair.from_incident (show c.val ≠ e.val from fun h => cne (Subtype.ext h)) cy.symm ye
  have yb := ((adj_of_atom (profile_atom (hσ b.val).2)).mp xb.symm).symm
  have be := ((both.2 _).mp yb).resolve_left (fun h => ane (Subtype.ext (σ.injective (ac.trans h.symm))))
  simpa only [be] using (hσ b.val).1

omit d in
theorem core_profile {a b c e : Corners J}
    (same : profile (uncolored J) a.val b.val = profile (uncolored J) c.val e.val) :
    profile (uncolored (core J)) a b = profile (uncolored (core J)) c e := by
  funext t
  change PlanarWL.two _ t a b = PlanarWL.two _ t c e
  induction t generalizing a b c e with
  | succ t ih =>
    obtain ⟨σ,hσ⟩ := match_witnesses same
    let τ : Corners J ≃ Corners J := σ.subtypeEquiv fun x => by
      change J.degree x ≠ 2 ↔ J.degree (σ x) ≠ 2
      rw [OneEdgeColor.degree_agrees (profile_right_endpoint (hσ x).1)]
    exact Prod.ext (ih same) (bag_congr τ fun z => Prod.ext (ih (hσ z.val).1) (ih (hσ z.val).2))
  | zero =>
    change atom _ a b = atom _ c e
    have diag : a = b ↔ c = e := by simpa only [Subtype.ext_iff] using profile_diagonal same
    have common := OneEdgeColor.commonEquiv same
    have edge : (core J).Adj a b ↔ (core J).Adj c e := by
      apply and_congr diag.not
      constructor
      · rintro ⟨z,hz⟩; exact ⟨_,(common ⟨z,hz⟩).property⟩
      · rintro ⟨z,hz⟩; exact ⟨_,(common.symm ⟨z,hz⟩).property⟩
    simp only [atom,uncolored,Graph.edge,diag,edge]
    by_cases eq : c = e <;> by_cases adj : (core J).Adj c e <;> simp [eq,adj]

theorem core_uniform {a b c e : Corners J} (ab : (core J).Adj a b) (ce : (core J).Adj c e) :
    profile (uncolored (core J)) a b = profile (uncolored (core J)) c e :=
  core_profile (d.corner_pair ab ce)

noncomputable def left (m : Middles J) : Corners J := (d.ends m).choose
noncomputable def right (m : Middles J) : Corners J := (d.ends m).choose_spec.choose

theorem end_spec (m : Middles J) : d.left m ≠ d.right m ∧
    ∀ x : V, J.Adj m.val x ↔ x = (d.left m).val ∨ x = (d.right m).val :=
  (d.ends m).choose_spec.choose_spec

theorem link (m : Middles J) : (core J).Adj (d.left m) (d.right m) :=
  ⟨(d.end_spec m).1,m.val,(((d.end_spec m).2 _).mpr (Or.inl rfl)).symm,((d.end_spec m).2 _).mpr (Or.inr rfl)⟩

/-- Cada intermedio se asigna a una de sus dos esquinas para contraerlo. -/
noncomputable def owner (x : V) : Corners J :=
  if h : J.degree x = 2 then d.left ⟨x,h⟩ else ⟨x,h⟩

@[simp] theorem owner_corner (c : Corners J) : d.owner c.val = c := by simp [owner,show J.degree c.val ≠ 2 from c.property]
@[simp] theorem owner_middle (m : Middles J) : d.owner m.val = d.left m := by simp [owner,show J.degree m.val = 2 from m.property]

theorem adjacent_owner {x : V} (h : x ≠ (d.owner x).val) : J.Adj x (d.owner x).val := by
  by_cases hm : J.degree x = 2
  · let m : Middles J := ⟨x,hm⟩
    change J.Adj m.val (d.owner m.val).val
    rw [d.owner_middle]
    exact ((d.end_spec m).2 _).mpr (Or.inl rfl)
  · exact (h (by simp [owner,hm])).elim

private theorem owners_touch {a : Corners J} {m : Middles J} (am : J.Adj a.val m.val) :
    a = d.owner m.val ∨ (core J).Adj a (d.owner m.val) := by
  rw [d.owner_middle]
  rcases ((d.end_spec m).2 _).mp am.symm with l|r
  · exact Or.inl (Subtype.ext l)
  · exact Or.inr ((Subtype.ext r : a = d.right m) ▸ (d.link m).symm)

theorem core_connected (con : J.Connected) : (core J).Connected := by
  have step {x y : V} (xy : J.Adj x y) : (core J).Reachable (d.owner x) (d.owner y) := by
    by_cases hx : J.degree x = 2
    · let a : Corners J := ⟨y,(d.opposite xy.symm).mpr hx⟩
      rcases d.owners_touch (a:=a) (m:=⟨x,hx⟩) xy.symm with eq|adj
      · change (core J).Reachable (d.owner x) (d.owner a.val)
        rw [d.owner_corner,eq]
      · change (core J).Reachable (d.owner x) (d.owner a.val)
        rw [d.owner_corner]; exact adj.symm.reachable
    · let a : Corners J := ⟨x,hx⟩
      rcases d.owners_touch (a:=a) (m:=⟨y,(d.opposite xy).mp hx⟩) xy with eq|adj
      · change (core J).Reachable (d.owner a.val) (d.owner y)
        rw [d.owner_corner,eq]
      · change (core J).Reachable (d.owner a.val) (d.owner y)
        rw [d.owner_corner]; exact adj.reachable
  have lift {x y : V} (path : Relation.ReflTransGen J.Adj x y) : (core J).Reachable (d.owner x) (d.owner y) := by
    induction path with
    | refl => exact .refl _
    | tail _ edge ih => exact ih.trans (step edge)
  letI : Nonempty (Corners J) := ⟨⟨d.corner,d.large.ne'⟩⟩
  refine ⟨fun a b => ?_⟩
  simpa only [d.owner_corner] using lift ((J.reachable_iff_reflTransGen _ _).mp (con a.val b.val))

noncomputable def coreMinor : MinorModel (core J) J where
  branch a := {x | d.owner x = a}
  connected a := by
    let root : ↥{x | d.owner x = a} := ⟨a.val,d.owner_corner a⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨root,fun x => ?_⟩
    by_cases eq : x.val = a.val
    · rw [show x = root from Subtype.ext eq]
    · have own : d.owner x.val = a := x.property
      have adj := d.adjacent_owner (show x.val ≠ (d.owner x.val).val by simpa only [own] using eq)
      exact SimpleGraph.Adj.reachable (show (J.induce {t | d.owner t = a}).Adj root x by simpa only [own] using adj.symm)
  disjoint a b ne := Set.disjoint_left.mpr (fun _ ha hb => ne (ha.symm.trans hb))
  edge a b h := by
    obtain ⟨ne,z,az,zb⟩ := h
    let m : Middles J := ⟨z,(d.opposite az).mp a.property⟩
    have both := (d.end_spec m).2
    rcases (both _).mp az.symm with al|ar
    · exact ⟨z,(d.owner_middle m).trans (Subtype.ext al).symm,b.val,d.owner_corner b,zb⟩
    · rcases (both _).mp zb with bl|br
      · exact ⟨a.val,d.owner_corner a,z,(d.owner_middle m).trans (Subtype.ext bl).symm,az⟩
      · exact (ne (Subtype.ext (ar.trans br.symm))).elim

theorem core_planar (pl : Planar J) : Planar (core J) :=
  planarMinorClosure _ _ pl d.coreMinor

end BivalentSide
end PlanarWL.Article
