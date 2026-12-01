import PlanarWL.ContactMinor
import PlanarWL.SkeletonOccurrence

/-! La traza ecuatorial de la sección 5. Una componente conectada que toca
tres intermedios y evita ambos polos da las tres ramas de un menor prohibido. -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {m : ℕ}

omit [Fintype V] in
private theorem singleton_connected (J : SimpleGraph V) (x : V) : (J.induce {x}).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  exact ⟨⟨x,rfl⟩,fun y => (show (⟨x,rfl⟩ : ({x} : Set V)) = y from Subtype.ext y.property.symm) ▸ .refl _⟩

omit [Fintype V] in
/-- Contar contactos comunes de los dos polos y una tercera rama conexa. -/
theorem pole_contact_bound {J : SimpleGraph V} (exclude : ¬ HasK33ContactModel J)
    {a b : V} (ab : a ≠ b) {A : Set V} (connected : (J.induce A).Connected)
    (ha : a ∉ A) (hb : b ∉ A) (P : Finset V)
    (touch : ∀ v ∈ P, J.Adj a v ∧ J.Adj b v ∧ v ∈ contacts J A) : P.card ≤ 2 := by
  by_contra! many
  apply exclude
  refine ⟨{a},{b},A,P,singleton_connected J a,singleton_connected J b,connected,
    Set.disjoint_singleton_right.mpr (fun e => ab e.symm),
    Set.disjoint_singleton_left.mpr ha,Set.disjoint_singleton_left.mpr hb,by omega,?_⟩
  intro v hv
  obtain ⟨av,bv,contact⟩ := touch v hv
  exact ⟨⟨av.ne.symm,a,rfl,av⟩,⟨bv.ne.symm,b,rfl,bv⟩,contact⟩

omit [Fintype V] in
/-- Al conservar solo el clavo x en el interior, todos sus contactos en la
traza se vuelven contactos de una misma componente. -/
theorem contact_after_keeping_pin {J : SimpleGraph V} {F : Set V} {x y : V}
    (h : SkeletonContact J F x y) :
    let D := F \ {x}
    let root : {v // v ∉ D} := ⟨x,fun v => v.2 rfl⟩
    y ∈ contacts J (patchSet J D root) := by
  let D := F \ {x}
  let root : {v // v ∉ D} := ⟨x,fun v => v.2 rfl⟩
  have yd : y ∈ D := ⟨h.2.1,h.2.2.1.symm⟩
  have outside : y ∉ patchSet J D root := fun v => v.choose yd
  have base : x ∈ patchSet J D root := ⟨root.property,.refl _⟩
  rcases h.2.2.2 with edge | ⟨u,v,first,path,last⟩
  · exact ⟨outside,x,base,edge⟩
  · have sub : Fᶜ ⊆ Dᶜ := fun _ off hd => off hd.1
    let inc := J.induceHomOfLE sub
    have start : (J.induce Dᶜ).Adj root (inc u) := first
    exact ⟨outside,v,⟨sub v.property,start.reachable.trans (path.map inc.toHom)⟩,last⟩

variable (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m)))

def Occurrence.pole (i : Fin 2) : V := o.vertex (.inl i)

def Occurrence.equatorial : Fin m ↪ V :=
  ⟨fun i => o.vertex (.inr i), fun _ _ eq => Sum.inr.inj (o.vertex.injective eq)⟩

theorem Occurrence.pole_apart : o.pole 0 ≠ o.pole 1 :=
  fun eq => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (o.vertex.injective eq))

theorem Occurrence.pole_off (p : Fin 2) (i : Fin m) : o.pole p ≠ o.equatorial i :=
  fun eq => Sum.noConfusion (o.vertex.injective eq)

theorem Occurrence.pole_incidence (p : Fin 2) (i : Fin m) :
    (skeleton G o.a o.b).Adj (o.pole p) (o.equatorial i) := by
  apply o.iso.map_rel_iff.mpr
  simp [completeBipartiteGraph]

def Occurrence.equatorTrace : SimpleGraph (Fin m) where
  Adj i j := SkeletonContact G.graph (Set.range o.vertex) (o.equatorial i) (o.equatorial j)
  symm := fun _ _ h => h.symm
  loopless := fun _ h => h.2.2.1 rfl

theorem Occurrence.trace_degree_le (exclude : ¬ HasK33ContactModel G.graph) (i : Fin m) :
    o.equatorTrace.degree i ≤ 2 := by
  let F := Set.range o.vertex
  let x := o.equatorial i
  let D := F \ {x}
  let root : {v // v ∉ D} := ⟨x,fun h => h.2 rfl⟩
  let A := patchSet G.graph D root
  have off (p : Fin 2) : o.pole p ∉ A :=
    fun h => h.choose ⟨⟨.inl p,rfl⟩,o.pole_off p i⟩
  let N := o.equatorTrace.neighborFinset i
  have bound := pole_contact_bound exclude o.pole_apart (patchSet_connected root) (off 0) (off 1)
    (N.map o.equatorial) (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      exact ⟨(o.pole_incidence 0 j).1,(o.pole_incidence 1 j).1,
        contact_after_keeping_pin ((o.equatorTrace.mem_neighborFinset i j).mp hj)⟩)
  simpa only [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree,N] using bound

theorem Occurrence.patch_equator_card_le (exclude : ¬ HasK33ContactModel G.graph)
    (x : {v // v ∉ Set.range o.vertex}) :
    (Finset.univ.filter fun i => o.equatorial i ∈ contacts G.graph
      (patchSet G.graph (Set.range o.vertex) x)).card ≤ 2 := by
  let A := patchSet G.graph (Set.range o.vertex) x
  have off (p : Fin 2) : o.pole p ∉ A := fun h => h.choose ⟨.inl p,rfl⟩
  let P := Finset.univ.filter fun i => o.equatorial i ∈ contacts G.graph A
  have bound := pole_contact_bound exclude o.pole_apart (patchSet_connected x) (off 0) (off 1)
    (P.map o.equatorial) (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      exact ⟨(o.pole_incidence 0 j).1,(o.pole_incidence 1 j).1,(Finset.mem_filter.mp hj).2⟩)
  simpa only [Finset.card_map] using bound

/-- Todas las incidencias orientadas desde la fibra de intermedios a la
de esquinas tienen un único color. Se usa tanto en los polos como en el anillo. -/
theorem oriented_incidence_color {a b x y u v : V} (tag : StableColor → Prop)
    (left : tag (profile G x x)) (right : ¬ tag (profile G v v))
    (first : edgeNames G a b (profile G x y)) (second : edgeNames G a b (profile G u v)) :
    profile G x y = profile G u v := by
  have orient : profile G x y = profile G u v ∨ profile G x y = profile G v u := by
    rcases first with h | h <;> rcases second with k | k
    · exact Or.inl (h.trans k.symm)
    · exact Or.inr (h.trans (profile_reverse k).symm)
    · exact Or.inr (h.trans (profile_reverse k).symm)
    · exact Or.inl (h.trans k.symm)
  exact orient.resolve_right fun h => right (profile_right_endpoint (profile_reverse h) ▸ left)

theorem Occurrence.equator_fiber (marks : o.partMarks) (i j : Fin m) :
    profile G (o.equatorial i) (o.equatorial i) = profile G (o.equatorial j) (o.equatorial j) := by
  have middle := (marks.2 (o.equatorial i)).mpr ⟨i,rfl⟩
  have off : ¬ o.marks.middle (profile G (o.pole 0) (o.pole 0)) := by
    intro h
    obtain ⟨l,eq⟩ := (marks.2 _).mp h
    exact o.pole_off 0 l eq.symm
  exact profile_right_endpoint (profile_reverse (oriented_incidence_color o.marks.middle middle off
    (o.pole_incidence 0 i).symm.2 (o.pole_incidence 0 j).symm.2))

theorem Occurrence.support_marked (marks : o.partMarks) :
    Set.range o.vertex = markedSet G (fun r => o.marks.middle r ∨ o.marks.corner r) := by
  ext v
  change (∃ i, o.vertex i = v) ↔ o.marks.middle _ ∨ o.marks.corner _
  rw [marks.1,marks.2]
  constructor
  · rintro ⟨i | j,h⟩
    · exact Or.inr ⟨i,h⟩
    · exact Or.inl ⟨j,h⟩
  · exact fun h => h.elim (fun ⟨i,e⟩ => ⟨.inr i,e⟩) (fun ⟨i,e⟩ => ⟨.inl i,e⟩)

theorem Occurrence.trace_regular (marks : o.partMarks) (i j : Fin m) :
    o.equatorTrace.degree i = o.equatorTrace.degree j := by
  classical
  obtain ⟨e,he⟩ := match_witnesses (o.equator_fiber marks i j)
  have mid (x : V) : x ∈ Set.range o.equatorial ↔ e x ∈ Set.range o.equatorial :=
    (marks.2 x).symm.trans ((iff_of_eq (congrArg o.marks.middle (profile_right_endpoint (he x).1))).trans (marks.2 _))
  let rep := Equiv.ofInjective o.equatorial o.equatorial.injective
  let perm := rep.trans ((e.subtypeEquiv mid).trans rep.symm)
  have represents (k : Fin m) : o.equatorial (perm k) = e (o.equatorial k) :=
    congrArg Subtype.val (rep.apply_symm_apply _)
  have contactsAgree := skeletonContact_agrees G G (fun r => o.marks.middle r ∨ o.marks.corner r)
  rw [← o.support_marked marks] at contactsAgree
  have adj (k) : o.equatorTrace.Adj i k ↔ o.equatorTrace.Adj j (perm k) := by
    change SkeletonContact _ _ _ _ ↔ SkeletonContact _ _ _ _
    rw [represents]
    exact iff_of_eq (contactsAgree (he _).1)
  rw [← o.equatorTrace.card_neighborFinset_eq_degree,← o.equatorTrace.card_neighborFinset_eq_degree]
  have same : (o.equatorTrace.neighborFinset i).map perm.toEmbedding = o.equatorTrace.neighborFinset j := by
    ext k
    obtain ⟨l,rfl⟩ := perm.surjective k
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,SimpleGraph.mem_neighborFinset]
    exact adj l
  exact (Finset.card_map _).symm.trans (congrArg Finset.card same)

theorem Occurrence.trace_connected (size : 3 ≤ m) (three : ThreeConnected G.graph) :
    o.equatorTrace.Connected := by
  classical
  let D : Finset V := {o.pole 0,o.pole 1}
  let F := Set.range o.vertex
  let A := {v : V // v ∈ F ∧ v ∉ D}
  let J : SimpleGraph A := ⟨fun i j => SkeletonContact G.graph F i j,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
  have rel : J.Preconnected := preconnected_contact_trace G.graph F (↑D)
    (three.2 D (by simp [D,o.pole_apart]))
  let rep (i : Fin m) : A := ⟨o.equatorial i,⟨.inr i,rfl⟩,by simp [D,Ne.symm (o.pole_off 0 i),Ne.symm (o.pole_off 1 i)]⟩
  have surj : Function.Surjective rep := by
    intro x
    obtain ⟨p | i,h⟩ := x.property.1
    · exfalso
      apply x.property.2
      rw [← h]
      fin_cases p <;> simp [D,Occurrence.pole]
    · exact ⟨i,Subtype.ext h⟩
  let e := Equiv.ofBijective rep ⟨fun _ _ h => o.equatorial.injective (congrArg (fun z : A => z.val) h),surj⟩
  let iso : o.equatorTrace ≃g J := ⟨e,Iff.rfl⟩
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact ⟨iso.preconnected_iff.mpr rel⟩

/-- La traza reconocida por el color estable es conexa y tiene grado dos
en cada intermedio del esqueleto K₂,m. -/
theorem Occurrence.trace_degree_two (size : 3 ≤ m) (three : ThreeConnected G.graph)
    (exclude : ¬ HasK33ContactModel G.graph) (i : Fin m) : o.equatorTrace.degree i = 2 := by
  obtain ⟨j,large⟩ := exists_degree_two_le o.equatorTrace (by simpa using size) (o.trace_connected size three)
  exact le_antisymm (o.trace_degree_le exclude i) ((o.trace_regular (pole_marks m size o) j i) ▸ large)

end PlanarWL.Article
