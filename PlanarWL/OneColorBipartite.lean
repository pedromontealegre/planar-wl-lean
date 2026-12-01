import PlanarWL.OneColorSeparators

/-! Grafo auxiliar del lema 17. Sus vértices son los de una clase diagonal
y sus aristas unen dos vecinos distintos de un vértice de grado tres. -/

namespace PlanarWL.Article
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V}

structure CubicSide (J : SimpleGraph V) where
  lo : V
  hi : V
  edge : J.Adj lo hi
  cubic : J.degree lo = 3
  different : profile (uncolored J) lo lo ≠ profile (uncolored J) hi hi
  one : OneEdgeColor J
  connected : J.Connected

namespace CubicSide
variable (d : CubicSide J)

def small (v : V) := profile (uncolored J) v v = profile (uncolored J) d.lo d.lo
abbrev Low := {v : V // d.small v}
abbrev High := {v : V // ¬d.small v}

theorem high_color (v : d.High) : profile (uncolored J) v.val v.val = profile (uncolored J) d.hi d.hi :=
  (d.one.endpoint_diagonals d.connected d.edge v.val).resolve_left v.property

theorem opposite {a b : V} (ab : J.Adj a b) : d.small a ↔ ¬d.small b := by
  rcases d.one.compare d.edge ab with h|h <;> simp only [small,profile_right_endpoint (profile_reverse h),
    profile_right_endpoint h,d.different.symm,not_false_eq_true,not_true_eq_false]

theorem degree_low (v : d.Low) : J.degree v.val = 3 := (OneEdgeColor.degree_agrees v.property).trans d.cubic

theorem arc {l : d.Low} {a : d.High} (la : J.Adj l.val a.val) :
    profile (uncolored J) l.val a.val = profile (uncolored J) d.lo d.hi := by
  rcases d.one.compare d.edge la with h|h
  · exact h
  · exact (d.different (l.property.symm.trans (profile_right_endpoint (profile_reverse h)))).elim

def aux : SimpleGraph d.High where
  Adj a b := a ≠ b ∧ ∃ z, J.Adj a.val z ∧ J.Adj z b.val
  symm := by rintro a b ⟨h,z,az,zb⟩; exact ⟨h.symm,z,zb.symm,az.symm⟩
  loopless := fun _ h => h.1 rfl

theorem aux_names {a b c e : d.High} (ab : d.aux.Adj a b) (ce : d.aux.Adj c e) :
    unorientedName J a.val b.val = unorientedName J c.val e.val := by
  obtain ⟨hn,x,ax,xb⟩ := ab
  obtain ⟨kn,y,cy,ye⟩ := ce
  let l : d.Low := ⟨x,(d.opposite ax.symm).mpr a.property⟩
  let m : d.Low := ⟨y,(d.opposite cy.symm).mpr c.property⟩
  have same {u : d.Low} {v : V} (h : J.Adj u.val v) :=
    d.arc (l:=u) (a:=⟨v,(d.opposite h).mp u.property⟩) h
  exact transport_wedge cy.symm ye (fun h => kn (Subtype.ext h)) xb (fun h => hn (Subtype.ext h))
    (d.degree_low m) (fun u v => (same (u:=m) u.property).trans (same (u:=m) v.property).symm)
    ((same (u:=l) ax.symm).trans (same (u:=m) cy.symm).symm)

theorem aux_profile {a b c e : d.High}
    (same : profile (uncolored J) a.val b.val = profile (uncolored J) c.val e.val) :
    profile (uncolored d.aux) a b = profile (uncolored d.aux) c e := by
  funext t
  change PlanarWL.two _ t a b = PlanarWL.two _ t c e
  induction t generalizing a b c e with
  | succ t ih =>
    obtain ⟨σ,hσ⟩ := match_witnesses same
    let τ : d.High ≃ d.High := σ.subtypeEquiv fun x => by
      simp only [small,profile_right_endpoint (hσ x).1]
    exact Prod.ext (ih same) (bag_congr τ fun z => Prod.ext (ih (hσ z.val).1) (ih (hσ z.val).2))
  | zero =>
    have diag : a=b ↔ c=e := by simpa only [Subtype.ext_iff] using profile_diagonal same
    let σ := OneEdgeColor.commonEquiv same
    have adj : d.aux.Adj a b ↔ d.aux.Adj c e := by
      apply and_congr diag.not
      exact ⟨fun ⟨z,hz⟩ => ⟨_,(σ ⟨z,hz⟩).property⟩,fun ⟨z,hz⟩ => ⟨_,(σ.symm ⟨z,hz⟩).property⟩⟩
    change atom _ a b = atom _ c e
    simp only [atom,uncolored,Graph.edge,diag,adj]
    by_cases h : c=e <;> by_cases k : d.aux.Adj c e <;> simp [h,k]

theorem aux_hom : OneVertexColor d.aux := fun a b => d.aux_profile ((d.high_color a).trans (d.high_color b).symm)

noncomputable def corners (l : d.Low) : Fin 3 ↪ d.High :=
  let e := (Fintype.equivFinOfCardEq ((J.card_neighborSet_eq_degree _).trans (d.degree_low l))).symm
  e.toEmbedding.trans ⟨fun v => ⟨v.val,(d.opposite v.property).mp l.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun h : d.High => h.val) eq)⟩

theorem corner_adj (l : d.Low) (i : Fin 3) : J.Adj l.val (d.corners l i).val :=
  ((Fintype.equivFinOfCardEq ((J.card_neighborSet_eq_degree _).trans (d.degree_low l))).symm i).property

theorem mem_corners (l : d.Low) (a : d.High) : a ∈ Set.range (d.corners l) ↔ J.Adj l.val a.val := by
  refine ⟨fun ⟨i,h⟩ => h ▸ d.corner_adj l i,fun h => ?_⟩
  let e := Fintype.equivFinOfCardEq ((J.card_neighborSet_eq_degree _).trans (d.degree_low l))
  refine ⟨e ⟨a.val,h⟩,Subtype.ext ?_⟩
  change (e.symm (e ⟨a.val,h⟩)).val = a.val
  rw [e.symm_apply_apply]

theorem corners_link (l : d.Low) {i j : Fin 3} (ne : i ≠ j) : d.aux.Adj (d.corners l i) (d.corners l j) :=
  ⟨(d.corners l).injective.ne ne,l.val,(d.corner_adj l i).symm,d.corner_adj l j⟩

def root : d.Low := ⟨d.lo,rfl⟩

theorem aux_one : OneEdgeColor d.aux := by
  have ref := d.corners_link d.root (by decide : (0:Fin 3) ≠ 1)
  refine ⟨_,_,ref,fun a b ab => ?_⟩
  rcases names_of_unoriented (d.aux_names ab ref) with h|h
  · exact Or.inl (d.aux_profile h)
  · exact Or.inr (d.aux_profile h)

theorem aux_triangle : ∃ a b c, d.aux.Adj a b ∧ d.aux.Adj b c ∧ d.aux.Adj c a :=
  ⟨_,_,_,d.corners_link d.root (by decide : (0:Fin 3) ≠ 1),d.corners_link _ (by decide : (1:Fin 3) ≠ 2),
    d.corners_link _ (by decide : (2:Fin 3) ≠ 0)⟩

noncomputable def owner (x : V) : d.High := if h : d.small x then d.corners ⟨x,h⟩ 0 else ⟨x,h⟩
@[simp] theorem owner_high (a : d.High) : d.owner a.val = a := by simp [owner,a.property]
theorem aux_connected : d.aux.Connected := by
  have step {x y : V} (h : J.Adj x y) : d.aux.Reachable (d.owner x) (d.owner y) := by
    have link {u v : V} (uv : J.Adj u v) (hu : d.small u) : d.aux.Reachable (d.owner u) (d.owner v) := by
      by_cases eq : d.owner u=d.owner v
      · exact eq ▸ .refl _
      · let a : d.High := ⟨v,(d.opposite uv).mp hu⟩
        have oa : d.owner v = a := d.owner_high a
        exact (show d.aux.Adj (d.owner u) (d.owner v) from ⟨eq,u,by
          rw [owner,dif_pos hu]; exact (d.corner_adj _ _).symm,by rw [oa]; exact uv⟩).reachable
    by_cases hx : d.small x
    · exact link h hx
    · exact (link h.symm ((d.opposite h.symm).mpr hx)).symm
  have path {x y : V} (h : Relation.ReflTransGen J.Adj x y) : d.aux.Reachable (d.owner x) (d.owner y) := by
    induction h with
    | refl => exact .refl _
    | tail _ edge ih => exact ih.trans (step edge)
  letI : Nonempty d.High := ⟨d.corners d.root 0⟩
  exact ⟨fun a b => by simpa only [d.owner_high] using path ((J.reachable_iff_reflTransGen _ _).mp (d.connected a.val b.val))⟩

/-- Cada par adyacente del auxiliar tiene dos centros cúbicos distintos
como testigos en el grafo original. -/
theorem two_centers (pl : Planar J) (dense : ∀ x, 3 ≤ J.degree x) {a b : d.High} (ab : d.aux.Adj a b) :
    2 ≤ Fintype.card {l : d.Low // J.Adj a.val l.val ∧ J.Adj l.val b.val} := by
  classical
  let T (x y : V) := {z : V // J.Adj x z ∧ J.Adj z y}
  have lift {x y : d.High} : T x.val y.val ≃ {l : d.Low // J.Adj x.val l.val ∧ J.Adj l.val y.val} :=
    ⟨fun z => ⟨⟨z.val,(d.opposite z.property.1.symm).mpr x.property⟩,z.property⟩,
      fun l => ⟨l.val.val,l.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Fintype.card_congr lift]
  have color : J.Coloring Bool := SimpleGraph.Coloring.mk (fun x => decide (d.small x)) (by
    intro x y xy; have h := d.opposite xy; by_cases a : d.small x <;> by_cases b : d.small y <;> simp_all)
  obtain ⟨e,step⟩ := square_of_bipartite pl d.connected (d.one.threeConnected d.connected dense) dense color
  have along {x y u v : V} (xy : J.Adj x y) (yu : J.Adj y u) (uv : J.Adj u v) (vx : J.Adj v x)
      (xu : x ≠ u) (yv : y ≠ v) (hx : ¬d.small x) : 2 ≤ Fintype.card (T a.val b.val) := by
    let p : d.High := ⟨x,hx⟩
    let q : d.High := ⟨u,fun hu => (d.opposite yu.symm).mp hu ((d.opposite xy.symm).mpr hx)⟩
    have pq : d.aux.Adj p q := ⟨fun eq => xu (congrArg Subtype.val eq),y,xy,yu⟩
    have count : 2 ≤ Fintype.card (T x u) :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨⟨y,xy,yu⟩,⟨v,vx.symm,uv.symm⟩,fun eq => yv (congrArg Subtype.val eq)⟩⟩
    rcases names_of_unoriented (d.aux_names pq ab) with h|h
    · exact (Fintype.card_congr (OneEdgeColor.commonEquiv h)) ▸ count
    · let rev : T b.val a.val ≃ T a.val b.val := Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩
      exact ((Fintype.card_congr (OneEdgeColor.commonEquiv h)).trans (Fintype.card_congr rev)) ▸ count
  by_cases h : d.small (e 0)
  · exact along (step 1) (step 2) (step 3) (step 0) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      ((d.opposite (step 0)).mp h)
  · exact along (step 0) (step 1) (step 2) (step 3) (e.injective.ne (by decide)) (e.injective.ne (by decide)) h

end CubicSide
end PlanarWL.Article
