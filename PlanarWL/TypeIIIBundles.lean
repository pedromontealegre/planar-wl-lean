import PlanarWL.BundleContacts
import PlanarWL.BipartiteMinorEuler
import PlanarWL.PlanarMinorClosure
import PlanarWL.PlaneFacialCycles

/-! Afirmación 31 de Kiefer y Neuen. Si la base de la subdivisión tiene
una tercera esquina y sigue conexa al borrar los extremos de una arista,
tres intermedios paralelos darían un menor K₃,₃ en el grafo ambiente. -/

namespace PlanarWL.Article

open Set PolyhedralPins Matrix
open scoped Classical
variable {V B : Type} [Fintype V] [Fintype B] {G : Graph V} {H : SimpleGraph B} {k : ℕ}

omit [Fintype B] in
private theorem pin_edge (o : Occurrence G (subdivision H k)) (e : H.edgeSet) (i : Fin k) {a : B}
    (mem : a ∈ e.val) : G.graph.Adj (o.corners a) (o.midVertex (e,i)) :=
  (o.iso.map_rel_iff.mpr (show (subdivision H k).Adj (.inl a) (.inr (e,i)) from mem)).1

omit [Fintype V] in
private theorem rest_touches {J : SimpleGraph V} {D S : Set V} (sub : D ⊆ S)
    (root : {v // v ∉ D}) {x y : V} (bad : x ∈ D) (good : y ∈ patchSet J D root)
    (h : SkeletonContact J S x y) : x ∈ contacts J (patchSet J D root) := by
  let A := contactBranch J S y x
  have safe : A ⊆ Dᶜ := by
    intro v hv dv
    exact good.choose (contactBranch_pin (sub dv) hv ▸ dv)
  have inA : y ∈ A := Or.inl rfl
  obtain ⟨v,hv,edge⟩ := contactBranch_edge h.symm
  have path := ((contactBranch_connected (J := J) (S := S) y x).preconnected ⟨y,inA⟩ ⟨v,hv⟩).map
    (J.induceHomOfLE safe).toHom
  exact ⟨fun hx => hx.choose bad,v,⟨safe hv,good.choose_spec.trans path⟩,edge⟩

/-- Los contactos coherentes fuera del haz y de sus extremos dan las tres
ramas de una orilla del menor. La tercera es una componente del borrado. -/
private theorem three_strands_minor (o : Occurrence G (subdivision H k)) (marks : o.matchesSubdivision o.marks)
    (three : ThreeConnected G.graph) (size : 3 ≤ Fintype.card B) (many : 3 ≤ k)
    {a b : B} (ab : H.Adj a b) (del : (H.induce {v | v ≠ a ∧ v ≠ b}).Preconnected) :
    HasK33ContactModel G.graph := by
  classical
  let e : H.edgeSet := ⟨s(a,b),ab⟩
  let strand : Fin k ↪ V := ⟨fun i => o.midVertex (e,i),fun _ _ h =>
    congrArg Prod.snd (Sum.inr.inj (o.vertex.injective h))⟩
  let D : Set V := {o.corners a,o.corners b} ∪ range strand
  let S := markedSet G o.marks.skeleton
  have mid_eq {f g : H.edgeSet} {i j : Fin k} (h : o.midVertex (f,i) = o.midVertex (g,j)) : f = g :=
    congrArg Prod.fst (Sum.inr.inj (o.vertex.injective h))
  have corner_off {x : B} (xa : x ≠ a) (xb : x ≠ b) : o.corners x ∉ D := by
    rintro (h|⟨i,h⟩)
    · exact h.elim (o.corners.injective.ne xa) (o.corners.injective.ne xb)
    · exact o.mid_off (e,i) x h
  have mid_off {f : H.edgeSet} (ne : f ≠ e) (i : Fin k) : o.midVertex (f,i) ∉ D := by
    rintro (h|⟨j,h⟩)
    · exact h.elim (o.mid_off _ a) (o.mid_off _ b)
    · exact ne (mid_eq h.symm)
  have included : D ⊆ S := by
    rintro x (h|⟨i,rfl⟩)
    · rcases h with rfl|h
      · exact Or.inl ((marks.1 _).mpr ⟨a,rfl⟩)
      · rw [Set.mem_singleton_iff.mp h]
        exact Or.inl ((marks.1 _).mpr ⟨b,rfl⟩)
    · exact Or.inr (o.middle_at marks _)
  let R := {x : B | x ≠ a ∧ x ≠ b}
  obtain ⟨c,hc⟩ : R.Nonempty := by
    apply Classical.byContradiction
    intro empty
    have hsub : (Finset.univ : Finset B) ⊆ {a,b} := by
      intro x _
      by_contra h
      exact empty ⟨x,by simpa [R,not_or] using h⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_univ,Finset.card_pair ab.ne] at h
    omega
  let root : {v // v ∉ D} := ⟨o.corners c,corner_off hc.1 hc.2⟩
  let X := patchSet G.graph D root
  have extend {u v : V} (old : u ∈ X) (safe : v ∉ D) (uv : G.graph.Adj u v) : v ∈ X :=
    ⟨safe,old.choose_spec.trans (SimpleGraph.Adj.reachable (show (G.graph.induce Dᶜ).Adj ⟨u,old.choose⟩ ⟨v,safe⟩ from uv))⟩
  have corners (v : R) : o.corners v ∈ X := by
    have path := ((H.induce R).reachable_iff_reflTransGen _ _).mp (del ⟨c,hc⟩ v)
    induction path with
    | refl => exact ⟨root.property,.refl _⟩
    | @tail x y _ xy ih =>
      let f : H.edgeSet := ⟨s(x.val,y.val),xy⟩
      have ne : f ≠ e := by
        intro h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with direct | rev
        · exact x.property.1 direct.1
        · exact x.property.2 rev.1
      let i : Fin k := ⟨0,by omega⟩
      have mid := extend ih (mid_off ne i) (pin_edge o f i (Sym2.mem_mk_left ..))
      exact extend mid (corner_off y.property.1 y.property.2) (pin_edge o f i (Sym2.mem_mk_right ..)).symm
  have mids (f : H.edgeSet) (ne : f ≠ e) (i : Fin k) : o.midVertex (f,i) ∈ X := by
    obtain ⟨u,v,ends⟩ : ∃ u v, f.val=s(u,v) := Sym2.inductionOn f.val fun u v => ⟨u,v,rfl⟩
    have uv : H.Adj u v := (show s(u,v) ∈ H.edgeSet from ends ▸ f.property)
    have one : u ∈ R ∨ v ∈ R := by
      apply Classical.byContradiction
      intro h
      have no := not_or.mp h
      have only (x : B) (h : x ∉ R) : x=a ∨ x=b := or_iff_not_imp_left.mpr (fun ha => Classical.byContradiction fun hb => h ⟨ha,hb⟩)
      rcases only u no.1 with rfl | rfl <;> rcases only v no.2 with rfl | rfl
      all_goals first | exact uv.ne rfl | exact ne (Subtype.ext ends) | exact ne (Subtype.ext (ends.trans (Sym2.eq_swap ..)))
    rcases one with hu | hv
    · exact extend (corners ⟨u,hu⟩) (mid_off ne i) (pin_edge o f i (ends ▸ Sym2.mem_mk_left ..))
    · exact extend (corners ⟨v,hv⟩) (mid_off ne i) (pin_edge o f i (ends ▸ Sym2.mem_mk_right ..))
  have touch (i : Fin k) : strand i ∈ contacts G.graph X := by
    have pos := o.outsideBundle_positive marks size three (e,i)
    obtain ⟨y,hy⟩ : ∃ y, 0 < outsideBundle G o.marks (strand i) y := by
      apply not_forall_not.mp
      intro none
      exact (not_le_of_gt pos) (Finset.sum_nonpos fun y _ => le_of_not_gt (none y))
    have data : SkeletonContact G.graph S (strand i) y ∧ incidence G o.marks (strand i) y = 0 ∧
        ((incidence G o.marks) * (incidence G o.marks)ᵀ) (strand i) y ≠ 2 := by
      apply Classical.byContradiction
      intro none
      have no : ¬ (o.marks.middle (profile G (strand i) (strand i)) ∧
          SkeletonContact G.graph S (strand i) y ∧ incidence G o.marks (strand i) y = 0 ∧
          ((incidence G o.marks) * (incidence G o.marks)ᵀ) (strand i) y ≠ 2) := fun h => none h.2
      dsimp only [S] at no
      exact (lt_irrefl (0 : ℝ)) (by simpa only [outsideBundle,indicator,if_neg no] using hy)
    apply rest_touches included root (Or.inr ⟨i,rfl⟩) _ data.1
    obtain ⟨v|⟨f,j⟩,rfl⟩ := (o.subdivision_support marks ▸ data.1.2.1 : y ∈ range o.vertex)
    · have zero := data.2.1
      change incidence G o.marks (o.midVertex (e,i)) (o.corners v) = 0 at zero
      rw [o.incidence_ends marks (e,i) rfl] at zero
      have notEnds : ¬ (o.corners v = o.corners a ∨ o.corners v = o.corners b) := by
        intro h
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa only [indicator,if_pos h] using zero)
      exact corners ⟨v,fun eq => notEnds (Or.inl (congrArg o.corners eq)),fun eq => notEnds (Or.inr (congrArg o.corners eq))⟩
    · exact mids f (fun eq => data.2.2 ((o.same_bundle_iff marks (e,i) (f,j)).mpr eq.symm)) j
  have single (x : V) : (G.graph.induce ({x} : Set V)).Connected := by
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x,rfl⟩,fun v => (show v = ⟨x,rfl⟩ from Subtype.ext v.property) ▸ .refl _⟩
  have notX (x) (bad : x ∈ D) : x ∉ X := fun h => h.choose bad
  refine ⟨{o.corners a},{o.corners b},X,Finset.univ.map strand,single _,single _,patchSet_connected _,
    Set.disjoint_singleton_left.mpr (o.corners.injective.ne ab.ne),
    Set.disjoint_singleton_left.mpr (notX _ (Or.inl (Or.inl rfl))),
    Set.disjoint_singleton_left.mpr (notX _ (Or.inl (Or.inr rfl))),by simpa using many,?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
  exact ⟨⟨o.mid_off _ a,o.corners a,rfl,pin_edge o e i (Sym2.mem_mk_left ..)⟩,
    ⟨o.mid_off _ b,o.corners b,rfl,pin_edge o e i (Sym2.mem_mk_right ..)⟩,touch i⟩

/-- Afirmación 31. Basta la conexidad del núcleo después de borrar los dos
extremos de una arista. Se elige esa arista para construir el menor. -/
theorem Occurrence.parallelMultiplicity_le_two (o : Occurrence G (subdivision H k))
    (size : 3 ≤ Fintype.card B) (conn : H.Connected) {a b : B} (ab : H.Adj a b)
    (del : (H.induce {v | v ≠ a ∧ v ≠ b}).Preconnected) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) : k ≤ 2 := by
  classical
  by_contra! many
  have large : 3 ≤ k := many
  letI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have marks := o.subdivision_marks (fun x => by
    obtain ⟨t,ne⟩ := exists_ne x
    obtain ⟨p⟩ := conn.preconnected x t
    obtain ⟨y,xy⟩ : ∃ y, H.Adj x y := by
      cases p with
      | nil => exact (ne rfl).elim
      | cons edge _ => exact ⟨_,edge⟩
    let e : H.edgeSet := ⟨s(x,y),xy⟩
    let f (i : Fin 3) : B ⊕ (H.edgeSet × Fin k) := .inr (e,Fin.castLE large i)
    have inj : Function.Injective f := fun _ _ eq => Fin.ext (congrArg (fun p : H.edgeSet × Fin k => p.2.val) (Sum.inr.inj eq))
    exact ⟨f 0,f 1,f 2,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..,
      inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩)
  have excludes : ForbidsK33Minor := fun J planar => forbidsK33_of_bipartiteMinorEdgeBound
    (bipartiteMinorEdgeBound_of_euler planarMinorClosure Tutte.planeSubdivisionFaces) J planar
  exact excludes G.graph planar (contact_minor (three_strands_minor o marks three size large ab del))

end PlanarWL.Article
