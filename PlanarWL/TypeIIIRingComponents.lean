import PlanarWL.TypeIIIRingContacts

/-! El menor de la figura 5 de Kiefer y Neuen. Se retienen dos marcas
paralelas, sus extremos, el resto del anillo y la componente exterior. -/

namespace PlanarWL.Article

open Set
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

private def Linked {J : SimpleGraph V} (X Y : Set V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, J.Adj x y

omit [Fintype V] in
private theorem fan_minor {J : SimpleGraph V} (p q : Fin 2 ↪ V) (A B : Set V)
    (conA : (J.induce A).Connected) (conB : (J.induce B).Connected)
    (apart : Disjoint A B) (cross : ∀ i j, J.Adj (p i) (q j))
    (pA : ∀ i, p i ∉ A) (qB : ∀ j, q j ∉ B)
    (pB : ∀ i, p i ∈ contacts J B) (qA : ∀ i, q i ∈ contacts J A)
    (joined : Linked (J:=J) A B) : Nonempty (MinorModel K33 J) := by
  let triple (v : Fin 2 ↪ V) (U : Set V) : Fin 3 → Set V := ![{v 0},{v 1},U]
  let L := triple p A
  let R := triple q B
  have con (v : Fin 2 ↪ V) (U : Set V) (h : (J.induce U).Connected) (i : Fin 3) : (J.induce (triple v U i)).Connected := by
    have single (x : V) : (J.induce ({x} : Set V)).Connected :=
      (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨x,rfl⟩,fun u => (show u = ⟨x,rfl⟩ from Subtype.ext u.property) ▸ .refl _⟩
    fin_cases i <;> first | apply single | exact h
  have dis (v : Fin 2 ↪ V) (U : Set V) (off : ∀ i,v i ∉ U) (i j : Fin 3) (ne : i ≠ j) :
      Disjoint (triple v U i) (triple v U j) := by
    have h : Disjoint ({v 0} : Set V) {v 1} := Set.disjoint_singleton_left.mpr (v.injective.ne (by decide))
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact h | exact h.symm |
      exact Set.disjoint_singleton_left.mpr (off _) | exact Set.disjoint_singleton_right.mpr (off _)
  have separate (i j : Fin 3) : Disjoint (L i) (R j) := by
    fin_cases i <;> fin_cases j <;> first | exact apart |
      exact Set.disjoint_singleton_left.mpr (cross _ _).ne |
      exact Set.disjoint_singleton_left.mpr (pB _).1 | exact Set.disjoint_singleton_right.mpr (qA _).1
  have ends (i j : Fin 3) : Linked (J:=J) (L i) (R j) := by
    have singles (i j) : Linked (J:=J) {p i} {q j} := ⟨p i,rfl,q j,rfl,cross i j⟩
    have left (i) : Linked (J:=J) {p i} B := by obtain ⟨y,hy,e⟩ := (pB i).2; exact ⟨p i,rfl,y,hy,e.symm⟩
    have right (j) : Linked (J:=J) A {q j} := by obtain ⟨x,hx,e⟩ := (qA j).2; exact ⟨x,hx,q j,rfl,e⟩
    fin_cases i <;> fin_cases j <;> first | exact singles _ _ | exact left _ | exact right _ | exact joined
  refine ⟨⟨Sum.elim L R,?_,?_,?_⟩⟩
  · rintro (i|i)
    · exact con p A conA i
    · exact con q B conB i
  · rintro (i|i) (j|j) ne
    · exact dis p A pA i j (fun h => ne (congrArg Sum.inl h))
    · exact separate i j
    · exact (separate j i).symm
    · exact dis q B qB i j (fun h => ne (congrArg Sum.inr h))
  · rintro (i|i) (j|j) adj
    · simp [K33,completeBipartiteGraph] at adj
    · exact ends i j
    · obtain ⟨x,hx,y,hy,h⟩ := ends j i
      exact ⟨y,hy,x,hx,h.symm⟩
    · simp [K33,completeBipartiteGraph] at adj

omit [Fintype V] in
private theorem patch_of_smaller_cut {J : SimpleGraph V} {S F : Set V} (sub : F ⊆ S) (r : {v // v ∉ F})
    {z : V} (inX : z ∈ patchSet J F r) (off : z ∉ S) : patchSet J S ⟨z,off⟩ ⊆ patchSet J F r := by
  rintro v ⟨hv,path⟩
  exact ⟨fun h => hv (sub h),inX.choose_spec.trans (path.map (J.induceHomOfLE (Set.compl_subset_compl.mpr sub)).toHom)⟩

/-- El camino exterior desde la marca al resto puede prolongar la tercera
rama sin atravesar la componente exterior de la figura 5. -/
private theorem contact_rest (d : ComponentExterior G a b) {S U : Set V}
    (sub : d.comp.val.supp ⊆ S) (marked : U ⊆ S) (r : {v // v ∉ U ∪ d.patch}) {x y : V}
    (hx : x ∈ U) (inside : x ∈ d.comp.val.supp) (no : x ∉ d.boundary)
    (good : y ∈ patchSet G.graph (U ∪ d.patch) r) (touch : SkeletonContact G.graph S x y) :
    x ∈ contacts G.graph (patchSet G.graph (U ∪ d.patch) r) := by
  let A := contactBranch G.graph S y x
  have safe : A ⊆ (U ∪ d.patch)ᶜ := by
    intro v hv
    rintro (pin|inX)
    · exact good.choose (Or.inl (contactBranch_pin (marked pin) hv ▸ pin))
    · rcases hv with eq|⟨off,_,hit⟩
      · exact good.choose (Or.inr (eq ▸ inX))
      · obtain ⟨_,w,hw,wx⟩ := hit
        exact no ⟨fun h => h.choose inside,w,patch_of_smaller_cut sub d.root inX off hw,wx⟩
  obtain ⟨z,hz,zx⟩ := contactBranch_edge touch.symm
  have path := ((contactBranch_connected (J:=G.graph) (S:=S) y x).preconnected ⟨y,Or.inl rfl⟩ ⟨z,hz⟩).map
    (G.graph.induceHomOfLE safe).toHom
  exact ⟨fun h => h.choose (Or.inl hx),z,⟨safe hz,good.choose_spec.trans path⟩,zx⟩

private theorem other_neighbor {n : ℕ} (i j : Fin (n+3)) :
    ∃ v, (SimpleGraph.cycleGraph (n+3)).Adj i v ∧ v ≠ j := by
  let H := SimpleGraph.cycleGraph (n+3)
  have card : 1 < (H.neighborFinset i).card := by rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.cycleGraph_degree_three_le]; decide
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp card
  by_cases uj : u = j
  · exact ⟨v,(H.mem_neighborFinset i v).mp hv,fun eq => ne (uj.trans eq.symm)⟩
  · exact ⟨u,(H.mem_neighborFinset i u).mp hu,uj⟩

theorem ComponentExterior.no_cycle (d : ComponentExterior G a b) {n k : ℕ} (size : 3 ≤ n) (pos : 0 < k)
    (iso : subdivision (SimpleGraph.cycleGraph n) k ≃g (skeleton G a b).induce d.comp.val.supp)
    (excess : TypeIIIColor (skeleton G a b)) (planar : Planar G.graph) (three : ThreeConnected G.graph) : False := by
  obtain ⟨n,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  let H := SimpleGraph.cycleGraph (n+3)
  let f := d.placement iso
  let K := skeleton G a b
  let S := markedSet G (endMark G a b)
  let high (i : Fin (n+3)) := f (.inl i)
  let low (e : H.edgeSet) (i : Fin k) := f (.inr (e,i))
  have base : H.Adj 0 1 := SimpleGraph.pathGraph_le_cycleGraph (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp)))
  let e : H.edgeSet := ⟨s(0,1),base⟩
  have two := cycle_has_two_strands (branch_of_edge_excess _ (excess d.comp)) pos iso
  let iz : Fin k := ⟨0,pos⟩
  let p : Fin 2 ↪ V := ⟨fun i => high (Fin.castLE (by omega) i),fun _ _ h => Fin.ext
    (congrArg (fun z : Fin (n+3) => z.val) (Sum.inl.inj (f.injective h)))⟩
  let q : Fin 2 ↪ V := ⟨fun i => low e (Fin.castLE two i),fun _ _ h => Fin.ext
    (congrArg (fun w : H.edgeSet × Fin k => w.2.val) (Sum.inr.inj (f.injective h)))⟩
  have inc (w : H.edgeSet) (i : Fin k) (v : Fin (n+3)) (hv : v ∈ w.val) : K.Adj (high v) (low w i) := d.copy_edge iso hv
  have high_inj : Function.Injective high := fun _ _ h => Sum.inl.inj (f.injective h)
  have mixed (w : H.edgeSet) (j : Fin k) (i : Fin (n+3)) : low w j ≠ high i := fun h => Sum.noConfusion (f.injective h)
  have different {w v : H.edgeSet} {j l : Fin k} (ne : w ≠ v) : low w j ≠ low v l :=
    fun eq => ne (congrArg Prod.fst (Sum.inr.inj (f.injective eq)))
  have inside (x) : f x ∈ d.comp.val.supp := (iso x).property
  have offX (x) : f x ∉ d.patch := fun h => h.choose (inside x)
  have sub : d.comp.val.supp ⊆ S := by
    intro x hx
    obtain ⟨w,edge⟩ := d.comp.exists_adj hx
    exact (active_marked d.edge x).mpr ⟨w,edge.symm⟩
  let U : Set V := {high 0,high 1} ∪ range (low e)
  have lower (i) : low e i ∈ U := Or.inr ⟨i,rfl⟩
  have marked : U ⊆ S := by
    rintro x ((h|h)|⟨i,rfl⟩)
    · exact h ▸ sub (inside (.inl 0))
    · exact (Set.mem_singleton_iff.mp h) ▸ sub (inside (.inl 1))
    · exact sub (inside (.inr (e,i)))
  let R := {v : Fin (n+3) | v ≠ 0 ∧ v ≠ 1}
  have safeHigh (i : R) : high i ∉ U ∪ d.patch := by
    rintro (((h|h)|⟨j,h⟩)|h)
    · exact i.property.1 (high_inj h)
    · exact i.property.2 (high_inj h)
    · exact mixed e j i h
    · exact offX _ h
  have safeLow (w : H.edgeSet) (ne : w ≠ e) (j : Fin k) : low w j ∉ U ∪ d.patch := by
    rintro (((h|h)|⟨i,h⟩)|h)
    · exact mixed w j 0 h
    · exact mixed w j 1 h
    · exact different ne h.symm
    · exact offX _ h
  let c : R := ⟨⟨2,by omega⟩,by constructor <;> intro h <;> have := congrArg Fin.val h <;> simp at this⟩
  let root : {x // x ∉ U ∪ d.patch} := ⟨high c,safeHigh c⟩
  let rest := patchSet G.graph (U ∪ d.patch) root
  have extend {x y : V} (old : x ∈ rest) (safe : y ∉ U ∪ d.patch) (xy : G.graph.Adj x y) : y ∈ rest :=
    ⟨safe,old.choose_spec.trans (SimpleGraph.Adj.reachable (show (G.graph.induce (U ∪ d.patch)ᶜ).Adj ⟨x,old.choose⟩ ⟨y,safe⟩ from xy))⟩
  have highs (y : R) : high y ∈ rest := by
    have path := ((H.induce R).reachable_iff_reflTransGen _ _).mp (cycle_survivors n c y)
    induction path with
    | refl => exact ⟨root.property,.refl _⟩
    | @tail i j _ edge ih =>
      let w : H.edgeSet := ⟨s(i.val,j.val),edge⟩
      have ne : w ≠ e := by
        intro same
        rcases Sym2.eq_iff.mp (congrArg Subtype.val same) with h|h
        · exact i.property.1 h.1
        · exact i.property.2 h.1
      have mid := extend ih (safeLow w ne iz) (inc w iz i (Sym2.mem_mk_left ..)).1
      exact extend mid (safeHigh j) (inc w iz j (Sym2.mem_mk_right ..)).1.symm
  have lows (w : H.edgeSet) (ne : w ≠ e) (i : Fin k) : low w i ∈ rest := by
    obtain ⟨x,y,ends⟩ : ∃ x y, w.val=s(x,y) := Sym2.inductionOn w.val fun x y => ⟨x,y,rfl⟩
    have xy : H.Adj x y := (show s(x,y) ∈ H.edgeSet from ends ▸ w.property)
    have one : x ∈ R ∨ y ∈ R := by
      by_contra! none
      have only {z : Fin (n+3)} (out : z ∉ R) : z = 0 ∨ z = 1 := or_iff_not_imp_left.mpr (fun hz => Classical.byContradiction (fun ho => out ⟨hz,ho⟩))
      rcases only none.1 with h|h <;> rcases only none.2 with h'|h' <;> subst x <;> subst y
      all_goals first | exact xy.ne rfl | exact ne (Subtype.ext ends) | exact ne (Subtype.ext (ends.trans (Sym2.eq_swap ..)))
    rcases one with h|h
    · exact extend (highs ⟨x,h⟩) (safeLow w ne i) (inc w i x (ends ▸ Sym2.mem_mk_left ..)).1
    · exact extend (highs ⟨y,h⟩) (safeLow w ne i) (inc w i y (ends ▸ Sym2.mem_mk_right ..)).1
  have p_in (i) : p i ∈ U := by fin_cases i <;> first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl)
  have cross (i j) : G.graph.Adj (p i) (q j) := by
    fin_cases i
    · exact (inc e _ 0 (Sym2.mem_mk_left ..)).1
    · exact (inc e _ 1 (Sym2.mem_mk_right ..)).1
  have outside (x) (hx : x ∈ U) : x ∉ rest := fun h => h.choose (Or.inl hx)
  have separate : Disjoint rest d.patch := Set.disjoint_left.mpr fun _ h hx => h.choose (Or.inr hx)
  have crc := patchSet_connected (J:=G.graph) root
  have cxc := patchSet_connected (J:=G.graph) d.root
  have exclude := forbidsK33_of_bipartiteMinorEdgeBound
    (bipartiteMinorEdgeBound_of_euler planarMinorClosure Tutte.planeSubdivisionFaces) G.graph planar
  by_cases hit : ∃ i, low e i ∈ d.boundary
  · obtain ⟨j,hj⟩ := hit
    have move {w : H.edgeSet} (v : Fin (n+3)) (he : v ∈ e.val) (hw : v ∈ w.val) (l) : low w l ∈ d.boundary :=
      (d.transfer (inside (.inr (e,j))) (inside (.inr (w,l))) (skeleton_two_steps (inc e j v he).symm (inc w l v hw))).mp hj
    have around (v u : Fin (n+3)) (eq : e.val=s(v,u)) :
        ∃ w : H.edgeSet, w ≠ e ∧ v ∈ w.val := by
      obtain ⟨z,vz,ne⟩ := other_neighbor v u
      let w : H.edgeSet := ⟨s(v,z),vz⟩
      refine ⟨w,fun same => ne (Sym2.congr_right.mp ((congrArg Subtype.val same).trans eq)),Sym2.mem_mk_left ..⟩
    obtain ⟨w,ne,vw⟩ := around 0 1 rfl
    obtain ⟨w',ne',vw'⟩ := around 1 0 (Sym2.eq_swap ..)
    have hitRest (i : Fin 2) : p i ∈ contacts G.graph rest := by
      refine ⟨outside _ (p_in i),?_⟩
      fin_cases i
      · exact ⟨low w iz,lows w ne iz,(inc w iz 0 vw).1.symm⟩
      · exact ⟨low w' iz,lows w' ne' iz,(inc w' iz 1 vw').1.symm⟩
    obtain ⟨x,hx,edge⟩ := (move 0 (Sym2.mem_mk_left ..) vw iz).2
    exact exclude (fan_minor p q d.patch rest cxc crc separate.symm cross (fun _ => offX _)
      (fun i => outside _ (lower (Fin.castLE two i))) hitRest
      (fun i => move 0 (Sym2.mem_mk_left ..) (Sym2.mem_mk_left ..) (Fin.castLE two i))
      ⟨x,hx,low w iz,lows w ne iz,edge⟩)
  · have no (i) : low e i ∉ d.boundary := fun h => hit ⟨i,h⟩
    have highColor (v : Fin (n+3)) : profile G (high 0) (high 0) = profile G (high v) (high v) := by
      have path := (H.reachable_iff_reflTransGen _ _).mp (SimpleGraph.cycleGraph_connected.preconnected 0 v)
      induction path with
      | refl => rfl
      | @tail u v _ uv ih =>
        let w : H.edgeSet := ⟨s(u,v),uv⟩
        exact ih.trans (skeleton_two_steps (inc w iz u (Sym2.mem_mk_left ..)) (inc w iz v (Sym2.mem_mk_right ..)).symm)
    have hit0 := (d.hits_edges three (inside (.inl 0)) (inc e iz 0 (Sym2.mem_mk_left ..))).resolve_right (no iz)
    have allHigh (v) : high v ∈ d.boundary := (d.transfer (inside (.inl 0)) (inside (.inl v)) (highColor v)).mp hit0
    have reach (i : Fin k) : low e i ∈ contacts G.graph rest := by
      have ce : c.val ∉ e.val := fun h => (Sym2.mem_iff.mp h).elim c.property.1 c.property.2
      obtain ⟨y,hy,touch,not0,not1,notMid⟩ := d.strand_contact iso pos three e rfl ce no i
      apply contact_rest d sub marked root (lower i) (inside (.inr (e,i))) (no i) _ touch
      obtain ⟨z,eq⟩ := iso.surjective (⟨y,hy⟩ : d.comp.val.supp)
      have same : f z = y := congrArg Subtype.val eq
      obtain v|⟨w,j⟩ := z
      · exact same ▸ highs ⟨v,fun eq => not0 (same.symm.trans (congrArg high eq)),fun eq => not1 (same.symm.trans (congrArg high eq))⟩
      · exact same ▸ lows w (fun h => notMid j (same.symm.trans (congrArg (fun t => low t j) h))) j
    obtain ⟨x,hx,edge⟩ := (allHigh c).2
    exact exclude (fan_minor p q rest d.patch crc cxc separate cross (fun i => outside _ (p_in i)) (fun _ => offX _)
      (fun i => allHigh (Fin.castLE (by omega) i)) (fun i => reach (Fin.castLE two i)) ⟨high c,highs c,x,hx,edge.symm⟩)

end PlanarWL.Article
