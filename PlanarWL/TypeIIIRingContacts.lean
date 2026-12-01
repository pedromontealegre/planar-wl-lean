import PlanarWL.TypeIIIPolyhedralComponents
import PlanarWL.TypeIIIModels

/-! En la figura 5 de Kiefer y Neuen, borrar los dos extremos de un haz
deja un camino en el núcleo. El color del par reconoce los otros intermedios
del haz por sus dos vecinos. -/

namespace PlanarWL.Article

open Set
open scoped Classical
variable {V B : Type} [Fintype V] {G : Graph V} {a b : V}

private theorem skeleton_adj_agrees {x y u v : V} (color : profile G x y = profile G u v) :
    (skeleton G a b).Adj x y ↔ (skeleton G a b).Adj u v :=
  and_congr (adj_of_atom (profile_atom color)) (Iff.of_eq (congrArg (edgeNames G a b) color))

private def Twins (J : SimpleGraph V) (x y : V) := ∀ w, J.Adj x w ↔ J.Adj w y

private theorem twins_agree {x y u v : V} (color : profile G x y = profile G u v) :
    Twins (skeleton G a b) x y ↔ Twins (skeleton G a b) u v := by
  have transfer {i j l m : V} (h : profile G i j = profile G l m) (tw : Twins (skeleton G a b) i j) :
      Twins (skeleton G a b) l m := by
    obtain ⟨σ,hσ⟩ := match_witnesses h
    intro z
    obtain ⟨w,rfl⟩ := σ.surjective z
    exact (skeleton_adj_agrees (hσ w).1).symm.trans ((tw w).trans (skeleton_adj_agrees (hσ w).2))
  exact ⟨transfer color,transfer color.symm⟩

variable {H : SimpleGraph B} {k : ℕ}

private theorem ring_twins (d : ComponentExterior G a b)
    (iso : subdivision H k ≃g (skeleton G a b).induce d.comp.val.supp) (pos : 0 < k)
    (e : H.edgeSet) (i : Fin k) (y : V) :
    Twins (skeleton G a b) (d.placement iso (.inr (e,i))) y ↔
      ∃ j : Fin k, d.placement iso (.inr (e,j)) = y := by
  let f := d.placement iso
  let J := skeleton G a b
  obtain ⟨u,v,ends⟩ : ∃ u v, e.val = s(u,v) := Sym2.inductionOn e.val fun u v => ⟨u,v,rfl⟩
  have uv : H.Adj u v := (show s(u,v) ∈ H.edgeSet from ends ▸ e.property)
  have endEdge (x : B) (hx : x ∈ e.val) : J.Adj (f (.inr (e,i))) (f (.inl x)) := d.copy_edge iso hx
  constructor
  · intro tw
    have atU := (tw (f (.inl u))).mp (endEdge u (ends ▸ Sym2.mem_mk_left ..))
    have atV := (tw (f (.inl v))).mp (endEdge v (ends ▸ Sym2.mem_mk_right ..))
    let z : d.comp.val.supp := ⟨y,(d.comp.val.mem_supp_congr_adj atU).mp (iso (.inl u)).property⟩
    obtain ⟨n,h⟩ := iso.surjective z
    have eq : f n = y := congrArg Subtype.val h
    rw [←eq] at atU atV
    have first := iso.map_rel_iff.mp (show (J.induce d.comp.val.supp).Adj (iso (.inl u)) (iso n) from atU)
    have last := iso.map_rel_iff.mp (show (J.induce d.comp.val.supp).Adj (iso (.inl v)) (iso n) from atV)
    obtain x|⟨w,j⟩ := n
    · exact (pos.ne' first.1).elim
    · have same : w = e := by
        apply Subtype.ext
        obtain ⟨p,q,pair⟩ : ∃ p q, w.val = s(p,q) := Sym2.inductionOn w.val fun p q => ⟨p,q,rfl⟩
        rw [pair,ends,Sym2.eq_iff]
        change u ∈ w.val at first
        change v ∈ w.val at last
        rw [pair,Sym2.mem_iff] at first last
        rcases first with hu|hu <;> rcases last with hv|hv
        · exact (uv.ne (hu.trans hv.symm)).elim
        · exact Or.inl ⟨hu.symm,hv.symm⟩
        · exact Or.inr ⟨hv.symm,hu.symm⟩
        · exact (uv.ne (hu.trans hv.symm)).elim
      exact ⟨j,same ▸ eq⟩
  · rintro ⟨j,rfl⟩ w
    have swapSlots (l m : Fin k) (h : J.Adj (f (.inr (e,l))) w) : J.Adj (f (.inr (e,m))) w := by
      let v : d.comp.val.supp := ⟨w,(d.comp.val.mem_supp_congr_adj h).mp (iso (.inr (e,l))).property⟩
      obtain ⟨z,hz⟩ := iso.surjective v
      have eq : f z = w := congrArg Subtype.val hz
      rw [←eq] at h ⊢
      have edge := iso.map_rel_iff.mp (show (J.induce d.comp.val.supp).Adj (iso (.inr (e,l))) (iso z) from h)
      apply d.copy_edge iso
      cases z <;> exact edge
    exact ⟨fun h => (swapSlots i j h).symm,fun h => swapSlots j i h.symm⟩

/-- Cada intermedio del haz tiene un contacto con la componente fuera
de los extremos y de todos sus gemelos, si el exterior no toca el haz. -/
theorem ComponentExterior.strand_contact (d : ComponentExterior G a b)
    (iso : subdivision H k ≃g (skeleton G a b).induce d.comp.val.supp) (pos : 0 < k)
    (three : ThreeConnected G.graph) (e : H.edgeSet) {u v w : B} (ends : e.val = s(u,v)) (other : w ∉ e.val)
    (off : ∀ j, d.placement iso (.inr (e,j)) ∉ d.boundary) (i : Fin k) :
    let f := d.placement iso
    ∃ y, y ∈ d.comp.val.supp ∧ SkeletonContact G.graph (markedSet G (endMark G a b)) (f (.inr (e,i))) y ∧
      y ≠ f (.inl u) ∧ y ≠ f (.inl v) ∧ ∀ j, y ≠ f (.inr (e,j)) := by
  let f := d.placement iso
  let K := skeleton G a b
  let S := markedSet G (endMark G a b)
  let U : Finset V := {f (.inl u),f (.inl v)}
  let A := {x : V // x ∈ S ∧ x ∉ U}
  let J : SimpleGraph A := ⟨fun x y => SkeletonContact G.graph S x.val y.val,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
  let mid (j : Fin k) := f (.inr (e,j))
  have ab : u ≠ v := (show H.Adj u v from (show s(u,v) ∈ H.edgeSet from ends ▸ e.property)).ne
  have ends_ne : f (.inl u) ≠ f (.inl v) := f.injective.ne (Sum.inl_injective.ne ab)
  have mem (z) : f z ∈ S := by
    obtain ⟨t,ht⟩ := d.comp.exists_adj (iso z).property
    exact (active_marked d.edge _).mpr ⟨t,ht.symm⟩
  have apart (j : Fin k) (x : B) : mid j ≠ f (.inl x) := fun h => Sum.noConfusion (f.injective h)
  let start : A := ⟨mid i,mem _,by simp [U,apart]⟩
  let dest : A := ⟨f (.inl w),mem _,by
    simp only [U,Finset.mem_insert,Finset.mem_singleton,EmbeddingLike.apply_eq_iff_eq,Sum.inl.injEq]
    simpa only [ends,Sym2.mem_iff] using other⟩
  have connected : J.Preconnected := preconnected_contact_trace G.graph S U (three.2 U (by simp [U,ends_ne]))
  have exit : ∃ x y : A, x.val ∈ range mid ∧ y.val ∉ range mid ∧ J.Adj x y := by
    by_contra! no
    have stay {x : A} (path : Relation.ReflTransGen J.Adj start x) : x.val ∈ range mid := by
      induction path with
      | refl => exact ⟨i,rfl⟩
      | @tail x y _ h ih => exact Classical.byContradiction (fun out => no x y ih out h)
    obtain ⟨j,hj⟩ := stay ((J.reachable_iff_reflTransGen _ _).mp (connected start dest))
    exact apart j w hj
  obtain ⟨x,y,⟨j,hj⟩,away,hit⟩ := exit
  change SkeletonContact G.graph S x.val y.val at hit
  rw [←hj] at hit
  have inside {j : Fin k} {z : V} (touch : SkeletonContact G.graph S (mid j) z) : z ∈ d.comp.val.supp :=
    Classical.byContradiction fun no => off j (d.remote_contact (iso (.inr (e,j))).property touch no)
  have pin (j : Fin k) (x : B) (hx : x ∈ e.val) : K.Adj (mid j) (f (.inl x)) := d.copy_edge iso hx
  have noEdge : ¬ K.Adj (mid j) y.val := by
    intro adj
    let y' : d.comp.val.supp := ⟨y.val,inside hit⟩
    obtain ⟨z,eq⟩ := iso.surjective y'
    have hz : f z = y.val := congrArg Subtype.val eq
    rw [←hz] at adj
    have adj' := iso.map_rel_iff.mp (show (K.induce d.comp.val.supp).Adj (iso (.inr (e,j))) (iso z) from adj)
    obtain t|q := z
    · change t ∈ e.val at adj'
      rw [ends,Sym2.mem_iff] at adj'
      exact y.property.2 (hz ▸ (by rcases adj' with rfl|rfl <;> simp [U]))
    · exact adj'.elim
  have noTwins : ¬ Twins K (mid j) y.val := fun t => away ((ring_twins d iso pos e j y.val).mp t)
  have diag := skeleton_two_steps (pin j u (ends ▸ Sym2.mem_mk_left ..)) (pin i u (ends ▸ Sym2.mem_mk_left ..)).symm
  obtain ⟨σ,hσ⟩ := match_witnesses diag
  have color := (hσ y.val).1
  have touch := (skeletonContact_agrees G G (endMark G a b) color).mp hit
  have notAdj := (skeleton_adj_agrees (a:=a) (b:=b) color).not.mp noEdge
  have notTw := (twins_agree (a:=a) (b:=b) color).not.mp noTwins
  refine ⟨σ y.val,inside touch,touch,?_,?_,?_⟩
  · exact fun eq => notAdj (eq ▸ pin i u (ends ▸ Sym2.mem_mk_left ..))
  · exact fun eq => notAdj (eq ▸ pin i v (ends ▸ Sym2.mem_mk_right ..))
  · exact fun q eq => notTw ((ring_twins d iso pos e i _).mpr ⟨q,eq.symm⟩)

end PlanarWL.Article
