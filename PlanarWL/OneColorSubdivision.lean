import PlanarWL.OneColorSuppression

/-! Reconstrucción del grafo a partir de sus esquinas y del número común
de vértices intermedios por arista del núcleo. -/

namespace PlanarWL.Article
open scoped Classical

/-- Un isomorfismo de núcleos levanta a cualquier multiplicidad. -/
noncomputable def subdivisionCongr {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y}
    (f : K ≃g H) (k : ℕ) : subdivision K k ≃g subdivision H k where
  toEquiv := Equiv.sumCongr f.toEquiv (Equiv.prodCongr f.mapEdgeSet (Equiv.refl (Fin k)))
  map_rel_iff' := by
    have mem (x : X) (e : K.edgeSet) : f x ∈ (f.mapEdgeSet e).val ↔ x ∈ e.val := by
      change f x ∈ Sym2.map f e.val ↔ _
      rw [Sym2.mem_map]
      exact ⟨fun ⟨z,h,eq⟩ => f.injective eq ▸ h,fun h => ⟨x,h,rfl⟩⟩
    rintro (x|⟨e,i⟩) (y|⟨g,j⟩)
    · exact and_congr Iff.rfl f.map_rel_iff
    · exact mem x g
    · exact mem y e
    · rfl

namespace BivalentSide
variable {V : Type} [Fintype V] {J : SimpleGraph V} (d : BivalentSide J)

noncomputable def strand (m : Middles J) : (core J).edgeSet :=
  ⟨s(d.left m,d.right m),d.link m⟩

theorem strand_incident (m : Middles J) (a : Corners J) :
    a ∈ (d.strand m).val ↔ J.Adj m.val a.val := by
  change a ∈ s(d.left m,d.right m) ↔ _
  rw [Sym2.mem_iff,(d.end_spec m).2]
  simp only [Subtype.ext_iff]

theorem strand_eq_iff (m : Middles J) {a b : Corners J} (ab : (core J).Adj a b) :
    (d.strand m).val = s(a,b) ↔ J.Adj a.val m.val ∧ J.Adj m.val b.val := by
  have ends (z : Corners J) := d.strand_incident m z
  constructor
  · intro eq
    exact ⟨((ends a).mp (eq ▸ Sym2.mem_mk_left ..)).symm,(ends b).mp (eq ▸ Sym2.mem_mk_right ..)⟩
  · rintro ⟨am,mb⟩
    have ha : a = d.left m ∨ a = d.right m := Sym2.mem_iff.mp ((ends a).mpr am.symm)
    have hb : b = d.left m ∨ b = d.right m := Sym2.mem_iff.mp ((ends b).mpr mb)
    rcases ha with al|ar <;> rcases hb with bl|br
    · exact (ab.1 (al.trans bl.symm)).elim
    · rw [al,br]; rfl
    · rw [ar,bl]; exact Sym2.eq_swap ..
    · exact (ab.1 (ar.trans br.symm)).elim

private noncomputable def fiberEquivCommon {a b : Corners J} (ab : (core J).Adj a b) :
    {m : Middles J // d.strand m = ⟨s(a,b),ab⟩} ≃ {z // J.Adj a.val z ∧ J.Adj z b.val} where
  toFun m := ⟨m.val.val,(d.strand_eq_iff m.val ab).mp (congrArg Subtype.val m.property)⟩
  invFun z :=
    let m : Middles J := ⟨z.val,(d.opposite z.property.1).mp a.property⟩
    ⟨m,Subtype.ext ((d.strand_eq_iff m ab).mpr z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- El color del par de esquinas determina la cardinalidad de su fibra. -/
theorem uniform_fibers (e f : (core J).edgeSet) :
    Fintype.card {m // d.strand m = e} = Fintype.card {m // d.strand m = f} := by
  obtain ⟨e,he⟩ := e
  obtain ⟨f,hf⟩ := f
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c z =>
      exact Fintype.card_congr (((d.fiberEquivCommon he).trans
        (OneEdgeColor.commonEquiv (d.corner_pair he hf))).trans (d.fiberEquivCommon hf).symm)

private noncomputable def indexedMiddle {k : ℕ}
    (index : ∀ e : (core J).edgeSet, Fin k ≃ {m // d.strand m = e}) : (core J).edgeSet × Fin k ≃ Middles J :=
  (Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight index).trans (Equiv.sigmaFiberEquiv d.strand))

private noncomputable def rebuild {k : ℕ} (pos : 0 < k)
    (index : ∀ e : (core J).edgeSet, Fin k ≃ {m // d.strand m = e}) : subdivision (core J) k ≃g J := by
  classical
  let h := d.indexedMiddle index
  let types : Corners J ⊕ Middles J ≃ V :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => not_not.symm)).trans
      (Equiv.sumCompl fun x => J.degree x ≠ 2)
  let F := (Equiv.sumCongr (Equiv.refl _) h).trans types
  have ith (z : (core J).edgeSet × Fin k) : d.strand (h z) = z.1 := (index z.1 z.2).property
  have hit (c : Corners J) (z : (core J).edgeSet × Fin k) :
      J.Adj (h z).val c.val ↔ c ∈ z.1.val := by rw [←d.strand_incident,ith]
  refine ⟨F,?_⟩
  rintro (x|x) (y|y)
  · change J.Adj x.val y.val ↔ k = 0 ∧ _
    exact ⟨fun edge => (y.property ((d.opposite edge).mp x.property)).elim,fun h => (pos.ne' h.1).elim⟩
  · exact (J.adj_comm x.val (h y).val).trans (hit x y)
  · exact hit y x
  · change J.Adj (h x).val (h y).val ↔ False
    exact ⟨fun edge => ((d.opposite edge).mpr (h y).property (h x).property).elim,False.elim⟩

include d in
theorem uniform_subdivision : ∃ k, 0 < k ∧ Nonempty (subdivision (core J) k ≃g J) := by
  let m : Middles J := ⟨d.middle,d.two⟩
  let ref := d.strand m
  let k := Fintype.card {n // d.strand n = ref}
  have pos : 0 < k := Fintype.card_pos_iff.mpr ⟨m,rfl⟩
  let index (e : (core J).edgeSet) := Fintype.equivOfCardEq
    (show Fintype.card (Fin k) = Fintype.card {n // d.strand n = e} by rw [Fintype.card_fin]; exact d.uniform_fibers ref e)
  exact ⟨k,pos,⟨d.rebuild pos index⟩⟩

end BivalentSide
end PlanarWL.Article
