import PlanarWL.OneColorSeparators
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! Cortes de un grafo cúbico. Desde una separación por dos vértices se
extiende la bipartición minimizando el número de aristas del corte.
Cada vértice libre tiene a lo sumo una arista que cruza. -/

namespace PlanarWL.Article.CubicCut
open scoped Classical
variable {X : Type} [Fintype X] {H : SimpleGraph X}

def crosses (f : X → Bool) : Sym2 X → Prop := Sym2.lift ⟨fun x y => f x ≠ f y,fun _ _ => propext ne_comm⟩

noncomputable def cut (H : SimpleGraph X) (f : X → Bool) : Finset H.edgeSet :=
  Finset.univ.filter (fun e => crosses f e.val)
noncomputable def incident (H : SimpleGraph X) (x : X) : Finset H.edgeSet := Finset.univ.filter (fun e => x ∈ e.val)

theorem inc_card (v : X) : (incident H v).card=H.degree v := by
  let e : {z : H.edgeSet // v ∈ z.val} ≃ H.incidenceSet v :=
    ⟨fun z => ⟨z.val.val,H.edge_mem_incidenceSet_iff.mpr z.property⟩,
      fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  calc
    _ = Fintype.card {z : H.edgeSet // v ∈ z.val} := (Fintype.card_subtype _).symm
    _ = Fintype.card (H.incidenceSet v) := Fintype.card_congr e
    _ = _ := H.card_incidenceSet_eq_degree v

noncomputable def flip (f : X → Bool) (v z : X) := if z=v then !(f z) else f z

omit [Fintype X] in
theorem flip_cross (f : X → Bool) (v : X) (e : H.edgeSet) :
    crosses (flip f v) e.val ↔ if v ∈ e.val then ¬crosses f e.val else crosses f e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ne := (show H.Adj a b from he).ne
    change (flip f v a ≠ flip f v b) ↔ if v ∈ s(a,b) then ¬(f a ≠ f b) else (f a ≠ f b)
    by_cases va : v=a
    · subst v
      rw [if_pos (Sym2.mem_mk_left ..)]
      simp only [flip,if_pos rfl,if_neg ne.symm]
      cases f a <;> cases f b <;> decide
    by_cases vb : v=b
    · subst v
      rw [if_pos (Sym2.mem_mk_right ..)]
      simp only [flip,if_pos rfl,if_neg ne]
      cases f a <;> cases f b <;> decide
    rw [if_neg (fun h => (Sym2.mem_iff.mp h).elim va vb)]
    simp only [flip,if_neg (Ne.symm va),if_neg (Ne.symm vb)]

private theorem local_bound (f : X → Bool) (v : X) (reg : H.degree v=3)
    (opt : (cut H f).card ≤ (cut H (flip f v)).card) :
    ((incident H v).filter (fun e => crosses f e.val)).card ≤ 1 := by
  classical
  let I := incident H v
  let B := I.filter (fun e => crosses f e.val)
  let G := I.filter (fun e => ¬crosses f e.val)
  let S := Finset.univ.filter (fun e : H.edgeSet => v ∉ e.val ∧ crosses f e.val)
  have old : cut H f = S ∪ B := by ext e; simp [cut,S,B,I,incident]; tauto
  have new : cut H (flip f v) = S ∪ G := by
    ext e
    simp only [cut,S,G,I,incident,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,flip_cross]
    by_cases h : v ∈ e.val <;> simp [h]
  have disj {U : Finset H.edgeSet} (sub : U ⊆ I) : Disjoint S U := Finset.disjoint_left.mpr (by
    intro e he hU
    exact (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp (show e ∈ incident H v from sub hU)).2)
  have db : Disjoint S B := disj (Finset.filter_subset ..)
  have dg : Disjoint S G := disj (Finset.filter_subset ..)
  rw [old,new,Finset.card_union_of_disjoint db,Finset.card_union_of_disjoint dg] at opt
  have sum : B.card + G.card = I.card := Finset.filter_card_add_filter_neg_card_eq_card ..
  have card : I.card=3 := (inc_card v).trans reg
  change B.card ≤ 1
  omega

/-- Si cada corte propio contiene al menos tres aristas, la regularidad
cúbica da conexidad tras borrar dos vértices. -/
theorem three_of_cuts (inh : Nonempty X) (reg : ∀ v, H.degree v=3)
    (bound : ∀ f : X → Bool, (∃ x y, f x ≠ f y) → 3 ≤ (cut H f).card) : ThreeConnected H := by
  classical
  obtain ⟨v⟩ := inh
  have size := H.degree_lt_card_verts v
  rw [reg] at size
  refine ⟨size,fun D small x y => ?_⟩
  let K := H.induce {v | v ∉ D}
  by_contra apart
  change ¬K.Reachable x y at apart
  let b (z : {v // v ∉ D}) := decide (K.Reachable x z)
  have fixed {z w : {v // v ∉ D}} (zw : K.Adj z w) : b z=b w :=
    decide_eq_decide.mpr ⟨fun p => p.trans zw.reachable,fun p => p.trans zw.symm.reachable⟩
  let C := Finset.univ.filter (fun f : X → Bool => ∀ z : {v // v ∉ D}, f z.val=b z)
  have mem (f : X → Bool) : f ∈ C ↔ ∀ z : {v // v ∉ D}, f z.val=b z := by simp [C]
  let init (z : X) := if h : z ∉ D then b ⟨z,h⟩ else false
  obtain ⟨f,hf,least⟩ := Finset.exists_min_image C (fun f => (cut H f).card)
    ⟨init,(mem init).mpr fun z => dif_pos z.property⟩
  have agree := (mem f).mp hf
  have two := bound f ⟨x,y,by rw [agree x,agree y]; simp [b,apart,show K.Reachable x x from .refl _]⟩
  let bad (z : X) := (incident H z).filter (fun e => crosses f e.val)
  have cap (z : X) (hz : z ∈ D) : (bad z).card ≤ 1 := by
    apply local_bound f z (reg z)
    apply least _ ((mem _).mpr (fun w => ?_))
    have ne : w.val ≠ z := fun h => w.property (h ▸ hz)
    simp [flip,ne,agree w]
  have sub : cut H f ⊆ D.biUnion bad := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hit
      have cross : f a≠f b := (Finset.mem_filter.mp hit).2
      have endpoint : a ∈ D ∨ b ∈ D := by
        by_cases ha : a ∈ D
        · exact Or.inl ha
        by_cases hb : b ∈ D
        · exact Or.inr hb
        exact (cross ((agree ⟨a,ha⟩).trans ((fixed (show K.Adj ⟨a,ha⟩ ⟨b,hb⟩ from he)).trans (agree ⟨b,hb⟩).symm))).elim
      rcases endpoint with ha|hb
      · exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left ..⟩,cross⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_right ..⟩,cross⟩⟩
  have limit := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul D bad 1 cap)
  omega

/-- Un corte de menos de tres aristas separaría el grafo de líneas por
sus vértices correspondientes. -/
theorem cuts_of_line {V : Type} [Fintype V] {J : SimpleGraph V} (e : H.lineGraph ≃g J)
    (three : ThreeConnected J) (reg : ∀ v, H.degree v=3) (f : X → Bool)
    (proper : ∃ x y, f x ≠ f y) : 3 ≤ (cut H f).card := by
  classical
  by_contra! small
  let S := (cut H f).map e.toEquiv.toEmbedding
  have mem (g : H.edgeSet) : e g ∈ S ↔ crosses f g.val := by
    change e.toEquiv.toEmbedding g ∈ (cut H f).map e.toEquiv.toEmbedding ↔ _
    rw [Finset.mem_map']
    simp [cut]
  have edge (x : X) : ∃ g : H.edgeSet, x ∈ g.val ∧ ¬crosses f g.val := by
    have h : (cut H f).card < (incident H x).card := by rw [inc_card,reg]; exact small
    obtain ⟨g,hg,hn⟩ := Finset.exists_mem_not_mem_of_card_lt_card h
    exact ⟨g,(Finset.mem_filter.mp hg).2,fun cross => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross⟩)⟩
  have constant (g : H.edgeSet) (ok : ¬crosses f g.val) {a b : X} (ha : a ∈ g.val) (hb : b ∈ g.val) :
      f a=f b := by
    obtain ⟨g,hg⟩ := g
    induction g using Sym2.inductionOn with
    | _ x y =>
      change ¬(f x ≠ f y) at ok
      rcases Sym2.mem_iff.mp ha with rfl|rfl <;> rcases Sym2.mem_iff.mp hb with rfl|rfl <;> simp_all
  let T := {z : V | z ∉ S}
  let g (z : T) := e.symm z.val
  let color (z : T) := f (g z).val.out.1
  have off (z : T) : ¬crosses f (g z).val := fun h => z.property (e.apply_symm_apply z.val ▸ (mem (g z)).mpr h)
  have eq {z w : T} (zw : (J.induce T).Adj z w) : color z=color w := by
    have adj : H.lineGraph.Adj (g z) (g w) := e.symm.map_rel_iff.mpr zw
    obtain ⟨_,v,hz,hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
    exact (constant _ (off z) (Sym2.out_fst_mem _) hz).trans (constant _ (off w) hw (Sym2.out_fst_mem _))
  obtain ⟨x,y,ne⟩ := proper
  obtain ⟨h,xh,hh⟩ := edge x
  obtain ⟨k,yk,hk⟩ := edge y
  let u : T := ⟨e h,fun p => hh ((mem h).mp p)⟩
  let v : T := ⟨e k,fun p => hk ((mem k).mp p)⟩
  have path := three.2 S (by simpa [S] using (show (cut H f).card≤2 by omega)) u v
  have walk {w : T} (p : Relation.ReflTransGen (J.induce T).Adj u w) : color u=color w := by
    induction p with
    | refl => rfl
    | tail _ adj ih => exact ih.trans (eq adj)
  have colors := walk (((J.induce T).reachable_iff_reflTransGen _ _).mp path)
  change f (e.symm (e h)).val.out.1 = f (e.symm (e k)).val.out.1 at colors
  rw [e.symm_apply_apply,e.symm_apply_apply] at colors
  exact ne ((constant h hh xh (Sym2.out_fst_mem _)).trans (colors.trans (constant k hk (Sym2.out_fst_mem _) yk)))

end PlanarWL.Article.CubicCut
