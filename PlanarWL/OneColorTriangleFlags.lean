import PlanarWL.OneColorLinks

/-! Triángulos orientados y rotaciones en una vecindad de longitud cuatro o cinco. -/

namespace PlanarWL.Article
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

/-- Un grafo de grado dos con a lo sumo cinco vértices y algún vértice es conexo. -/
theorem small_two_regular_connected (two : ∀ x, J.degree x = 2) (small : Fintype.card V ≤ 5)
    (live : Nonempty V) : J.Connected := by
  classical
  letI := live
  refine ⟨fun x y => ?_⟩
  by_contra bad
  let C := J.connectedComponentMk x
  let D := J.connectedComponentMk y
  have size (E : J.ConnectedComponent) : 3 ≤ E.supp.toFinset.card := by
    obtain ⟨z,hz⟩ := E.nonempty_supp
    let u : E.supp := ⟨z,hz⟩
    have cover : J.neighborSet u.val ⊆ E.supp := fun v h => (E.mem_supp_congr_adj h).mp u.property
    have n := (J.induce E.supp).degree_lt_card_verts u
    rw [SimpleGraph.degree_induce_of_neighborSet_subset cover,two] at n
    simpa only [Set.toFinset_card] using n
  have disj : Disjoint C.supp.toFinset D.supp.toFinset := Finset.disjoint_left.mpr (by
    intro v cv dv
    have h : C = D := ((C.mem_supp_iff _).mp (Set.mem_toFinset.mp cv)).symm.trans
      ((D.mem_supp_iff _).mp (Set.mem_toFinset.mp dv))
    exact bad (SimpleGraph.ConnectedComponent.eq.mp h))
  have ub := Finset.card_le_univ (C.supp.toFinset ∪ D.supp.toFinset)
  rw [Finset.card_union_of_disjoint disj] at ub
  have sc := size C
  have sd := size D
  omega

/-- El enlace de cada vértice es un ciclo. La numeración permite empezar por
dos vecinos adyacentes prescritos, en ese orden. -/
structure CyclicLinks (J : SimpleGraph V) (k : ℕ) : Prop where
  size : 3 ≤ k
  chart : ∀ {a b c : V}, J.Adj a b → J.Adj b c → J.Adj c a →
    ∃ e : ZMod k ≃ J.neighborSet a, (e 0).val = b ∧ (e 1).val = c ∧
      ∀ i j, J.Adj (e i).val (e j).val ↔ j = i-1 ∨ j = i+1

theorem cyclicLinks_of_two_triangles {k : ℕ} (size : 3 ≤ k) (small : k ≤ 5)
    (reg : ∀ x, J.degree x = k) (two : ∀ {x y}, J.Adj x y → Fintype.card (J.commonNeighbors x y) = 2) :
    CyclicLinks J k := by
  classical
  letI : NeZero k := ⟨by omega⟩
  refine ⟨size,fun {a b c} ab bc ca => ?_⟩
  let L := J.induce (J.neighborSet a)
  let u : J.neighborSet a := ⟨b,ab⟩
  let v : J.neighborSet a := ⟨c,ca.symm⟩
  have card : Fintype.card (J.neighborSet a) = k := (J.card_neighborSet_eq_degree a).trans (reg a)
  have deg (w : J.neighborSet a) : L.degree w = 2 := (OneEdgeColor.link_degree a w).trans (two w.property)
  have con := small_two_regular_connected deg (card.trans_le small) ⟨u⟩
  obtain ⟨e,nb⟩ := cyclic_numbering_of_card L card size con deg
  let i := e.symm u
  have shifted (z t : ZMod k) : J.Adj (e z).val (e t).val ↔ t = z-1 ∨ t = z+1 := by
    have h := nb z (e t)
    change J.Adj (e t).val (e z).val ↔ _ at h
    simpa only [J.adj_comm (e t).val (e z).val,e.injective.eq_iff] using h
  have next := (nb i v).mp (show L.Adj v (e i) by rw [show e i = u from e.apply_symm_apply _]; exact bc.symm)
  rcases next with minus|plus
  · let f : ZMod k ≃ ZMod k := (Equiv.neg _).trans (Equiv.addRight i)
    refine ⟨f.trans e,?_,?_,?_⟩
    · change (e (-0+i)).val = b; simp [i,u]
    · change (e (-1+i)).val = c
      rw [show -(1:ZMod k)+i = i-1 by ring,←minus]
    · intro z t
      change J.Adj (e (-z+i)).val (e (-t+i)).val ↔ _
      rw [shifted]
      constructor <;> rintro (h|h)
      · right; linear_combination -h
      · left; linear_combination -h
      · right; linear_combination -h
      · left; linear_combination -h
  · let f := Equiv.addRight i
    refine ⟨f.trans e,?_,?_,?_⟩
    · change (e (0+i)).val = b; simp [i,u]
    · change (e (1+i)).val = c
      rw [add_comm,←plus]
    · intro z t
      change J.Adj (e (z+i)).val (e (t+i)).val ↔ _
      rw [shifted]
      constructor <;> rintro (h|h)
      · left; linear_combination h
      · right; linear_combination h
      · left; linear_combination h
      · right; linear_combination h

/-- Una bandera orientada de una cara triangular. -/
structure TriangleFlag (J : SimpleGraph V) where
  a : V
  b : V
  c : V
  ab : J.Adj a b
  bc : J.Adj b c
  ca : J.Adj c a

namespace TriangleFlag

omit [Fintype V]
variable {k : ℕ} (links : CyclicLinks J k)

include links in
theorem other_exists (f : TriangleFlag J) : ∃! w, J.Adj f.a w ∧ J.Adj f.b w ∧ w ≠ f.c := by
  letI : NeZero k := ⟨by have := links.size; omega⟩
  obtain ⟨e,h0,h1,adj⟩ := links.chart f.ab f.bc f.ca
  have zero : (0:ZMod k)-1 ≠ 1 := by simpa using prev_ne_next links.size (0:ZMod k)
  have prev : J.Adj (e 0).val (e (-1)).val := (adj ..).mpr (Or.inl (by simp))
  have neq : (e (-1)).val ≠ f.c := fun h => zero (by simpa using e.injective (Subtype.ext (h.trans h1.symm)))
  refine ⟨(e (-1)).val,⟨(e _).property,h0 ▸ prev,neq⟩,?_⟩
  rintro w ⟨aw,bw,ne⟩
  let t : J.neighborSet f.a := ⟨w,aw⟩
  have edge : J.Adj (e 0).val (e (e.symm t)).val := by rw [h0,e.apply_symm_apply]; exact bw
  rcases (adj ..).mp edge with h|h
  · have eq := congrArg e h
    simpa [t] using congrArg Subtype.val eq
  · have eq := congrArg e h
    exact (ne (by simpa [t,h1] using congrArg Subtype.val eq)).elim

noncomputable def other (f : TriangleFlag J) : V := (other_exists links f).exists.choose

theorem other_spec (f : TriangleFlag J) :
    J.Adj f.a (other links f) ∧ J.Adj f.b (other links f) ∧ other links f ≠ f.c :=
  (other_exists links f).exists.choose_spec

noncomputable def turn (f : TriangleFlag J) : TriangleFlag J :=
  ⟨f.a,other links f,f.b,(other_spec links f).1,(other_spec links f).2.1.symm,f.ab.symm⟩

noncomputable def cross (f : TriangleFlag J) : TriangleFlag J :=
  ⟨f.b,f.a,other links f,f.ab.symm,(other_spec links f).1,(other_spec links f).2.1.symm⟩

@[ext] theorem ext {f g : TriangleFlag J} (a : f.a = g.a) (b : f.b = g.b) (c : f.c = g.c) : f = g := by
  cases f; cases g; simp_all

theorem other_cross (f : TriangleFlag J) : other links (cross links f) = f.c :=
  (other_exists links _).unique (other_spec links _) ⟨f.bc,f.ca.symm,(other_spec links f).2.2.symm⟩

theorem cross_cross (f : TriangleFlag J) : cross links (cross links f) = f :=
  ext rfl rfl (other_cross links f)

def aroundFace (f : TriangleFlag J) : TriangleFlag J := ⟨f.b,f.c,f.a,f.bc,f.ca,f.ab⟩

theorem turn_cross (f : TriangleFlag J) : turn links (cross links f) = aroundFace f :=
  ext rfl (other_cross links f) rfl

private theorem around_vertex (f : TriangleFlag J) :
    ∃ e : ZMod k ≃ J.neighborSet f.a, ∀ n : ℕ, ((turn links)^[n] f).a = f.a ∧
      ((turn links)^[n] f).b = (e (-(n : ZMod k))).val ∧ ((turn links)^[n] f).c = (e (1-(n : ZMod k))).val := by
  letI : NeZero k := ⟨by have := links.size; omega⟩
  obtain ⟨e,h0,h1,adj⟩ := links.chart f.ab f.bc f.ca
  refine ⟨e,fun n => ?_⟩
  induction n with
  | zero => simpa using And.intro (rfl : f.a=f.a) (And.intro h0.symm h1.symm)
  | succ n ih =>
    let g := (turn links)^[n] f
    let i := -(n : ZMod k)
    have ga : g.a = f.a := ih.1
    have gb : g.b = (e i).val := ih.2.1
    have gc : g.c = (e (i+1)).val := by simpa [i,sub_eq_add_neg,add_comm] using ih.2.2
    have neq : (e (i-1)).val ≠ g.c := by
      rw [gc]; exact fun h => prev_ne_next links.size i (e.injective (Subtype.ext h))
    have val : other links g = (e (i-1)).val := (other_exists links _).unique (other_spec links g)
      ⟨by rw [ga]; exact (e _).property,by rw [gb]; exact (adj ..).mpr (Or.inl rfl),neq⟩
    rw [Function.iterate_succ_apply']
    change g.a = _ ∧ other links g = _ ∧ g.b = _
    refine ⟨ga,?_,?_⟩
    · rw [val]; congr 2; push_cast; dsimp [i]; ring
    · rw [gb]; congr 2; push_cast; dsimp [i]; ring

theorem turn_period (f : TriangleFlag J) : (turn links)^[k] f = f := by
  obtain ⟨e,h⟩ := around_vertex links f
  have zero := h 0
  have final := h k
  simp only [ZMod.natCast_self,Nat.cast_zero,neg_zero,sub_zero,Function.iterate_zero_apply] at zero final
  exact ext final.1 (final.2.1.trans zero.2.1.symm) (final.2.2.trans zero.2.2.symm)

theorem turn_neighbors (f : TriangleFlag J) {x : V} (ax : J.Adj f.a x) :
    ∃ i, ((turn links)^[i] f).b = x := by
  letI : NeZero k := ⟨by have := links.size; omega⟩
  obtain ⟨e,h⟩ := around_vertex links f
  let z := -(e.symm ⟨x,ax⟩)
  refine ⟨z.val,?_⟩
  rw [(h _).2.1,ZMod.natCast_zmod_val]
  simp [z]

end TriangleFlag
end PlanarWL.Article
