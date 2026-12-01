import PlanarWL.BlockGluing

/-! Consecuencia cerrada del ensamblaje por dos vértices. Se admite
cualquier coloración inicial de vértices y de arcos y un candidato arbitrario. -/

namespace PlanarWL
open scoped Classical
open PairGluing

variable {V W : Type*}

/-- Orden de eliminación perfecto con a lo sumo dos vecinos posteriores.
Cada par de vecinos posteriores distintos está unido por una arista. -/
structure TwoEliminationOrder (K : SimpleGraph V) where
  rank : V → ℕ
  injective : Function.Injective rank
  bound : ∀ x a b c, K.Adj x a → K.Adj x b → K.Adj x c →
    rank x < rank a → rank x < rank b → rank x < rank c → a = b ∨ a = c ∨ b = c
  clique : ∀ x a b, K.Adj x a → K.Adj x b → rank x < rank a → rank x < rank b → a ≠ b → K.Adj a b

def TwoEliminationOrder.induce {K : SimpleGraph V} (o : TwoEliminationOrder K) (S : Set V) :
    TwoEliminationOrder (K.induce S) where
  rank x := o.rank x
  injective := o.injective.comp Subtype.val_injective
  bound := by
    intro x a b c xa xb xc ha hb hc
    rcases o.bound _ _ _ _ xa xb xc ha hb hc with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  clique x a b xa xb ha hb ne := o.clique _ _ _ xa xb ha hb (fun h => ne (Subtype.ext h))

private theorem neighbor_of_reach {I : Type*} {J : SimpleGraph I} {u v : I} (uv : u ≠ v) (p : J.Reachable u v) :
    ∃ w, J.Adj u w := by
  obtain ⟨walk⟩ := p
  cases walk with
  | nil => exact (uv rfl).elim
  | cons h _ => exact ⟨_,h⟩

theorem two_distinct_neighbors [Fintype V] {K : SimpleGraph V} (size : 3 ≤ Fintype.card V)
    (pre : K.Preconnected) (noCut : ∀ a, ¬ CutBlocks.Cut K a) (x : V) :
    ∃ a b, a ≠ b ∧ K.Adj x a ∧ K.Adj x b := by
  classical
  have outside (i j : V) : ∃ v, v ≠ i ∧ v ≠ j := by
    have small : ({i,j} : Finset V).card < (Finset.univ : Finset V).card := by
      have h := Finset.card_insert_le i ({j} : Finset V)
      simp only [Finset.card_univ,Finset.card_singleton] at *
      omega
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_not_mem_of_card_lt_card small
    exact ⟨v,by simpa using hv⟩
  obtain ⟨z,zx,_⟩ := outside x x
  obtain ⟨a,xa⟩ := neighbor_of_reach (J := K) zx.symm (pre x z)
  obtain ⟨w,wx,wa⟩ := outside x a
  let D := K.induce {v | v ≠ a}
  let i : {v : V // v ≠ a} := ⟨x,xa.ne⟩
  let j : {v : V // v ≠ a} := ⟨w,wa⟩
  have conn : D.Preconnected := not_not.mp (noCut a)
  obtain ⟨b,xb⟩ := neighbor_of_reach (J := D) (u := i) (v := j) (fun h => wx (congrArg Subtype.val h).symm) (conn i j)
  exact ⟨a,b,b.property.symm,xa,xb⟩

private theorem TwoEliminationOrder.has_ear [Fintype V] {K : SimpleGraph V} (o : TwoEliminationOrder K)
    (size : 4 ≤ Fintype.card V) (con : K.Connected) (noCut : ∀ z, ¬ CutBlocks.Cut K z) :
    ∃ x, TriangleEar K x := by
  classical
  haveI := con.nonempty
  obtain ⟨x,_,least⟩ := Finset.exists_min_image Finset.univ o.rank Finset.univ_nonempty
  have later (y : V) (adj : K.Adj x y) : o.rank x < o.rank y :=
    lt_of_le_of_ne (least y (Finset.mem_univ y)) (fun h => adj.ne (o.injective h))
  obtain ⟨a,b,ab,xa,xb⟩ := two_distinct_neighbors (by omega) con.preconnected noCut x
  refine ⟨x,a,b,⟨ab,fun y => ⟨fun xy => ?_,?_⟩⟩,o.clique _ _ _ xa xb (later _ xa) (later _ xb) ab⟩
  · rcases o.bound x a b y xa xb xy (later _ xa) (later _ xb) (later _ xy) with h | h | h
    · exact (ab h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (rfl | rfl)
    · exact xa
    · exact xb

theorem identifies_of_two_elimination {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)
    (order : TwoEliminationOrder G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  let P {I : Type} (K : SimpleGraph I) := Nonempty (TwoEliminationOrder K)
  have induced {I : Type} (K : SimpleGraph I) (S : Set I) (h : P K) : P (K.induce S) :=
    ⟨h.some.induce S⟩
  apply CutBlocks.identifies_of_reduced_for (@P) induced _ G H ⟨order⟩ eqv
  intro I J _ _ A B orders connected noCut _ reduced same
  by_cases size : 4 ≤ Fintype.card I
  · obtain ⟨x,ear⟩ := orders.some.has_ear size connected noCut
    exact (reduced (suppressible_of_triangle_ear_in (@P) induced orders size noCut ear)).elim
  · exact small_graphs_identified (by omega) same

/-- Definición recursiva usual de un 2-árbol. La base es una arista.
Cada vértice nuevo se une exactamente a los dos extremos de una arista existente. -/
inductive IsTwoTree : {I : Type} → SimpleGraph I → Prop where
  | edge {I : Type} (K : SimpleGraph I) (a b : I) (ab : K.Adj a b) (cover : ∀ x, x = a ∨ x = b) :
      IsTwoTree K
  | insert {I : Type} (K : SimpleGraph I) (x : I) (ear : TriangleEar K x)
      (prior : IsTwoTree (K.induce {v | v ≠ x})) : IsTwoTree K

private noncomputable def prepend_ear {K : SimpleGraph V} (x : V) (ear : TriangleEar K x)
    (o : TwoEliminationOrder (K.induce {y | y ≠ x})) : TwoEliminationOrder K := by
  classical
  let rank (i : V) := if h : i = x then 0 else o.rank ⟨i,h⟩ + 1
  have rx : rank x = 0 := by simp [rank]
  have ri (y : V) (hy : y ≠ x) : rank y = o.rank ⟨y,hy⟩ + 1 := by simp [rank,hy]
  have next {i y : V} (h : rank i < rank y) : y ≠ x := by
    rintro rfl
    rw [rx] at h
    omega
  refine ⟨rank,?_,?_,?_⟩
  · intro i j h
    by_cases hi : i = x <;> by_cases hj : j = x
    · exact hi.trans hj.symm
    · rw [hi,rx,ri j hj] at h
      omega
    · rw [hj,rx,ri i hi] at h
      omega
    · rw [ri i hi,ri j hj] at h
      exact congrArg Subtype.val (o.injective (Nat.add_right_cancel h))
  · intro i a b c ia ib ic ha hb hc
    by_cases hi : i = x
    · subst i
      obtain ⟨u,v,nb,_⟩ := ear
      rcases (nb.2 a).mp ia with h | h <;> rcases (nb.2 b).mp ib with j | j <;>
        rcases (nb.2 c).mp ic with k | k <;> simp [h,j,k]
    · have na := next ha
      have nb := next hb
      have nc := next hc
      rw [ri i hi,ri a na] at ha
      rw [ri i hi,ri b nb] at hb
      rw [ri i hi,ri c nc] at hc
      rcases o.bound ⟨i,hi⟩ ⟨a,na⟩ ⟨b,nb⟩ ⟨c,nc⟩ ia ib ic (Nat.lt_of_succ_lt_succ ha)
        (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hc) with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
  · intro i a b ia ib ha hb ab
    by_cases hi : i = x
    · subst i
      obtain ⟨u,v,nb,uv⟩ := ear
      rcases (nb.2 a).mp ia with h | h <;> rcases (nb.2 b).mp ib with j | j
      all_goals first | exact (ab (h.trans j.symm)).elim | simpa only [h,j] using uv | simpa only [h,j] using uv.symm
    · have na := next ha
      have nb := next hb
      rw [ri i hi,ri a na] at ha
      rw [ri i hi,ri b nb] at hb
      exact o.clique ⟨i,hi⟩ ⟨a,na⟩ ⟨b,nb⟩ ia ib (Nat.lt_of_succ_lt_succ ha)
        (Nat.lt_of_succ_lt_succ hb) (fun h => ab (congrArg Subtype.val h))

theorem IsTwoTree.elimination {I : Type} {K : SimpleGraph I} (tree : IsTwoTree K) :
    Nonempty (TwoEliminationOrder K) := by
  classical
  induction tree with
  | edge K a b ab cover =>
    let rank (x) : ℕ := if x = a then 0 else 1
    refine ⟨⟨rank,?_,?_,?_⟩⟩
    · intro x y h
      rcases cover x with rfl | rfl <;> rcases cover y with rfl | rfl <;> simp_all [rank,ab.ne,ab.ne.symm]
    · intro x p q r _ _ _ _ _ _
      rcases cover p with h | h <;> rcases cover q with j | j <;> rcases cover r with k | k <;> simp [h,j,k]
    · intro x p q _ _ _ _ ne
      rcases cover p with h | h <;> rcases cover q with j | j
      all_goals first | exact (ne (h.trans j.symm)).elim | simpa only [h,j] using ab | simpa only [h,j] using ab.symm
  | insert K x ear _ ih => exact ⟨prepend_ear x ear ih.some⟩

theorem twoTree_identified {I J : Type} [Fintype I] [Fintype J] (G : Graph I) (H : Graph J)
    (tree : IsTwoTree G.graph) (same : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_two_elimination G H tree.elimination.some same

end PlanarWL
