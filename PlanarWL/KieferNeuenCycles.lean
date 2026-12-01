import PlanarWL.Article
import PlanarWL.EquatorOrder

/-! Componentes de un color de arista y caso II de Kiefer y Neuen, §4.2. -/

namespace PlanarWL.Article

open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

private theorem skeleton_reaches_of_profile (ab : G.graph.Adj a b) {x y u v : V}
    (same : profile G x y = profile G u v) (path : (skeleton G a b).Reachable x y) :
    (skeleton G a b).Reachable u v := by
  have steps := ((skeleton G a b).reachable_iff_reflTransGen _ _).mp path
  clear path
  induction steps generalizing u v with
  | refl => exact (profile_diagonal same).mp rfl ▸ SimpleGraph.Reachable.refl _
  | @tail i j _ edge ih =>
    obtain ⟨e,he⟩ := match_witnesses same
    have name : edgeNames G a b (profile G (e i) v) := (he i).2 ▸ edge.2
    have last : (skeleton G a b).Adj (e i) v := ⟨names_are_edges ab name,name⟩
    exact (ih (he i).1).trans last.reachable

/-- El color estable de un par reconoce los caminos que solo usan el
color de la arista elegida y su transpuesto. -/
theorem skeleton_reachable_of_profile (ab : G.graph.Adj a b) {x y u v : V}
    (same : profile G x y = profile G u v) :
    (skeleton G a b).Reachable x y ↔ (skeleton G a b).Reachable u v :=
  ⟨skeleton_reaches_of_profile ab same,skeleton_reaches_of_profile ab same.symm⟩

private theorem component_card_of_diagonal (ab : G.graph.Adj a b) {x y : V}
    (same : profile G x x = profile G y y) :
    Fintype.card ((skeleton G a b).connectedComponentMk x).supp =
      Fintype.card ((skeleton G a b).connectedComponentMk y).supp := by
  obtain ⟨e,he⟩ := match_witnesses same
  apply Fintype.card_congr (e.subtypeEquiv _)
  intro v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,SimpleGraph.ConnectedComponent.eq]
  exact skeleton_reachable_of_profile ab (he v).2

/-- Componente del soporte que contiene al menos una arista. -/
abbrev ActiveComponent (K : SimpleGraph V) :=
  {C : K.ConnectedComponent // ∃ x ∈ C.supp, ∃ y, K.Adj x y}

/-- Toda componente con una arista contiene un extremo del mismo color
diagonal que el primer extremo de la arista de referencia. -/
theorem skeleton_component_card (ab : G.graph.Adj a b) (C : (skeleton G a b).ConnectedComponent)
    {x y : V} (hx : x ∈ C.supp) (edge : (skeleton G a b).Adj x y) :
    Fintype.card C.supp = Fintype.card ((skeleton G a b).connectedComponentMk a).supp := by
  have atVertex (z : V) (hz : z ∈ C.supp) (same : profile G z z = profile G a a) :
      Fintype.card C.supp = Fintype.card ((skeleton G a b).connectedComponentMk a).supp := by
    rw [← (C.mem_supp_iff z).mp hz]
    exact component_card_of_diagonal ab same
  rcases edge.2 with h | h
  · exact atVertex x hx (profile_right_endpoint (profile_reverse h))
  · exact atVertex y ((C.mem_supp_congr_adj edge).mp hx) (profile_right_endpoint h)

omit [Fintype V] in
theorem ActiveComponent.exists_adj {K : SimpleGraph V} (C : ActiveComponent K) {v : V}
    (hv : v ∈ C.val.supp) : ∃ w, K.Adj v w := by
  obtain ⟨x,hx,y,xy⟩ := C.property
  have reach := SimpleGraph.ConnectedComponent.eq.mp (((C.val.mem_supp_iff v).mp hv).trans
    ((C.val.mem_supp_iff x).mp hx).symm)
  obtain ⟨p⟩ := reach
  cases p with
  | nil => exact ⟨y,xy⟩
  | cons edge _ => exact ⟨_,edge⟩

private theorem degree_on_component {K : SimpleGraph V}
    (two : ∀ x y, K.Adj x y → K.degree x = 2) (C : ActiveComponent K) (x : C.val.supp) :
    (K.induce C.val.supp).degree x = 2 := by
  rw [SimpleGraph.degree_induce_of_neighborSet_subset (fun _ h => (C.val.mem_supp_congr_adj h).mp x.property)]
  obtain ⟨y,xy⟩ := C.exists_adj x.property
  exact two x y xy

private theorem number_color_component (ab : G.graph.Adj a b) {n : ℕ} [NeZero n] (size : 3 ≤ n)
    (two : ∀ x y, (skeleton G a b).Adj x y → (skeleton G a b).degree x = 2)
    (C : ActiveComponent (skeleton G a b)) (card : Fintype.card C.val.supp = n) :
    ∃ c : ZMod n ↪ V, Set.range c = C.val.supp ∧
      VisibleCycle G (edgeNames G a b) (fun i : ℤ => c i) := by
  let K := skeleton G a b
  obtain ⟨e,nb⟩ := cyclic_numbering_of_card (K.induce C.val.supp) card size
    C.val.connected_induce_supp (degree_on_component two C)
  let c : ZMod n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨c,?_,⟨?_,?_⟩⟩
  · ext x
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun hx => ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  · intro i
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    exact c.injective.ne (prev_ne_next size _)
  · intro i x
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    constructor
    · intro color
      have edge : K.Adj x (c i) := ⟨names_are_edges ab color,color⟩
      have hx := (C.val.mem_supp_congr_adj edge).mpr (e i).property
      exact ((nb i ⟨x,hx⟩).mp edge).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact ((nb i _).mpr (Or.inl rfl)).2
      · exact ((nb i _).mpr (Or.inr rfl)).2

/-- En el soporte de grado dos de un color estable, Lean construye una
familia no vacía de ciclos visibles disjuntos de una misma longitud. -/
theorem typeII_of_degree_two (ab : G.graph.Adj a b)
    (two : ∀ x y, (skeleton G a b).Adj x y → (skeleton G a b).degree x = 2) :
    ∃ d : TypeII G, d.a = a ∧ d.b = b := by
  classical
  let K := skeleton G a b
  have edge : K.Adj a b := ⟨ab,Or.inl rfl⟩
  let origin : ActiveComponent K := ⟨K.connectedComponentMk a,a,rfl,b,edge⟩
  let n := Fintype.card origin.val.supp
  let z : origin.val.supp := ⟨a,rfl⟩
  have size : 3 ≤ n := by
    have lt := (K.induce origin.val.supp).degree_lt_card_verts z
    rw [degree_on_component two origin z] at lt
    exact lt
  letI : NeZero n := ⟨by omega⟩
  have numbered (C : ActiveComponent K) : ∃ c : ZMod n ↪ V, Set.range c = C.val.supp ∧
      VisibleCycle G (edgeNames G a b) (fun i : ℤ => c i) := by
    obtain ⟨x,hx,y,xy⟩ := C.property
    exact number_color_component ab size two C (skeleton_component_card ab C.val hx xy)
  choose c covers vis using numbered
  let index := (Fintype.equivFin (ActiveComponent K)).symm
  refine ⟨{ a := a, b := b, edge := ab, m := Fintype.card (ActiveComponent K), n := n
            present := Fintype.card_pos_iff.mpr ⟨origin⟩, size := size, cycle := fun i => c (index i)
            inject := fun i => (c (index i)).injective, disjoint := ?_, visible := fun i => vis (index i)
            cover := ?_ },rfl,rfl⟩
  · intro i j ne
    rw [covers,covers,Set.disjoint_left]
    intro x hi hj
    exact ne (index.injective (Subtype.ext ((((index i).val.mem_supp_iff x).mp hi).symm.trans
      (((index j).val.mem_supp_iff x).mp hj))))
  · intro x
    constructor
    · rintro ⟨y,yx⟩
      let C : ActiveComponent K := ⟨K.connectedComponentMk x,x,rfl,y,yx.symm⟩
      refine ⟨index.symm C,?_⟩
      rw [index.apply_symm_apply,covers]
      exact (rfl : K.connectedComponentMk x = C.val)
    · rintro ⟨i,hx⟩
      obtain ⟨y,xy⟩ := (index i).exists_adj ((covers (index i)) ▸ hx)
      exact ⟨y,xy.symm⟩

end PlanarWL.Article
