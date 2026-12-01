import PlanarWL.PolyhedralProjection

/-! Caras reales de la subdivisión simple. Borrar una esquina o un
intermedio deja conectado el esqueleto. Sus caras son ciclos del núcleo
con una marca en cada arista. -/

namespace PlanarWL.Article

open Core Tutte
open scoped Classical
section

variable {B : Type} [Nonempty B] (J₀ : SimpleGraph B)
local notation "K" => subdivision J₀ 1
local notation "Node" => B ⊕ (J₀.edgeSet × Fin 1)

/-- Borrar un vértice de la subdivisión simple conserva la conexión
cuando el grafo original es 2-conexo y cada vértice tiene dos vecinos. -/
theorem single_delete_one_of_neighbors (del : ∀ a : B, (J₀.induce {v | v ≠ a}).Preconnected)
    (two : ∀ a, ∃ b c, b ≠ c ∧ J₀.Adj a b ∧ J₀.Adj a c)
    (D : Finset Node) (small : D.card ≤ 1) : ((K).induce {v | v ∉ D}).Preconnected := by
  have anchor : ∃ a : B, (∀ v, Sum.inl v ∈ D → v=a) ∧
      ∀ w : J₀.edgeSet × Fin 1, Sum.inr w ∈ D → a ∈ w.1.val := by
    rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact ⟨Classical.choice ‹Nonempty B›,by simp,by simp⟩
    cases z with
    | inl a =>
      exact ⟨a,fun v h => Sum.inl.inj (Finset.card_le_one.mp small _ h _ hz),
        fun w h => Sum.noConfusion (Finset.card_le_one.mp small _ h _ hz)⟩
    | inr w =>
      obtain ⟨a,b,ends⟩ : ∃ a b, w.1.val=s(a,b) := Sym2.inductionOn w.1.val fun a b => ⟨a,b,rfl⟩
      refine ⟨a,fun v h => Sum.noConfusion (Finset.card_le_one.mp small _ h _ hz),?_⟩
      intro u h
      obtain rfl := Sum.inr.inj (Finset.card_le_one.mp small _ h _ hz)
      exact ends ▸ Sym2.mem_mk_left ..
  obtain ⟨a,cLost,mLost⟩ := anchor
  let R := {v : B | v≠a}
  let J := (K).induce {v | v ∉ D}
  let corner (v : R) : {v // v ∉ D} := ⟨.inl v.val,fun h => v.property (cLost _ h)⟩
  have conn (v w : R) : J.Reachable (corner v) (corner w) := by
    have walk := ((J₀.induce R).reachable_iff_reflTransGen _ _).mp (del a v w)
    induction walk with
    | refl => exact .refl _
    | @tail c d _ edge ih =>
      let e : J₀.edgeSet := ⟨s(c.val,d.val),edge⟩
      have off : Sum.inr (e,(0:Fin 1)) ∉ D := fun h => (Sym2.mem_iff.mp (mLost (e,0) h)).elim
        (fun eq => c.property eq.symm) (fun eq => d.property eq.symm)
      let mid : {v // v ∉ D} := ⟨.inr (e,0),off⟩
      exact ih.trans ((SimpleGraph.Adj.reachable (show J.Adj (corner c) mid from Sym2.mem_mk_left ..)).trans
        (SimpleGraph.Adj.reachable (show J.Adj mid (corner d) from Sym2.mem_mk_right ..)))
  have opened : ∃ (b : B) (edge : J₀.Adj a b), Sum.inr ((⟨s(a,b),edge⟩ : J₀.edgeSet),(0:Fin 1)) ∉ D := by
    obtain ⟨b,c,ne,hb,hc⟩ := two a
    let e : J₀.edgeSet := ⟨s(a,b),hb⟩
    let w : J₀.edgeSet := ⟨s(a,c),hc⟩
    by_cases alive : Sum.inr (e,(0:Fin 1)) ∉ D
    · exact ⟨b,hb,alive⟩
    refine ⟨c,hc,fun lost => ne ?_⟩
    have same := congrArg (fun u : J₀.edgeSet × Fin 1 => u.1.val) (Sum.inr.inj (Finset.card_le_one.mp small _ (not_not.mp alive) _ lost))
    rcases Sym2.eq_iff.mp same with direct|swap
    · exact direct.2
    · exact swap.2.trans swap.1
  have attach (v : {x // x ∉ D}) : ∃ c, J.Reachable v (corner c) := by
    obtain ⟨v|⟨e,j⟩,off⟩ := v
    · by_cases h : v=a
      · subst v
        obtain ⟨b,edge,live⟩ := opened
        let mid : {v // v ∉ D} := ⟨.inr (⟨s(a,b),edge⟩,0),live⟩
        let target : R := ⟨b,edge.ne.symm⟩
        exact ⟨target,(SimpleGraph.Adj.reachable (show J.Adj ⟨.inl a,off⟩ mid from Sym2.mem_mk_left ..)).trans
          (SimpleGraph.Adj.reachable (show J.Adj mid (corner target) from Sym2.mem_mk_right ..))⟩
      · exact ⟨⟨v,h⟩,.refl _⟩
    · obtain ⟨b,c,ends⟩ : ∃ b c, e.val=s(b,c) := Sym2.inductionOn e.val fun b c => ⟨b,c,rfl⟩
      have diff := (show J₀.Adj b c from (show s(b,c) ∈ J₀.edgeSet from ends ▸ e.property)).ne
      have go (i : B) (na : i≠a) (on : i ∈ e.val) : J.Adj ⟨.inr (e,j),off⟩ (corner ⟨i,na⟩) := on
      by_cases h : b=a
      · exact ⟨⟨c,fun eq => diff (h.trans eq.symm)⟩,(go c _ (ends ▸ Sym2.mem_mk_right ..)).reachable⟩
      · exact ⟨⟨b,h⟩,(go b _ (ends ▸ Sym2.mem_mk_left ..)).reachable⟩
  intro x y
  obtain ⟨i,hx⟩ := attach x
  obtain ⟨j,hy⟩ := attach y
  exact hx.trans ((conn i j).trans hy.symm)

end

variable {s : Solid}
local notation "K" => subdivision s.graph 1
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin 1)

theorem single_delete_one (D : Finset Node) (small : D.card≤1) : ((K).induce {v | v ∉ D}).Preconnected := by
  apply single_delete_one_of_neighbors s.graph s.delete_corner _ D small
  intro a
  obtain ⟨b,hb,c,hc,ne⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 a)
  exact ⟨b,c,ne,hb,hc⟩

theorem single_face_map_of_drawing (faces : PlaneSubdivisionFaces) {q : Node → ℝ × ℝ} (sub : Drawing K q) :
    ∃ m, Nonempty (SubdivisionFaceMap K q m) := by
  have size : 3≤Fintype.card (Fin s.order) := by cases s <;> decide
  have all : 3≤Fintype.card Node := by rw [Fintype.card_sum]; omega
  have mid (w : s.graph.edgeSet × Fin 1) : ∃ a b : Fin s.order, a≠b ∧ ∀ v, (K).Adj (.inr w) (.inl v) ↔ v=a ∨ v=b := by
    obtain ⟨a,b,ends⟩ : ∃ a b, w.1.val=s(a,b) := Sym2.inductionOn w.1.val fun a b => ⟨a,b,rfl⟩
    have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ w.1.property)
    exact ⟨a,b,edge.ne,fun v => by change v ∈ w.1.val ↔ _; rw [ends,Sym2.mem_iff]⟩
  obtain ⟨m,_,map⟩ := faces K _ sub (fun _ _ h => (by decide : (1:ℕ)≠0) h.1) (fun _ _ => id) mid all single_delete_one
  exact ⟨m,map⟩

theorem single_face_map {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G K)
    (faces : PlaneSubdivisionFaces) {p : V → ℝ × ℝ} (draw : Drawing G.graph p) :
    ∃ m, Nonempty (SubdivisionFaceMap K (p ∘ o.vertex) m) :=
  single_face_map_of_drawing faces (restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw)

theorem single_subdivision_face_long {B : Type} {J : SimpleGraph B} (f : SubdivisionBoundary (subdivision J 1)) :
    3 ≤ f.length := by
  by_contra short
  have eq : f.length=2 := by have := f.two; omega
  letI : Fact (1<f.length) := ⟨by omega⟩
  have two : (1:ZMod f.length)+1=0 := by
    rw [one_add_one_eq_two]
    exact (show ((2:ℕ):ZMod f.length)=0 from eq ▸ ZMod.natCast_self 2)
  have left := boundary_edge_of_subdivision f 0
  have right := boundary_edge_of_subdivision f 1
  rw [zero_add] at left
  rw [two,Sym2.eq_swap] at right
  have mid : f.middle 0=f.middle 1 := Prod.ext (Subtype.ext (left.trans right.symm)) (Subsingleton.elim _ _)
  exact (zero_ne_one : (0:ZMod f.length)≠1) (f.middle.injective mid)

theorem single_face_long (f : SubdivisionBoundary K) : 3≤f.length := single_subdivision_face_long f

end PlanarWL.Article
