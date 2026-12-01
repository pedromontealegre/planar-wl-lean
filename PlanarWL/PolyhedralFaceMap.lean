import PlanarWL.PolyhedralLenses
import PlanarWL.PlaneFaceCycles
import PlanarWL.BundleContacts
import PlanarWL.SkeletonRegions

/-! Las caras incidentes a un intermedio doble y la posición topológica
de sus contactos exteriores en la sección 6.2. -/

namespace PlanarWL.Core

theorem Solid.delete_corner (s : Solid) (a : Fin s.order) : (s.graph.induce {v | v≠a}).Preconnected := by
  obtain ⟨b,ab,_,_,_⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 a)
  let J := s.graph.induce {v | v≠a}
  let X := {v : Fin s.order // v ∉ s(a,b)}
  let inc : s.graph.induce {v | v ∉ s(a,b)} →g J :=
    ⟨fun x => ⟨x.val,fun h => x.property (Sym2.mem_iff.mpr (Or.inl h))⟩,fun h => h⟩
  obtain ⟨x,bx,y,by',diff⟩ := Finset.one_lt_card.mp ((ConvexCertificate.checked s).2.1 b)
  have alt : ∃ c, s.graph.Adj b c ∧ c≠a := by
    by_cases h : x=a
    · exact ⟨y,by',fun eq => diff (h.trans eq.symm)⟩
    · exact ⟨x,bx,h⟩
  obtain ⟨c,bc,ca⟩ := alt
  have toCore (u : {v : Fin s.order // v≠a}) : ∃ v : X, J.Reachable u (inc v) := by
    by_cases h : u.val=b
    · let w : X := ⟨c,fun hit => (Sym2.mem_iff.mp hit).elim ca bc.ne.symm⟩
      exact ⟨w,SimpleGraph.Adj.reachable (show J.Adj u (inc w) from h ▸ bc)⟩
    · exact ⟨⟨u.val,fun hit => (Sym2.mem_iff.mp hit).elim u.property h⟩,.refl _⟩
  intro u v
  obtain ⟨x,hx⟩ := toCore u
  obtain ⟨y,hy⟩ := toCore v
  exact hx.trans (((s.surviving_corners (show s.graph.Adj a b from ab) x y).map inc).trans hy.symm)

end PlanarWL.Core

namespace PlanarWL.Article

open Core
open scoped Classical
variable {s : Solid}
local notation "K" => subdivision s.graph 2
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

theorem double_delete_one (D : Finset Node) (small : D.card≤1) : ((K).induce {v | v ∉ D}).Preconnected := by
  let B := {i : Fin s.order | Sum.inl i ∉ D}
  let J := (K).induce {x | x ∉ D}
  let corner (i : B) : {v // v ∉ D} := ⟨.inl i.val,i.property⟩
  have conn : (s.graph.induce B).Preconnected := by
    by_cases h : ∃ a, Sum.inl a ∈ D
    · obtain ⟨a,ha⟩ := h
      have eq : B={v | v≠a} := by
        ext i
        change Sum.inl i ∉ D ↔ i≠a
        exact ⟨fun off same => off (same ▸ ha),fun ne mem => ne (Sum.inl.inj (Finset.card_le_one.mp small _ mem _ ha))⟩
      rw [eq]; exact s.delete_corner a
    · have alive (i : Fin s.order) : Sum.inl i ∉ D := fun hit => h ⟨i,hit⟩
      let lift : s.graph →g s.graph.induce B := ⟨fun i => ⟨i,alive i⟩,fun edge => edge⟩
      exact fun x y => (s.preconnected x.val y.val).map lift
  have join (i j : B) : J.Reachable (corner i) (corner j) := by
    have path := ((s.graph.induce B).reachable_iff_reflTransGen _ _).mp (conn i j)
    induction path with
    | refl => exact .refl _
    | @tail i j _ edge ih =>
      let e : s.graph.edgeSet := ⟨s(i.val,j.val),edge⟩
      have live : ∃ k : Fin 2, Sum.inr (e,k) ∉ D := by
        by_cases h : Sum.inr (e,0) ∈ D
        · exact ⟨1,fun hit => (zero_ne_one : (0 : Fin 2)≠1) (congrArg Prod.snd (Sum.inr.inj (Finset.card_le_one.mp small _ h _ hit)))⟩
        · exact ⟨0,h⟩
      obtain ⟨k,hk⟩ := live
      let w : {v // v ∉ D} := ⟨.inr (e,k),hk⟩
      exact ih.trans ((SimpleGraph.Adj.reachable (show J.Adj (corner i) w from Sym2.mem_mk_left ..)).trans
        (SimpleGraph.Adj.reachable (show J.Adj w (corner j) from Sym2.mem_mk_right ..)))
  have leaves (v : {x // x ∉ D}) : ∃ i, J.Reachable v (corner i) := by
    obtain ⟨a|⟨e,k⟩,off⟩ := v
    · exact ⟨⟨a,off⟩,.refl _⟩
    · obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
      have ne : a≠b := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)).ne
      have reach (i) (h : Sum.inl i ∉ D) (inc : i ∈ e.val) : J.Adj ⟨.inr (e,k),off⟩ (corner ⟨i,h⟩) := inc
      by_cases mem : Sum.inl a ∈ D
      · have keep : Sum.inl b ∉ D := fun hit => ne (Sum.inl.inj (Finset.card_le_one.mp small _ mem _ hit))
        exact ⟨⟨b,keep⟩,(reach b keep (ends ▸ Sym2.mem_mk_right ..)).reachable⟩
      · exact ⟨⟨a,mem⟩,(reach a mem (ends ▸ Sym2.mem_mk_left ..)).reachable⟩
  intro u v
  obtain ⟨i,hx⟩ := leaves u
  obtain ⟨j,hy⟩ := leaves v
  exact hx.trans ((join i j).trans hy.symm)

theorem double_face_map {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G (subdivision s.graph 2))
    (faces : Tutte.PlaneSubdivisionFaces) {p : V → ℝ × ℝ} (draw : Drawing G.graph p) :
    ∃ m, Nonempty (Tutte.SubdivisionFaceMap K (p ∘ o.vertex) m) := by
  have sub : Drawing K (p ∘ o.vertex) := Tutte.restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
  have all : 3 ≤ Fintype.card Node := by rw [Fintype.card_sum]; omega
  have mid (u : s.graph.edgeSet × Fin 2) : ∃ a b : Fin s.order, a≠b ∧ ∀ v, (K).Adj (.inr u) (.inl v) ↔ v=a ∨ v=b := by
    obtain ⟨a,b,pair⟩ : ∃ a b, u.1.val=s(a,b) := Sym2.inductionOn u.1.val fun a b => ⟨a,b,rfl⟩
    have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from pair ▸ u.1.property)
    exact ⟨a,b,edge.ne,fun v => by change v ∈ u.1.val ↔ _; rw [pair,Sym2.mem_iff]⟩
  obtain ⟨m,_,map⟩ := faces K _ sub (fun _ _ h => (by decide : (2:ℕ)≠0) h.1) (fun _ _ => id) mid all double_delete_one
  exact ⟨m,map⟩

end PlanarWL.Article
