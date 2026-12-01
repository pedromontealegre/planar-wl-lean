import PlanarWL.FlagGeometry
import PlanarWL.SidePatch
import PlanarWL.SkeletonOccurrence

/-! La lente de una arista doble delimita una cara del esqueleto de la
sección 6.2. El resto del núcleo permanece conexo al borrar sus extremos. -/

namespace PlanarWL.Core

open OrbitCertificate

private def survivingRoot : (s : Solid) → Fin s.order
  | .tetrahedron | .cube => 2
  | .octahedron => 1
  | .icosahedron => 0
  | .dodecahedron => 1
  | .cuboctahedron => 2
  | .icosidodecahedron => 0
  | .rhombicDodecahedron => 1
  | .rhombicTriacontahedron => 0

private def survivorDistance : (s : Solid) → Fin s.order → ℕ
  | .tetrahedron => ![0,0,0,1]
  | .cube => ![0,0,0,1,2,3,1,2]
  | .octahedron => ![0,0,0,1,2,1]
  | .icosahedron => ![0,0,0,2,2,1,1,1,3,3,2,2]
  | .dodecahedron => ![0,0,4,2,3,2,5,3,4,1,0,1,3,4,5,2,1,2,4,3]
  | .cuboctahedron => ![0,0,0,3,2,3,2,3,1,1,2,2]
  | .icosidodecahedron => ![0,1,0,2,3,3,3,3,2,4,4,5,1,2,2,4,3,4,3,2,3,5,4,4,1,2,0,4,4,3]
  | .rhombicDodecahedron => ![0,0,4,2,2,2,4,2,0,1,3,1,3,3]
  | .rhombicTriacontahedron => ![0,4,2,4,2,4,4,6,2,2,0,4,4,4,2,2,4,6,4,4,0,1,1,5,3,3,3,5,3,3,5,5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem survivor_check (s : Solid) :
    survivingRoot s ≠ (edgeBase s).1 ∧ survivingRoot s ≠ (edgeBase s).2 ∧
    ∀ i : Fin s.order, i≠(edgeBase s).1 → i≠(edgeBase s).2 → i=survivingRoot s ∨
      ∃ j ∈ s.neighbors i, j≠(edgeBase s).1 ∧ j≠(edgeBase s).2 ∧ survivorDistance s j < survivorDistance s i := by
  cases s <;> decide

theorem Solid.surviving_corners (s : Solid) {a b : Fin s.order} (edge : s.graph.Adj a b) :
    (s.graph.induce {v | v ∉ s(a,b)}).Preconnected := by
  let B := {v : Fin s.order | v ≠ (edgeBase s).1 ∧ v ≠ (edgeBase s).2}
  let root : B := ⟨survivingRoot s,(survivor_check s).1,(survivor_check s).2.1⟩
  let J := s.graph.induce B
  have base (d : ℕ) : ∀ x : B, survivorDistance s x=d → J.Reachable x root := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x eq
      rcases (survivor_check s).2.2 x x.property.1 x.property.2 with same|⟨y,xy,one,two,less⟩
      · exact (Subtype.ext same : x=root) ▸ SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (show J.Adj x ⟨y,one,two⟩ from xy)).trans (ih _ (eq ▸ less) _ rfl)
  obtain ⟨e,autom,ends⟩ := s.toEdgeBase edge
  have live (x : Fin s.order) : e x ∈ B ↔ x ∉ s(a,b) := by
    change e x≠(edgeBase s).1 ∧ e x≠(edgeBase s).2 ↔ _
    have h : s(e a,e b)=s((edgeBase s).1,(edgeBase s).2) := ends
    rcases Sym2.eq_iff.mp h with ⟨h,k⟩|⟨h,k⟩ <;> rw [←h,←k,Sym2.mem_iff] <;> simp [e.injective.eq_iff,and_comm]
  let lift : J →g s.graph.induce {v | v ∉ s(a,b)} := {
    toFun x := ⟨e.symm x,(live _).mp (by simpa only [e.apply_symm_apply] using x.property)⟩
    map_rel' := fun {x y} h => by
      change s.graph.Adj (e.symm x) (e.symm y)
      apply (autom _ _).mp
      simpa only [e.apply_symm_apply] using h }
  intro x y
  let ux : B := ⟨e x,(live _).mpr x.property⟩
  let uy : B := ⟨e y,(live _).mpr y.property⟩
  have path := ((base _ ux rfl).trans (base _ uy rfl).symm).map lift
  have hx : lift ux=x := Subtype.ext (e.symm_apply_apply x.val)
  have hy : lift uy=y := Subtype.ext (e.symm_apply_apply y.val)
  rwa [hx,hy] at path

end PlanarWL.Core

namespace PlanarWL.Article

open Core
variable {s : Solid} {a b : Fin s.order} (e : s.graph.edgeSet) (ends : e.val=s(a,b))
local notation "K" => subdivision s.graph 2

def lensRim : ZMod 4 ↪ Fin s.order ⊕ (s.graph.edgeSet × Fin 2) where
  toFun := ![.inl a,.inr (e,0),.inl b,.inr (e,1)]
  inj' := by
    have ne : a≠b := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)).ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

theorem lensRim_step (i : ZMod 4) : (K).Adj (lensRim e ends i) (lensRim e ends (i+1)) := by
  have one : a ∈ e.val := ends ▸ Sym2.mem_mk_left ..
  have two : b ∈ e.val := ends ▸ Sym2.mem_mk_right ..
  fin_cases i <;> first | exact one | exact two

theorem lens_corner {v : Fin s.order} : Sum.inl v ∈ Set.range (lensRim e ends) ↔ v ∈ e.val := by
  rw [ends,Sym2.mem_iff]
  refine ⟨fun ⟨i,h⟩ => ?_,?_⟩
  · fin_cases i <;> simp_all [lensRim]
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩

theorem lens_middle (u : s.graph.edgeSet) (k : Fin 2) : Sum.inr (u,k) ∈ Set.range (lensRim e ends) ↔ u=e := by
  refine ⟨fun ⟨i,h⟩ => ?_,?_⟩
  · fin_cases i <;> simp_all [lensRim]
  · rintro rfl
    fin_cases k
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩

/-- Al quitar la frontera de la lente cada intermedio superviviente llega
a una esquina superviviente, y estas se unen por aristas del núcleo. -/
theorem lens_complement_preconnected : ((K).induce (Set.range (lensRim e ends))ᶜ).Preconnected := by
  let S := Set.range (lensRim e ends)
  let J := (K).induce Sᶜ
  let B := {i : Fin s.order | i ∉ e.val}
  let corner (i : B) : {v // v ∉ S} := ⟨.inl i,fun h => i.property ((lens_corner e ends).mp h)⟩
  have conn : (s.graph.induce B).Preconnected := by
    have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
    have same : B={v : Fin s.order | v ∉ s(a,b)} := by
      ext i
      change i ∉ e.val ↔ i ∉ s(a,b)
      rw [ends]
    rw [same]
    exact s.surviving_corners edge
  have join (i j : B) : J.Reachable (corner i) (corner j) := by
    have path := ((s.graph.induce B).reachable_iff_reflTransGen _ _).mp (conn i j)
    induction path with
    | refl => exact .refl _
    | @tail i j _ edge ih =>
      let u : s.graph.edgeSet := ⟨s(i.val,j.val),edge⟩
      have diff : u≠e := fun h => i.property (congrArg Subtype.val h ▸ (show i.val ∈ u.val from Sym2.mem_mk_left ..))
      let mid : {v // v ∉ S} := ⟨.inr (u,0),fun h => diff ((lens_middle e ends u 0).mp h)⟩
      exact ih.trans ((SimpleGraph.Adj.reachable (show J.Adj (corner i) mid from Sym2.mem_mk_left ..)).trans
        (SimpleGraph.Adj.reachable (show J.Adj mid (corner j) from Sym2.mem_mk_right ..)))
  have attaches (x : {v // v ∉ S}) : ∃ i, J.Reachable x (corner i) := by
    obtain ⟨i|⟨u,k⟩,off⟩ := x
    · exact ⟨⟨i,mt (lens_corner e ends).mpr off⟩,.refl _⟩
    · have diff : u≠e := mt (lens_middle e ends u k).mpr off
      obtain ⟨i,j,pair⟩ : ∃ i j, u.val=s(i,j) := Sym2.inductionOn u.val fun i j => ⟨i,j,rfl⟩
      have adj : s.graph.Adj i j := (show s(i,j) ∈ s.graph.edgeSet from pair ▸ u.property)
      have reach (v) (live : v ∉ e.val) (inc : v ∈ u.val) : J.Adj ⟨.inr (u,k),off⟩ (corner ⟨v,live⟩) := inc
      by_cases hi : i ∈ e.val
      · have hj : j ∉ e.val := by
          intro hit
          rw [ends,Sym2.mem_iff] at hi hit
          apply diff
          apply Subtype.ext
          rw [pair,ends,Sym2.eq_iff]
          rcases hi with rfl|rfl <;> rcases hit with rfl|rfl <;> simp_all [adj.ne]
        exact ⟨⟨j,hj⟩,(reach j hj (pair ▸ Sym2.mem_mk_right ..)).reachable⟩
      · exact ⟨⟨i,hi⟩,(reach i hi (pair ▸ Sym2.mem_mk_left ..)).reachable⟩
  intro x y
  obtain ⟨i,one⟩ := attaches x
  obtain ⟨j,two⟩ := attaches y
  exact one.trans ((join i j).trans two.symm)

/-- La poligonal de cuatro lados delimita realmente una región del
complemento del esqueleto. Ese lado puede contener vértices del ambiente. -/
theorem polyhedral_lens_face {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G K)
    (jordan : Tutte.PolygonJordan) {p : V → ℝ × ℝ} (draw : Drawing G.graph p) :
    let q := p ∘ o.vertex
    ∃ z ∉ Tutte.drawingTrace K q, connectedComponentIn (Tutte.drawingTrace K q)ᶜ z =
      connectedComponentIn (Tutte.boundaryTrace q (lensRim e ends))ᶜ z ∧
      frontier (connectedComponentIn (Tutte.drawingTrace K q)ᶜ z)=Tutte.boundaryTrace q (lensRim e ends) := by
  have sub : Drawing K (p ∘ o.vertex) := Tutte.restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  apply Tutte.face_of_nonseparating_cycle jordan sub (by decide) _ (lensRim_step e ends) _ (lens_complement_preconnected e ends)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim ((by decide : (2:ℕ)≠0) h.1) | exact False.elim h

end PlanarWL.Article
