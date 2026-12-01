import PlanarWL.OneColorSubdivision
import PlanarWL.OneColorConnectivity

/-! Paso del teorema 8, de grado mínimo tres, a las multiplicidades
arbitrarias de la definición 18. -/

namespace PlanarWL.Article
open Core
open scoped Classical

/-- Conclusión del teorema 8 sobre el grafo simple subyacente. -/
def OneColorMinimumDegreeCatalogue : Prop := ∀ {V : Type} [Fintype V] (J : SimpleGraph V),
  Planar J → J.Connected → (∀ x, 3 ≤ J.degree x) → OneEdgeColor J → ∃ s : Solid, Nonempty (s.graph ≃g J)

variable {V : Type} [Fintype V] {J : SimpleGraph V}

private theorem two_vertices_of_degree_one (con : J.Connected) {a b : V} (ab : J.Adj a b)
    (one : ∀ x, J.degree x = 1) : ∀ x, x = a ∨ x = b := by
  have unique {x y z : V} (xy : J.Adj x y) (xz : J.Adj x z) : y = z :=
    Finset.card_le_one.mp (show (J.neighborFinset x).card ≤ 1 by rw [J.card_neighborFinset_eq_degree,one])
      y ((J.mem_neighborFinset x y).mpr xy) z ((J.mem_neighborFinset x z).mpr xz)
  intro x
  have path := (J.reachable_iff_reflTransGen _ _).mp (con a x)
  induction path with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl|rfl
    · exact Or.inr (unique h ab)
    · exact Or.inl (unique h ab.symm)

private theorem cycle_iso_of_degree_two (con : J.Connected) (two : ∀ x, J.degree x = 2) :
    ∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g J) := by
  let n := Fintype.card V
  obtain ⟨a⟩ := con.nonempty
  have size : 3 ≤ n := by have := J.degree_lt_card_verts a; rw [two] at this; exact this
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨e,nb⟩ := cyclic_numbering_of_card J (m:=n) rfl size con two
  let f := (ZMod.finEquiv n).toEquiv.trans e
  refine ⟨n,size,⟨⟨f,?_⟩⟩⟩
  intro i j
  let z := ZMod.finEquiv n
  have h := cycle_neighbors_mod size (z j) (z i)
  rw [z.symm_apply_apply,z.symm_apply_apply] at h
  change J.Adj (e (z i)) (e (z j)) ↔ _
  rw [nb,h]
  simp only [e.injective.eq_iff]

private theorem solid_of_constant_degree (s : Solid) (regular : ∀ x y, s.graph.degree x = s.graph.degree y) :
    s ∈ solidsFig2aToG := by
  have card (i j : Fin s.order) : (s.neighbors i).card = (s.neighbors j).card := by
    have eq (x : Fin s.order) : (s.neighbors x) = s.graph.neighborFinset x := by
      ext t
      exact (s.graph.mem_neighborFinset _ _).symm
    simpa only [eq,s.graph.card_neighborFinset_eq_degree] using regular i j
  cases s <;> first | decide | skip
  · have h := card 0 8
    exact False.elim ((by decide : (Solid.rhombicDodecahedron.neighbors 0).card ≠
      (Solid.rhombicDodecahedron.neighbors 8).card) h)
  · have h := card 0 20
    exact False.elim ((by decide : (Solid.rhombicTriacontahedron.neighbors 0).card ≠
      (Solid.rhombicTriacontahedron.neighbors 20).card) h)

namespace BivalentSide
variable (d : BivalentSide J)

include d in
private theorem pole_model {a b : Corners J} (ne : a ≠ b) (only : ∀ x, x = a ∨ x = b) :
    PreliminaryModel J := by
  let e := Equiv.ofBijective (![a,b] : Fin 2 → Corners J) (by
    constructor
    · intro i j equal
      fin_cases i <;> fin_cases j <;> simp_all
    · intro x
      rcases only x with h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩)
  let k := Fintype.card (Middles J)
  let mid := (Fintype.equivFin (Middles J)).symm
  let wrap : Corners J ⊕ Middles J ≃ V :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => not_not.symm)).trans
      (Equiv.sumCompl fun x => J.degree x ≠ 2)
  let f := (Equiv.sumCongr e mid).trans wrap
  have adjacent (c : Corners J) (m : Middles J) : J.Adj m.val c.val := by
    obtain ⟨x,y,xy,nb⟩ := d.ends m
    apply (nb _).mpr
    have cover : c = x ∨ c = y := by
      rcases only c with hc|hc <;> rcases only x with hx|hx <;> rcases only y with hy|hy <;>
        first | exact Or.inl (hc.trans hx.symm) | exact Or.inr (hc.trans hy.symm) | exact (xy (hx.trans hy.symm)).elim
    exact cover.imp (congrArg Subtype.val) (congrArg Subtype.val)
  refine .poles k ⟨f,?_⟩
  rintro (i|i) (j|j)
  · simp only [completeBipartiteGraph_adj]; simp
    exact fun h => (e j).property ((d.opposite h).mp (e i).property)
  · apply Iff.intro (fun _ => by simp [completeBipartiteGraph]) (fun _ => (adjacent (e i) (mid j)).symm)
  · apply Iff.intro (fun _ => by simp [completeBipartiteGraph]) (fun _ => adjacent (e j) (mid i))
  · simp only [completeBipartiteGraph_adj]; simp
    exact fun h => ((d.opposite h).mpr (mid j).property) (mid i).property

include d in
theorem preliminary_of_minimum_degree (minimum : OneColorMinimumDegreeCatalogue)
    (pl : Planar J) (con : J.Connected) : PreliminaryModel J := by
  let K := core J
  let m : Middles J := ⟨d.middle,d.two⟩
  let a := d.left m
  let b := d.right m
  have ab : K.Adj a b := d.link m
  have kc := d.core_connected con
  have one : OneEdgeColor K := ⟨a,b,ab,fun _ _ h => Or.inl (d.core_uniform h ab)⟩
  have reg (x y : Corners J) : K.degree x = K.degree y := by
    obtain ⟨u,xu⟩ := one.incident kc x
    obtain ⟨v,yv⟩ := one.incident kc y
    exact OneEdgeColor.degree_agrees (profile_right_endpoint (profile_reverse (d.core_uniform xu yv)))
  have pos := (K.degree_pos_iff_exists_adj a).mpr ⟨b,ab⟩
  obtain ⟨k,hk,⟨iso⟩⟩ := d.uniform_subdivision
  rcases (show K.degree a = 1 ∨ K.degree a = 2 ∨ 3 ≤ K.degree a by omega) with oneDeg|two|high
  · exact d.pole_model ab.1 (two_vertices_of_degree_one kc ab fun x => (reg x a).trans oneDeg)
  · obtain ⟨n,size,⟨f⟩⟩ := cycle_iso_of_degree_two kc (fun x => (reg x a).trans two)
    exact .cycle n k size hk ((subdivisionCongr f k).trans iso)
  · obtain ⟨s,⟨f⟩⟩ := minimum K (d.core_planar pl) kc (fun x => high.trans_eq (reg a x)) one
    have deg (x : Fin s.order) : s.graph.degree x = K.degree (f x) := by
      rw [← s.graph.card_neighborSet_eq_degree,← K.card_neighborSet_eq_degree]
      exact Fintype.card_congr (f.toEquiv.subtypeEquiv fun _ => f.map_rel_iff.symm)
    have allowed := solid_of_constant_degree s fun x y => (deg x).trans ((reg _ _).trans (deg y).symm)
    exact .subdivided s allowed k hk ((subdivisionCongr f k).trans iso)

end BivalentSide

/-- La discusión de la definición 18 se deduce del caso de grado mínimo tres. -/
theorem componentCatalogue_of_minimum_degree (minimum : OneColorMinimumDegreeCatalogue) : KieferNeuenComponentCatalogue := by
  intro V _ J pl con many one
  change OneEdgeColor J at one
  by_cases low : ∃ x, J.degree x = 2
  · obtain ⟨x,hx⟩ := low
    obtain ⟨d⟩ := BivalentSide.exists_of_degree_two one con many hx
    exact d.preliminary_of_minimum_degree minimum pl con
  · have dense (x : V) : 3 ≤ J.degree x := by
      have le := (one.degree_bounds con many).1 x
      have ne : J.degree x ≠ 2 := fun eq => low ⟨x,eq⟩
      omega
    obtain ⟨s,⟨f⟩⟩ := minimum J pl con dense one
    exact .original s f

end PlanarWL.Article
