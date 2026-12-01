import PlanarWL.PoleContacts
import PlanarWL.DegreeTwoCycles
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace PlanarWL.Article

open scoped Classical

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem prev_ne_next (size : 3 ≤ m) (i : ZMod m) : i-1 ≠ i+1 := by
  intro eq
  have two : (2 : ZMod m) = 0 := by linear_combination -eq
  have val := ZMod.val_natCast_of_lt (show 2 < m by omega)
  change (2 : ZMod m).val = 2 at val
  simp [two] at val

/-- Numeración modular sin repeticiones de todos los vértices del ciclo
formado por una traza conexa de grado dos. -/
theorem cyclic_numbering_of_card {X : Type} [Fintype X] (K : SimpleGraph X)
    (card : Fintype.card X = m) (size : 3 ≤ m) (con : K.Connected)
    (two : ∀ x, K.degree x = 2) :
    ∃ e : ZMod m ≃ X, ∀ i j, K.Adj j (e i) ↔ j = e (i-1) ∨ j = e (i+1) := by
  classical
  let a : X := Classical.choice con.nonempty
  have cycles : K.IsCycles := by
    intro v _
    simpa only [Set.ncard_eq_toFinset_card',SimpleGraph.card_neighborFinset_eq_degree] using two v
  obtain ⟨u,v,neighbors⟩ := (DegreeTwo.bivalent_iff_degree K a).mpr (two a)
  have edge := (neighbors.2 u).mpr (Or.inl rfl)
  obtain ⟨p,cycle,cover⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K.connectedComponentMk a) (v := a) rfl ⟨u,edge⟩
  let visit (i : Fin p.length) := p.getVert i.val
  have inj : Function.Injective visit := by
    intro i j h
    exact Fin.ext (cycle.getVert_injOn' (by change i.val ≤ p.length-1; omega)
      (by change j.val ≤ p.length-1; omega) h)
  have surj : Function.Surjective visit := by
    intro j
    have covered : j ∈ p.toSubgraph.verts := cover ▸ (SimpleGraph.ConnectedComponent.eq.mpr (con j a))
    obtain ⟨i,eq,le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp covered)
    rcases le.lt_or_eq with h | rfl
    · exact ⟨⟨i,h⟩,eq⟩
    · exact ⟨⟨0,by have := cycle.three_le_length; omega⟩,p.getVert_zero.trans (p.getVert_length.symm.trans eq)⟩
  have len : p.length = m := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective visit ⟨inj,surj⟩)).trans card
  let e := (ZMod.finEquiv m).symm.toEquiv.trans ((finCongr len.symm).trans (Equiv.ofBijective visit ⟨inj,surj⟩))
  have val (i : ZMod m) : e i = p.getVert i.val := by
    change p.getVert ((ZMod.finEquiv m).symm i).val = _
    congr 1
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  haveI : Fact (1 < m) := ⟨by omega⟩
  have next (i : ZMod m) : K.Adj (e i) (e (i+1)) := by
    rw [val,val,ZMod.val_add,ZMod.val_one]
    have lt := ZMod.val_lt i
    have edge := p.adj_getVert_succ (show i.val < p.length by omega)
    by_cases h : i.val+1 < m
    · simpa only [Nat.mod_eq_of_lt h] using edge
    · have endIndex : i.val+1 = m := by omega
      simpa only [endIndex,Nat.mod_self,p.getVert_zero,← len,p.getVert_length] using edge
  refine ⟨e,fun i j => ?_⟩
  obtain ⟨_,_,nb⟩ := (DegreeTwo.bivalent_iff_degree K (e i)).mpr (two _)
  have prev : K.Adj (e i) (e (i-1)) := by simpa only [sub_add_cancel] using (next (i-1)).symm
  exact (K.adj_comm _ _).trans ((nb.from_incident (e.injective.ne (prev_ne_next size i)) prev (next i)).2 j)

theorem cyclic_numbering (K : SimpleGraph (Fin m)) (size : 3 ≤ m) (con : K.Connected)
    (two : ∀ x, K.degree x = 2) :
    ∃ e : ZMod m ≃ Fin m, ∀ i j, K.Adj j (e i) ↔ j = e (i-1) ∨ j = e (i+1) :=
  cyclic_numbering_of_card K (Fintype.card_fin m) size con two

variable {V : Type} [Fintype V] {G : Graph V}

def Occurrence.poleTraceColor (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m))) (r : StableColor) : Prop :=
  ∃ i j, o.equatorTrace.Adj i j ∧ profile G (o.equatorial i) (o.equatorial j) = r

omit [NeZero m] in
theorem Occurrence.trace_color_iff (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m)))
    (marks : o.partMarks) (v : V) (j : Fin m) :
    o.poleTraceColor (profile G v (o.equatorial j)) ↔ ∃ i, v = o.equatorial i ∧ o.equatorTrace.Adj i j := by
  constructor
  · rintro ⟨a,b,h,eq⟩
    have marked := (marks.2 _).mpr ⟨a,rfl⟩
    obtain ⟨i,rfl⟩ := (marks.2 v).mp (profile_right_endpoint (profile_reverse eq) ▸ marked)
    have agrees := skeletonContact_agrees G G (fun r => o.marks.middle r ∨ o.marks.corner r)
    rw [← o.support_marked marks] at agrees
    exact ⟨i,rfl,(iff_of_eq (agrees eq)).mp h⟩
  · rintro ⟨i,rfl,h⟩
    exact ⟨i,j,h,rfl⟩

theorem Occurrence.equator_order (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m)))
    (size : 3 ≤ m) (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph) :
    ∃ e : ZMod m ≃ Fin m, VisibleCycle G o.poleTraceColor (fun i : ℤ => o.equatorial (e i)) ∧
      ∀ i j, o.equatorTrace.Adj j (e i) ↔ j = e (i-1) ∨ j = e (i+1) := by
  classical
  obtain ⟨e,nb⟩ := cyclic_numbering o.equatorTrace size (o.trace_connected size three) (o.trace_degree_two size three exclude)
  refine ⟨e,⟨fun i h => prev_ne_next size (i : ZMod m) ?_,fun i v => ?_⟩,nb⟩
  · simpa only [Int.cast_sub,Int.cast_add,Int.cast_one] using e.injective (o.equatorial.injective h)
  · simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    rw [o.trace_color_iff (pole_marks m size o)]
    constructor
    · rintro ⟨j,rfl,h⟩
      exact ((nb _ j).mp h).imp (congrArg o.equatorial) (congrArg o.equatorial)
    · rintro (rfl | rfl)
      · exact ⟨_,rfl,(nb _ _).mpr (Or.inl rfl)⟩
      · exact ⟨_,rfl,(nb _ _).mpr (Or.inr rfl)⟩

end PlanarWL.Article
