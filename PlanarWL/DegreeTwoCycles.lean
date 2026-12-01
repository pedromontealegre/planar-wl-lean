import PlanarWL.PairDetection
import Mathlib.Combinatorics.SimpleGraph.Dart

namespace PlanarWL
namespace DegreeTwo
open PairGluing
open scoped Classical

variable {V W : Type*} {K : SimpleGraph V}

def Bivalent (K : SimpleGraph V) (x : V) : Prop := ∃ a b, TwoNeighbors K x a b

theorem bivalent_iff_degree [Fintype V] (K : SimpleGraph V) (x : V) :
    Bivalent K x ↔ K.degree x = 2 := by
  rw [← K.card_neighborFinset_eq_degree,Finset.card_eq_two]
  constructor
  · rintro ⟨a,b,ne,nb⟩
    exact ⟨a,b,ne,by ext y; simpa only [SimpleGraph.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton] using nb y⟩
  · rintro ⟨a,b,ne,nb⟩
    refine ⟨a,b,ne,fun y => ?_⟩
    simpa only [SimpleGraph.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton] using
      (show y ∈ K.neighborFinset x ↔ y ∈ ({a,b} : Finset V) from nb ▸ Iff.rfl)

private theorem bivalent_transfer [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {x : V} {u : W}
    (p : profile G x x = profile H u u) (h : Bivalent G.graph x) : Bivalent H.graph u := by
  obtain ⟨s,t,nb⟩ := h
  obtain ⟨f,hf⟩ := match_witnesses p
  exact ⟨f s,f t,two_neighbors_transport nb p (f.injective.ne nb.1)
    ((adj_of_atom (profile_atom (hf s).1)).mp ((nb.2 s).mpr (Or.inl rfl)))
    ((adj_of_atom (profile_atom (hf t).1)).mp ((nb.2 t).mpr (Or.inr rfl)))⟩

theorem bivalent_agrees [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {x : V} {u : W}
    (diag : profile G x x = profile H u u) : Bivalent G.graph x ↔ Bivalent H.graph u :=
  ⟨bivalent_transfer diag,bivalent_transfer diag.symm⟩

private theorem other_neighbor (all : ∀ v, Bivalent K v) (d : K.Dart) :
    ∃! y, K.Adj d.snd y ∧ y ≠ d.fst := by
  obtain ⟨a,b,ne,nb⟩ := all d.snd
  rcases (nb d.fst).mp d.adj.symm with h | h
  · refine ⟨b,⟨(nb _).mpr (Or.inr rfl),h ▸ ne.symm⟩,fun y hy => ?_⟩
    exact ((nb y).mp hy.1).resolve_left (fun eq => hy.2 (eq.trans h.symm))
  · refine ⟨a,⟨(nb _).mpr (Or.inl rfl),h ▸ ne⟩,fun y hy => ?_⟩
    exact ((nb y).mp hy.1).resolve_right (fun eq => hy.2 (eq.trans h.symm))

private noncomputable def advance (all : ∀ v, Bivalent K v) (d : K.Dart) : K.Dart :=
  ⟨(d.snd,(other_neighbor all d).exists.choose),(other_neighbor all d).exists.choose_spec.1⟩

private theorem reverse_advance (all : ∀ v, Bivalent K v) (d : K.Dart) :
    advance all (advance all d).symm = d.symm := by
  apply SimpleGraph.Dart.ext
  refine Prod.ext rfl ?_
  apply (other_neighbor all (advance all d).symm).unique
  · exact (other_neighbor all (advance all d).symm).exists.choose_spec
  · exact ⟨d.adj.symm,(other_neighbor all d).exists.choose_spec.2.symm⟩

/-- La permutación de arcos orientados avanza siempre por el otro vecino. -/
private noncomputable def step (all : ∀ v, Bivalent K v) : Equiv.Perm K.Dart where
  toFun := advance all
  invFun d := (advance all d.symm).symm
  left_inv d := congrArg SimpleGraph.Dart.symm (reverse_advance all d)
  right_inv d := reverse_advance all d.symm

theorem cycle_order_of_bivalent (con : K.Connected) (all : ∀ v, Bivalent K v) : PairDetection.CycleOrder K := by
  obtain ⟨x⟩ := con.nonempty
  obtain ⟨y,_,nb⟩ := all x
  let d : K.Dart := ⟨(x,y),(nb.2 _).mpr (Or.inl rfl)⟩
  let h := step all
  let arcs (i : ℤ) := (h ^ i) d
  let p (i : ℤ) := (arcs i).fst
  have shift (i : ℤ) : arcs (i+1) = advance all (arcs i) := by
    change (h ^ (i+1)) d = h ((h ^ i) d)
    rw [add_comm,zpow_add,Equiv.Perm.mul_apply,zpow_one]
  have after (i : ℤ) : p (i+1) = (arcs i).snd := congrArg (fun e : K.Dart => e.fst) (shift i)
  have before (i : ℤ) : (arcs (i-1)).snd = p i := by simpa only [sub_add_cancel] using (after (i-1)).symm
  have other (i : ℤ) : p (i+1) = (advance all (arcs (i-1))).snd := by
    rw [after,← shift,sub_add_cancel]
  have spec (i : ℤ) := (other_neighbor all (arcs (i-1))).exists.choose_spec
  have ne (i : ℤ) : p (i-1) ≠ p (i+1) := by rw [other]; exact (spec i).2.symm
  have adj (i : ℤ) (v : V) : K.Adj v (p i) ↔ v = p (i-1) ∨ v = p (i+1) := by
    have prev : K.Adj (p i) (p (i-1)) := before i ▸ (arcs (i-1)).adj.symm
    have next : K.Adj (p i) (p (i+1)) := after i ▸ (arcs i).adj
    obtain ⟨_,_,two⟩ := all (p i)
    exact (K.adj_comm _ _).trans ((two.from_incident (ne i) prev next).2 v)
  refine ⟨p,?_,ne,adj⟩
  intro v
  have range_of_reach {w : V} (r : Relation.ReflTransGen K.Adj (p 0) w) : w ∈ Set.range p := by
    induction r with
    | refl => exact ⟨0,rfl⟩
    | @tail u w _ edge ih =>
      obtain ⟨i,rfl⟩ := ih
      exact ((adj i w).mp edge.symm).elim (fun e => ⟨i-1,e.symm⟩) (fun e => ⟨i+1,e.symm⟩)
  exact range_of_reach ((K.reachable_iff_reflTransGen _ _).mp (con.preconnected _ v))

end DegreeTwo
end PlanarWL
