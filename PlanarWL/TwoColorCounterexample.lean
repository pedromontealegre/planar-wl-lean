import PlanarWL.DegreeTwoCycles
import PlanarWL.FaryWoodGeometry
import Mathlib.Logic.Equiv.Option

/-! Tres caminos de longitud tres con extremos comunes refutan la premisa
auxiliar de rigidez para dos colores diagonales. -/

namespace PlanarWL.PairDetection

namespace ThetaThree

abbrev V := Bool × Option (Fin 3)

private def adjacent : V → V → Prop
  | (_, none), (_, none) => False
  | (s, none), (t, some _) | (s, some _), (t, none) => s = t
  | (s, some i), (t, some j) => s ≠ t ∧ i = j

def graph : SimpleGraph V where
  Adj := adjacent
  symm := by
    rintro ⟨s, _ | i⟩ ⟨t, _ | j⟩ <;> simp [adjacent, eq_comm, ne_comm]
  loopless := by rintro ⟨s, _ | i⟩ <;> simp [adjacent]

private instance : DecidableRel graph.Adj := by
  rintro ⟨s, _ | i⟩ ⟨t, _ | j⟩ <;> dsimp [graph, adjacent] <;> infer_instance

private abbrev root (z : V) : V := (!z.1, none)

set_option maxRecDepth 12000 in
private theorem short_paths : ∀ z x : V, x ≠ z →
    x = root z ∨ graph.Adj x (root z) ∨
    (∃ y, y ≠ z ∧ graph.Adj x y ∧ graph.Adj y (root z)) ∨
    ∃ y w, y ≠ z ∧ w ≠ z ∧ graph.Adj x y ∧ graph.Adj y w ∧ graph.Adj w (root z) := by
  decide

theorem delete_preconnected (z : V) : (graph.induce {x | x ≠ z}).Preconnected := by
  let D := graph.induce {x | x ≠ z}
  let r : {x : V // x ≠ z} := ⟨root z, by rintro h; have := congrArg Prod.fst h; cases z.1 <;> simp_all [root]⟩
  have join (x : {x : V // x ≠ z}) : D.Reachable x r := by
    rcases short_paths z x x.property with eq | e | ⟨y,hy,e,f⟩ | ⟨y,w,hy,hw,e,f,g⟩
    · exact (Subtype.ext eq : x = r) ▸ SimpleGraph.Reachable.refl _
    · exact (show D.Adj x r from e).reachable
    · let u : {x : V // x ≠ z} := ⟨y,hy⟩
      exact (show D.Adj x u from e).reachable.trans (show D.Adj u r from f).reachable
    · let u : {x : V // x ≠ z} := ⟨y,hy⟩
      let v : {x : V // x ≠ z} := ⟨w,hw⟩
      exact (show D.Adj x u from e).reachable.trans
        ((show D.Adj u v from f).reachable.trans (show D.Adj v r from g).reachable)
  exact fun x y => (join x).trans (join y).symm

theorem preconnected : graph.Preconnected := by
  have spare : ∀ x y : V, ∃ z : V, x ≠ z ∧ y ≠ z := by decide
  intro x y
  obtain ⟨z,hx,hy⟩ := spare x y
  exact (delete_preconnected z ⟨x,hx⟩ ⟨y,hy⟩).map (SimpleGraph.Embedding.induce _).toHom

abbrev a : V := (false, none)
abbrev b : V := (true, some 0)

theorem separates : Separates graph a b := by
  refine ⟨by decide, fun pre => ?_⟩
  let D := graph.induce ({a,b} : Set V)ᶜ
  let x : ↥(({a,b} : Set V)ᶜ) := ⟨(false, some 0), by decide⟩
  let t : ↥(({a,b} : Set V)ᶜ) := ⟨(true, none), by decide⟩
  obtain ⟨w⟩ := pre x t
  have isolated : ∀ v : V, graph.Adj (false, some 0) v → v = a ∨ v = b := by decide
  have stays {y : ↥(({a,b} : Set V)ᶜ)} (w : D.Walk x y) : x = y := by
    cases w with
    | nil => rfl
    | cons e _ =>
      have no_adj (v : ↥(({a,b} : Set V)ᶜ)) : ¬ D.Adj x v := fun h =>
        v.property (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using isolated v h)
      exact (no_adj _ e).elim
  exact (by decide : x ≠ t) (stays w)

private def rename (s : Equiv.Perm Bool) (p : Equiv.Perm (Fin 3)) :
    Iso (uncolored graph) (uncolored graph) where
  bij := s.prodCongr p.optionCongr
  vertex := fun _ => rfl
  edge := by
    rintro ⟨u, _ | i⟩ ⟨v, _ | j⟩ <;>
      simp [Graph.edge, uncolored, graph, adjacent, Equiv.optionCongr]

theorem two_colors (v : V) : profile (uncolored graph) v v = profile (uncolored graph) a a ∨
    profile (uncolored graph) v v = profile (uncolored graph) b b := by
  rcases v with ⟨s, _ | i⟩
  · left
    let f := rename (Equiv.swap s false) (Equiv.refl _)
    have h : f.bij (s,none) = a := by simp [f, rename, Equiv.optionCongr]
    exact funext fun n => by simpa only [h] using f.two n (s,none) (s,none)
  · right
    let f := rename (Equiv.swap s true) (Equiv.swap i 0)
    have h : f.bij (s,some i) = b := by simp [f, rename, Equiv.optionCongr]
    exact funext fun n => by simpa only [h] using f.two n (s,some i) (s,some i)

open Tutte.Fary.Wood

/-- Coordenadas enteras de los extremos y de las tres ramas. -/
private def lattice : V → ℤ × ℤ
  | (false, none) => (0,0)
  | (true, none) => (37,0)
  | (false, some j) => ![(7,14), (9,1), (5,-17)] j
  | (true, some j) => ![(25,15), (22,-1), (27,-14)] j

private def area (a b c : V) : ℤ :=
  ((lattice b).1 - (lattice a).1) * ((lattice c).2 - (lattice a).2) -
  ((lattice b).2 - (lattice a).2) * ((lattice c).1 - (lattice a).1)

private theorem separated {p q r s : ℝ × ℝ} (h : 0 < orient p q r * orient p q s) :
    Disjoint (openSegment ℝ p q) (openSegment ℝ r s) := by
  rw [Set.disjoint_left]
  rintro z a ⟨u,v,hu,hv,sum,rfl⟩
  have zero := flat_segment (openSegment_subset_segment ℝ _ _ a)
  rw [orient_mix _ _ _ _ sum] at zero
  rcases mul_pos_iff.mp h with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · linarith [mul_pos hu hr, mul_pos hv hs]
  · linarith [mul_neg_of_pos_of_neg hu hr, mul_neg_of_pos_of_neg hv hs]

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem planar : Planar graph := by
  let p : V → ℝ × ℝ := fun x => ((lattice x).1, (lattice x).2)
  have det (a b c) : orient (p a) (p b) (p c) = (area a b c : ℝ) := by
    simp [p, orient, area]
  have inject : ∀ x y, (lattice x).1 = (lattice y).1 → x = y := by decide
  have gp : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → area a b c ≠ 0 := by decide
  have edges : ∀ a b c d, (graph.Adj a b ∧ graph.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) →
      0 < area a b c * area a b d ∨ 0 < area c d a * area c d b := by decide
  have pi : Function.Injective p := by
    intro x y h
    have q : ((lattice x).1 : ℝ) = ((lattice y).1 : ℝ) := congrArg Prod.fst h
    exact inject x y (by exact_mod_cast q)
  refine ⟨p,drawing_of_separated pi
    (fun a b c ab ac bc => by rw [det]; exact_mod_cast gp a b c ab ac bc) ?_⟩
  intro a b c d ab cd ac ad bc bd
  rcases edges a b c d ⟨ab,cd,ac,ad,bc,bd⟩ with h | h
  · apply separated
    rw [det,det]
    exact_mod_cast h
  · apply Disjoint.symm
    apply separated
    rw [det,det]
    exact_mod_cast h

theorem size_and_degrees : Fintype.card V = 8 ∧ graph.degree a = 3 ∧ graph.degree b = 2 := by decide

private theorem branches : ¬ DegreeTwo.Bivalent graph a ∧ DegreeTwo.Bivalent graph b := by
  unfold DegreeTwo.Bivalent PairGluing.TwoNeighbors
  decide

theorem colors_distinct : profile (uncolored graph) a a ≠ profile (uncolored graph) b b :=
  fun h => branches.1 ((DegreeTwo.bivalent_agrees h).mpr branches.2)

theorem not_cycle : ¬ CycleOrder graph := by
  rintro ⟨p,onto,dist,adj⟩
  obtain ⟨i,hi⟩ := onto a
  apply branches.1
  refine ⟨p (i-1),p (i+1),dist i,fun y => ?_⟩
  rw [← hi, SimpleGraph.adj_comm]
  exact adj i y

end ThetaThree

theorem not_twoColorCycleRigidity : ¬ TwoColorCycleRigidity := fun rigid =>
  ThetaThree.not_cycle (rigid ThetaThree.graph _ _ ThetaThree.preconnected
    ThetaThree.delete_preconnected ThetaThree.two_colors ThetaThree.separates)

end PlanarWL.PairDetection
