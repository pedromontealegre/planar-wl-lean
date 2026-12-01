import PlanarWL.OneColorConnectivity
import PlanarWL.SidePatch
import PlanarWL.PolygonJordan
import PlanarWL.PlaneFaceIncidence

/-! Un ciclo inducido de longitud a lo sumo cinco en un grafo cúbico
3-conexo es periférico. En un dibujo planar delimita una cara. -/

namespace PlanarWL.Article
open Set Tutte PolygonSeparation
open scoped Classical Topology

variable {V : Type} [Fintype V] {J : SimpleGraph V}

structure Wedge (J : SimpleGraph V) where
  a : V
  b : V
  c : V
  ab : J.Adj a b
  ac : J.Adj a c
  ne : b ≠ c

namespace Wedge
omit [Fintype V] in
@[ext] theorem ext {x y : Wedge J} (a : x.a = y.a) (b : x.b = y.b) (c : x.c = y.c) : x=y := by
  cases x; cases y; simp_all

variable (reg : ∀ x, J.degree x = 3)

include reg in
theorem unique_third (w : Wedge J) : ∃! d, J.Adj w.a d ∧ d ≠ w.b ∧ d ≠ w.c := by
  classical
  let S := ((J.neighborFinset w.a).erase w.b).erase w.c
  have hb := (J.mem_neighborFinset _ _).mpr w.ab
  have hc := (J.mem_neighborFinset _ _).mpr w.ac
  have one : S.card = 1 := by
    change (Finset.erase _ _).card = 1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨w.ne.symm,hc⟩),Finset.card_erase_of_mem hb,
      J.card_neighborFinset_eq_degree,reg]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp one
  have mem (x : V) : x = d ↔ J.Adj w.a x ∧ x ≠ w.b ∧ x ≠ w.c := by
    have equal : x ∈ S ↔ x ∈ ({d} : Finset V) := hd ▸ Iff.rfl
    simpa only [S,Finset.mem_erase,SimpleGraph.mem_neighborFinset,Finset.mem_singleton,and_comm,and_left_comm,and_assoc] using equal.symm
  exact ⟨d,(mem _).mp rfl,fun x hx => (mem _).mpr hx⟩

end Wedge

/-- Numeración de un ciclo inducido con una orientación elegida. -/
structure ShortRim (J : SimpleGraph V) (p : ℕ) where
  corner : ZMod p ↪ V
  step : ∀ i, J.Adj (corner i) (corner (i+1))
  induced : ∀ i j, J.Adj (corner i) (corner j) → j = i+1 ∨ i = j+1

namespace ShortRim
variable {p : ℕ} [NeZero p] (r : ShortRim J p)

def Anchored (w : Wedge J) : Prop := r.corner 0 = w.a ∧ r.corner 1 = w.b ∧ r.corner (-1) = w.c

theorem complement_connected (reg : ∀ x, J.degree x = 3) (three : ThreeConnected J)
    (long : 3 ≤ p) (short : p ≤ 5) : (J.induce (range r.corner)ᶜ).Preconnected := by
  classical
  let S := range r.corner
  intro x y
  by_contra apart
  let A := patchSet J S x
  let B := patchSet J S y
  have notBoth {v : V} (ha : v ∈ A) (hb : v ∈ B) := apart (ha.choose_spec.trans hb.choose_spec.symm)
  have xx : x.val ∈ A := ⟨x.property,.refl _⟩
  have yy : y.val ∈ B := ⟨y.property,.refl _⟩
  have la := three_contacts three ⟨x.val,xx⟩ (fun h => notBoth h yy) (fun h => y.property (patch_contacts_subset x h))
  have lb := three_contacts three ⟨y.val,yy⟩ (fun h => notBoth xx h) (fun h => x.property (patch_contacts_subset y h))
  let K := (contacts J A).toFinite.toFinset
  let L := (contacts J B).toFinite.toFinset
  have disjoint : Disjoint K L := Finset.disjoint_left.mpr (by
    intro z za zb
    have ha : z ∈ contacts J A := (Set.Finite.mem_toFinset _).mp za
    have hb : z ∈ contacts J B := (Set.Finite.mem_toFinset _).mp zb
    obtain ⟨i,rfl⟩ := patch_contacts_subset x ha
    let w : Wedge J := ⟨r.corner i,r.corner (i-1),r.corner (i+1),by
      simpa only [sub_add_cancel] using (r.step (i-1)).symm,r.step i,r.corner.injective.ne (prev_ne_next long i)⟩
    obtain ⟨_,u,hu,ua⟩ := ha
    obtain ⟨_,v,hv,va⟩ := hb
    have away (t : V) (ht : t ∉ S) : t ≠ w.b ∧ t ≠ w.c :=
      ⟨fun h => ht ⟨_,h.symm⟩,fun h => ht ⟨_,h.symm⟩⟩
    have eq := (w.unique_third reg).unique (And.intro ua.symm (away u hu.choose)) (And.intro va.symm (away v hv.choose))
    exact notBoth hu (eq ▸ hv))
  have sub : K ∪ L ⊆ Finset.univ.map r.corner := by
    intro z hz
    have hit : z ∈ S := (Finset.mem_union.mp hz).elim
      (fun h => patch_contacts_subset x ((Set.Finite.mem_toFinset _).mp h))
      (fun h => patch_contacts_subset y ((Set.Finite.mem_toFinset _).mp h))
    simpa only [Finset.mem_map,Finset.mem_univ,true_and] using hit
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_map,Finset.card_univ,ZMod.card] at bound
  change 3 ≤ K.card at la
  change 3 ≤ L.card at lb
  omega

omit [Fintype V] in
theorem equal_of_range {s : ShortRim J p} (size : 3 ≤ p) (sets : range r.corner = range s.corner)
    (start : r.corner 0 = s.corner 0) (next : r.corner 1 = s.corner 1) : r = s := by
  have atN (n : ℕ) : r.corner (n : ZMod p) = s.corner n ∧ r.corner ((n : ZMod p)+1) = s.corner ((n : ZMod p)+1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_add] using And.intro start next
    | succ n ih =>
      let i := (n : ZMod p)+1
      have eq : r.corner i = s.corner i := ih.2
      obtain ⟨j,hj⟩ : s.corner (i+1) ∈ range r.corner := sets ▸ mem_range_self _
      have edge : J.Adj (r.corner i) (r.corner j) := by rw [eq,hj]; exact s.step i
      have before : r.corner (i-1) = s.corner (i-1) := by simpa [i] using ih.1
      have after : r.corner (i+1) = s.corner (i+1) := by
        rcases r.induced _ _ edge with h|h
        · exact h ▸ hj
        · have jeq : j=i-1 := by rw [h]; ring
          rw [jeq,before] at hj
          exact (prev_ne_next size i (s.corner.injective hj)).elim
      simpa only [Nat.cast_succ] using And.intro eq after
  have all (i : ZMod p) : r.corner i = s.corner i := by simpa only [ZMod.natCast_zmod_val] using (atN i.val).1
  cases r; cases s; congr 1
  exact Function.Embedding.ext all

include r in
theorem facial {pos : V → ℝ × ℝ} (draw : Drawing J pos) (reg : ∀ x, J.degree x = 3)
    (three : ThreeConnected J) (size : 3 ≤ p) (short : p ≤ 5) :
    ∃ z ∉ drawingTrace J pos, frontier (connectedComponentIn (drawingTrace J pos)ᶜ z) = boundaryTrace pos r.corner := by
  obtain ⟨z,hz,_,hf⟩ := face_of_nonseparating_cycle polygonJordan draw size r.corner r.step r.induced
    (r.complement_connected reg three size short)
  exact ⟨z,hz,hf⟩

omit [Fintype V] [NeZero p] in
theorem range_of_trace {s : ShortRim J p} {pos : V → ℝ × ℝ} (draw : Drawing J pos)
    (eq : boundaryTrace pos r.corner = boundaryTrace pos s.corner) : range r.corner = range s.corner := by
  have on (u : ShortRim J p) (a : V) : pos a ∈ boundaryTrace pos u.corner ↔ a ∈ range u.corner := by
    refine ⟨fun h => by_contra fun hn => vertex_off_trace draw u.step hn h,?_⟩
    rintro ⟨i,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩
  ext v
  rw [←on r,←on s,eq]

/-- Al pasar por la misma arista hay como máximo dos contornos de este
tipo. Si todas las cuñas están cubiertas, cada una determina uno solo. -/
theorem unique_at_wedge (pl : Planar J) (reg : ∀ x, J.degree x = 3) (three : ThreeConnected J)
    (size : 3 ≤ p) (short : p ≤ 5) (all : ∀ w : Wedge J, ∃ c : ShortRim J p, c.Anchored w)
    (w : Wedge J) : ∃! c : ShortRim J p, c.Anchored w := by
  obtain ⟨pos,draw⟩ := pl
  obtain ⟨c,hc⟩ := all w
  refine ⟨c,hc,fun s hs => ?_⟩
  obtain ⟨v,av,vb,vc⟩ := (w.unique_third reg).exists
  let w' : Wedge J := ⟨w.a,w.b,v,w.ab,av,vb.symm⟩
  obtain ⟨t,ht⟩ := all w'
  let mid := PlaneEuler.center (pos w.a) (pos w.b)
  have inside := PlaneEuler.center_inside (pos w.a) (pos w.b)
  have points : mid ∈ drawingTrace J pos := Or.inr ⟨_,_,w.ab,openSegment_subset_segment ℝ _ _ inside⟩
  obtain ⟨a,_,b,_,_,_,opts,_⟩ := incident_components_of_flat points (flat_edge draw w.ab inside)
  let R z := connectedComponentIn (drawingTrace J pos)ᶜ z
  have opt (u : ShortRim J p) (ha : u.corner 0 = w.a) (hb : u.corner 1 = w.b) :
      boundaryTrace pos u.corner = frontier (R a) ∨ boundaryTrace pos u.corner = frontier (R b) := by
    obtain ⟨z,_,front⟩ := u.facial draw reg three size short
    have on : mid ∈ boundaryTrace pos u.corner := Set.mem_iUnion.mpr ⟨0,by
      rw [zero_add,ha,hb]; exact openSegment_subset_segment ℝ _ _ inside⟩
    exact (opts z (front.symm ▸ on)).imp (fun eq => front.symm.trans (congrArg frontier eq))
      (fun eq => front.symm.trans (congrArg frontier eq))
  have eqOf {u q : ShortRim J p} (ha : u.corner 0 = q.corner 0) (hb : u.corner 1 = q.corner 1)
      (h : boundaryTrace pos u.corner = boundaryTrace pos q.corner) : u = q :=
    u.equal_of_range size (u.range_of_trace draw h) ha hb
  have tc : t ≠ c := fun h => vc (ht.2.2.symm.trans (h ▸ hc.2.2))
  have ts : t ≠ s := fun h => vc (ht.2.2.symm.trans (h ▸ hs.2.2))
  have hc0 := hc.1
  have hs0 := hs.1
  have ht0 : t.corner 0 = w.a := ht.1
  have ht1 : t.corner 1 = w.b := ht.2.1
  rcases opt t ht0 ht1 with ta|tb <;> rcases opt s hs0 hs.2.1 with sa|sb <;> rcases opt c hc0 hc.2.1 with ca|cb <;>
    first | exact eqOf (hs0.trans hc0.symm) (hs.2.1.trans hc.2.1.symm) (sa.trans ca.symm) |
      exact eqOf (hs0.trans hc0.symm) (hs.2.1.trans hc.2.1.symm) (sb.trans cb.symm) |
      exact (ts (eqOf (ht0.trans hs0.symm) (ht1.trans hs.2.1.symm) (ta.trans sa.symm))).elim |
      exact (ts (eqOf (ht0.trans hs0.symm) (ht1.trans hs.2.1.symm) (tb.trans sb.symm))).elim |
      exact (tc (eqOf (ht0.trans hc0.symm) (ht1.trans hc.2.1.symm) (ta.trans ca.symm))).elim |
      exact (tc (eqOf (ht0.trans hc0.symm) (ht1.trans hc.2.1.symm) (tb.trans cb.symm))).elim

end ShortRim
end PlanarWL.Article
