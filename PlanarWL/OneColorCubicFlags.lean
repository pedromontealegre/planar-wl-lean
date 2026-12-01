import PlanarWL.OneColorShortFaces
import PlanarWL.OneColorPolyhedralMaps

/-! Transición por una cara de un grafo cúbico. En cada arista orientada
hay dos cuñas. Invertir el recorrido facial permuta biyectivamente esas dos
cuñas y por tanto conmuta con el intercambio de su tercer vértice. -/

namespace PlanarWL.Article
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V} {p : ℕ} [NeZero p]

namespace ShortRim

def shift (r : ShortRim J p) (i : ZMod p) : ShortRim J p where
  corner := (Equiv.addRight i).toEmbedding.trans r.corner
  step j := by simpa [add_assoc,add_comm,add_left_comm] using r.step (j+i)
  induced u v h := by
    rcases r.induced _ _ h with eq|eq
    · left; change v+i = u+i+1 at eq; linear_combination eq
    · right; change u+i = v+i+1 at eq; linear_combination eq

def reverse (r : ShortRim J p) : ShortRim J p where
  corner := (Equiv.neg _).toEmbedding.trans r.corner
  step j := by change J.Adj (r.corner (-j)) (r.corner (-(j+1)))
               simpa [neg_add_rev,add_comm,add_assoc] using (r.step (-(j+1))).symm
  induced u v h := by
    rcases r.induced _ _ h with eq|eq
    · right; change -v = -u+1 at eq; linear_combination eq
    · left; change -u = -v+1 at eq; linear_combination eq

def atIndex (r : ShortRim J p) (long : 3 ≤ p) (i : ZMod p) : Wedge J :=
  ⟨r.corner i,r.corner (i+1),r.corner (i-1),r.step i,by simpa only [sub_add_cancel] using (r.step (i-1)).symm,
    r.corner.injective.ne (prev_ne_next long i).symm⟩

end ShortRim

namespace Wedge
def mirror (w : Wedge J) : Wedge J := ⟨w.a,w.c,w.b,w.ac,w.ab,w.ne.symm⟩
omit [Fintype V] in
@[simp] theorem mirror_mirror (w : Wedge J) : w.mirror.mirror = w := rfl

variable (reg : ∀ x, J.degree x = 3)

noncomputable def switch (w : Wedge J) : Wedge J :=
  let h := w.unique_third reg
  let d := h.exists.choose
  let spec := h.exists.choose_spec
  ⟨w.a,w.b,d,w.ab,spec.1,spec.2.1.symm⟩

theorem switch_ne (w : Wedge J) : (w.switch reg).c ≠ w.c :=
  (w.unique_third reg).exists.choose_spec.2.2

theorem switch_switch (w : Wedge J) : (w.switch reg).switch reg = w := by
  refine ext (x:=(w.switch reg).switch reg) (y:=w) rfl rfl ?_
  exact ((w.switch reg).unique_third reg).unique ((w.switch reg).unique_third reg).exists.choose_spec
    ⟨w.ac,w.ne.symm,(w.switch_ne reg).symm⟩

noncomputable def turn (w : Wedge J) : Wedge J := (w.switch reg).mirror

theorem turn_twice (w : Wedge J) : (w.turn reg).turn reg = (w.mirror).switch reg := by
  refine ext (x:=(w.turn reg).turn reg) (y:=w.mirror.switch reg) rfl ?_ ?_
  · exact ((w.turn reg).unique_third reg).unique ((w.turn reg).unique_third reg).exists.choose_spec
      ⟨w.ac,(w.switch_ne reg).symm,w.ne.symm⟩
  · exact ((w.mirror).unique_third reg).unique
      ⟨(w.switch reg).ac,w.switch_ne reg,(w.switch reg).ne.symm⟩ ((w.mirror).unique_third reg).exists.choose_spec

theorem turn_thrice (w : Wedge J) : (turn reg)^[3] w = w := by
  change (((w.turn reg).turn reg).turn reg) = w
  rw [turn_twice reg w]
  change ((w.mirror.switch reg).switch reg).mirror = w
  rw [switch_switch,mirror_mirror]

theorem turn_hits (w : Wedge J) {v : V} (av : J.Adj w.a v) : ∃ i : ℕ, ((turn reg)^[i] w).b = v := by
  by_cases vb : v=w.b
  · exact ⟨0,vb.symm⟩
  by_cases vc : v=w.c
  · exact ⟨2,by change ((w.turn reg).turn reg).b = _; rw [turn_twice]; exact vc.symm⟩
  exact ⟨1,(w.unique_third reg).unique (w.unique_third reg).exists.choose_spec ⟨av,vb,vc⟩⟩

end Wedge

structure CubicFaces (J : SimpleGraph V) (p : ℕ) where
  size : 3 ≤ p
  unique : ∀ w : Wedge J, ∃! r : ShortRim J p, r.Anchored w

namespace CubicFaces
variable (F : CubicFaces J p)

noncomputable def rim (w : Wedge J) : ShortRim J p := (F.unique w).exists.choose
omit [Fintype V] [NeZero p] in
theorem anchored (w : Wedge J) : (F.rim w).Anchored w := (F.unique w).exists.choose_spec

omit [Fintype V] [NeZero p] in
theorem at_zero (w : Wedge J) : (F.rim w).atIndex F.size 0 = w := by
  obtain ⟨ha,hb,hc⟩ := F.anchored w
  exact Wedge.ext ha (by simpa [ShortRim.atIndex] using hb) (by simpa [ShortRim.atIndex] using hc)

omit [Fintype V] [NeZero p] in
theorem rim_at (r : ShortRim J p) (i : ZMod p) : F.rim (r.atIndex F.size i) = r.shift i := by
  apply (F.unique _).unique (F.anchored _)
  change r.corner (0+i) = _ ∧ r.corner (1+i) = r.corner (i+1) ∧ r.corner (-1+i) = r.corner (i-1)
  simp [ShortRim.atIndex,add_comm,sub_eq_add_neg]

noncomputable def advance (w : Wedge J) : Wedge J := (F.rim w).atIndex F.size 1

omit [Fintype V] [NeZero p] in
theorem advance_at (r : ShortRim J p) (i : ZMod p) :
    F.advance (r.atIndex F.size i) = r.atIndex F.size (i+1) := by
  rw [advance,rim_at]
  apply Wedge.ext <;> dsimp [ShortRim.atIndex,ShortRim.shift] <;> congr 1 <;> ring

omit [Fintype V] [NeZero p] in
theorem advance_period (w : Wedge J) : (F.advance)^[p] w = w := by
  have go (n : ℕ) : (F.advance)^[n] w = (F.rim w).atIndex F.size n := by
    induction n with
    | zero => simpa only [Nat.cast_zero,Function.iterate_zero_apply] using (F.at_zero w).symm
    | succ n ih => rw [Function.iterate_succ_apply',ih,advance_at,Nat.cast_succ]
  simpa only [ZMod.natCast_self,F.at_zero] using go p

noncomputable def reverseEdge (w : Wedge J) : Wedge J := (F.advance w).mirror

omit [Fintype V] [NeZero p] in
theorem reverse_endpoints (w : Wedge J) : (F.reverseEdge w).a = w.b ∧ (F.reverseEdge w).b = w.a :=
  ⟨(F.anchored w).2.1,by change (F.rim w).corner (1-1)=_; rw [sub_self]; exact (F.anchored w).1⟩

omit [Fintype V] [NeZero p] in
theorem reverse_reverse (w : Wedge J) : F.reverseEdge (F.reverseEdge w) = w := by
  let r := F.rim w
  let back := (r.shift 1).reverse
  have state : F.rim (F.reverseEdge w) = back := by
    apply (F.unique _).unique (F.anchored _)
    change r.corner (-0+1) = r.corner 1 ∧ r.corner (-1+1) = r.corner (1-1) ∧ r.corner (-(-1)+1) = r.corner (1+1)
    simp
  have ends := F.reverse_endpoints (F.reverseEdge w)
  have prior := F.reverse_endpoints w
  refine Wedge.ext (ends.1.trans prior.2) (ends.2.trans prior.1) ?_
  change (F.rim (F.reverseEdge w)).corner (1+1) = w.c
  rw [state]
  change r.corner (-(1+1)+1) = _
  rw [show -(1+1:ZMod p)+1 = -1 by ring]
  exact (F.anchored w).2.2

omit [NeZero p] in
theorem reverse_switch (reg : ∀ v, J.degree v=3) (w : Wedge J) :
    F.reverseEdge (w.switch reg) = (F.reverseEdge w).switch reg := by
  let g := F.reverseEdge w
  let h := F.reverseEdge (w.switch reg)
  have ha : h.a = g.a := (F.reverse_endpoints _).1.trans (F.reverse_endpoints w).1.symm
  have hb : h.b = g.b := (F.reverse_endpoints _).2.trans (F.reverse_endpoints w).2.symm
  have hc : h.c ≠ g.c := by
    intro same
    have eq := congrArg F.reverseEdge (Wedge.ext ha hb same)
    have sameW : w.switch reg = w := (F.reverse_reverse _).symm.trans (eq.trans (F.reverse_reverse w))
    exact w.switch_ne reg (congrArg Wedge.c sameW)
  refine Wedge.ext ha hb ((g.unique_third reg).unique ?_ (g.unique_third reg).exists.choose_spec)
  exact ⟨ha ▸ h.ac,hb ▸ h.ne.symm,hc⟩

noncomputable def cross (reg : ∀ v, J.degree v=3) (w : Wedge J) := (F.reverseEdge w).switch reg

omit [NeZero p] in
theorem cross_cross (reg : ∀ v, J.degree v=3) (w : Wedge J) : F.cross reg (F.cross reg w) = w := by
  rw [cross,cross,reverse_switch,Wedge.switch_switch,reverse_reverse]

omit [NeZero p] in
theorem turn_cross (reg : ∀ v, J.degree v=3) (w : Wedge J) : (F.cross reg w).turn reg = F.advance w := by
  change (((F.advance w).mirror.switch reg).switch reg).mirror = _
  rw [Wedge.switch_switch,Wedge.mirror_mirror]

omit [NeZero p] in
noncomputable def flags (reg : ∀ v, J.degree v=3) (seed : Wedge J) : FlagMap.VertexFlags J 3 p where
  Flag := Wedge J
  step b := if b then F.cross reg else Wedge.turn reg
  rel := by
    refine ⟨Wedge.turn_thrice reg,F.cross_cross reg,?_⟩
    have left : (Wedge.turn reg ∘ F.cross reg) = F.advance := funext (F.turn_cross reg)
    intro b w
    cases b with
    | true => change (Wedge.turn reg ∘ F.cross reg)^[p] w = _; rw [left,F.advance_period]
    | false =>
      change (F.cross reg ∘ Wedge.turn reg)^[p] w = w
      have conj : Function.Semiconj (F.cross reg) (Wedge.turn reg ∘ F.cross reg) (F.cross reg ∘ Wedge.turn reg) := by
        intro x; rfl
      have eq := (conj.iterate_right p) (F.cross reg w)
      rw [left,F.advance_period,F.cross_cross] at eq
      exact eq.symm
  vertex := Wedge.a
  turn_vertex _ := rfl
  adjacent w := by change J.Adj w.a (F.reverseEdge w).a; rw [(F.reverse_endpoints w).1]; exact w.ab
  neighbors w _ h := by
    obtain ⟨i,hi⟩ := w.turn_hits reg h
    exact ⟨i,(F.reverse_endpoints _).1.trans hi⟩
  seed := seed

end CubicFaces
end PlanarWL.Article
