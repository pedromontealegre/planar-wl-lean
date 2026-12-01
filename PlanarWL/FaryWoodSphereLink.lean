import PlanarWL.FaryWoodCirculations
import PlanarWL.FaryWoodVertexLinks
import PlanarWL.FaryWoodLink

/-! Separación de las cuerdas en un enlace de la triangulación. Una
circulación de valor uno en un triángulo tiene un potencial constante
en las caras a cada lado. Dos cuerdas de extremos alternados obligarían
al potencial a tomar el mismo valor a ambos lados. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def atom (a b i j : V) : ℤ := if i=a then if j=b then 1 else 0 else 0

private def chain (a b c i j : V) : ℤ :=
  atom a b i j + atom b c i j + atom c a i j -
    (atom a b j i + atom b c j i + atom c a j i)

private theorem triangle_flow {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    Circulation G (chain a b c) := by
  classical
  refine ⟨fun _ _ => by unfold chain; ring,?_,?_⟩
  · intro i j no
    have zero {x y : V} (edge : G.Adj x y) : atom x y i j=0 := by
      by_cases ix : i=x
      · have jy : j≠y := fun h => no (ix ▸ h ▸ edge)
        simp [atom,ix,jy]
      · simp [atom,ix]
    have back {x y : V} (edge : G.Adj x y) : atom x y j i=0 := by
      by_cases jx : j=x
      · have iy : i≠y := fun h => no (h ▸ jx ▸ edge.symm)
        simp [atom,jx,iy]
      · simp [atom,jx]
    simp only [chain,zero ab,zero bc,zero ca,back ab,back bc,back ca]; decide
  · intro i
    have out (x y : V) : (∑ j, atom x y i j) = if i=x then 1 else 0 := by by_cases h : i=x <;> simp [atom,h]
    have into (x y : V) : (∑ j, atom x y j i) = if i=y then 1 else 0 := by simp [atom]
    simp only [chain,Finset.sum_sub_distrib,Finset.sum_add_distrib,out,into]; ring

/-- El borde de una cara es la diferencia del indicador de esa cara
en los dos lados de cada arista. -/
theorem face_boundary_potential (T : TriangleFaces G) {s a b : V} (f : T.Face s a b) :
    ∃ w : V → V → ℤ, (∀ i j k, T.Face i j k → w i j=w j k) ∧
      Circulation G (fun x y => w x y-w y x) ∧
      (∀ y, w s y-w y s=(if y=a then 1 else 0)-(if y=b then 1 else 0)) ∧
      ∀ x, x≠s → x≠a → x≠b → ∀ y, w x y-w y x=0 := by
  classical
  let w (i j : V) := atom s a i j+atom a b i j+atom b s i j
  obtain ⟨sa,ab,bs⟩ := T.distinct f
  have atSide (i j : V) : w i j = if (i=s ∧ j=a) ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=s) then 1 else 0 := by
    by_cases u : i=s
    · subst i; simp [w,atom,sa,bs.symm]
    by_cases v : i=a
    · subst i; simp [w,atom,u,ab]
    by_cases t : i=b <;> simp [w,atom,u,v,t,bs,ab.symm]
  have next {i j k : V} (h : T.Face i j k) (mem : (i=s ∧ j=a) ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=s)) :
      (j=s ∧ k=a) ∨ (j=a ∧ k=b) ∨ (j=b ∧ k=s) := by
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,T.unique h f⟩)
    · exact Or.inr (Or.inr ⟨rfl,T.unique h (T.cycle f)⟩)
    · exact Or.inl ⟨rfl,T.unique h (T.cycle (T.cycle f))⟩
  refine ⟨w,?_,triangle_flow (T.side f) (T.side (T.cycle f)) (T.side (T.cycle (T.cycle f))),?_,?_⟩
  · intro i j k h
    rw [atSide,atSide]
    exact if_congr ⟨next h,fun v => next (T.cycle (T.cycle h)) (next (T.cycle h) v)⟩ rfl rfl
  · intro y; simp [w,atom,sa,bs,bs.symm,sa.symm]
  · intro x hs ha hb y; simp [w,atom,hs,ha,hb]

/-- Las cuerdas en el orden de caras alrededor de un vértice no alternan. -/
theorem nonalternating_link (T : TriangleFaces G) (links : T.ConnectedLinks) (sphere : T.Spherical)
    {n : ℕ} [NeZero n] (s : V) (l : ZMod n ↪ V) (rim : ∀ i, T.Face s (l i) (l (i+1))) :
    Nonalternating (G.comap l) := by
  classical
  intro a b c d ab bc cd ac bd
  have ray (i) := T.side (rim i)
  have ne {i j : ZMod n} (h : i.val < j.val) : l i ≠ l j :=
    l.injective.ne (fun eq => h.ne (congrArg ZMod.val eq))
  have cs := (ray c).symm
  let f := chain s (l a) (l c)
  obtain ⟨w,around,jump⟩ := sphere f (triangle_flow (ray a) ac cs)
  have off {x : V} (xs : x≠s) (xa : x≠l a) (xc : x≠l c) (y : V) : f x y=0 := by
    simp [f,chain,atom,xs,xa,xc]
  have equal {x : V} (xs : x≠s) (xa : x≠l a) (xc : x≠l c) {i j : V}
      (xi : G.Adj x i) (xj : G.Adj x j) : w x i=w x j := by
    apply links x (w x) _ i j xi xj
    intro z t face
    have e := (T.side (T.cycle (T.cycle face))).symm
    have h := jump x t e
    rw [off xs xa xc t] at h
    exact (around _ _ _ face).trans ((around _ _ _ (T.cycle face)).trans (by omega))
  have same {x : V} (xs : x≠s) (xa : x≠l a) (xc : x≠l c) {y : V}
      (xy : G.Adj x y) : w x y=w y x := by
    have h := jump x y xy
    rw [off xs xa xc y] at h; omega
  have bs := (ray b).ne.symm
  have ds := (ray d).ne.symm
  have ba := (ne ab).symm
  have da := (ne ((ab.trans bc).trans cd)).symm
  have across : w s (l b) = w s (l d) := calc
    _ = w (l b) s := (same bs ba (ne bc) (ray b).symm).symm
    _ = w (l b) (l d) := equal bs ba (ne bc) (ray b).symm bd
    _ = w (l d) (l b) := same bs ba (ne bc) bd
    _ = w (l d) s := equal ds da (ne cd).symm bd.symm (ray d).symm
    _ = _ := same ds da (ne cd).symm (ray d).symm
  have coeff (j : ZMod n) : f s (l j) = (if j=a then 1 else 0)-(if j=c then 1 else 0) := by
    simp [f,chain,atom,(ray a).ne,(ray c).ne,(ray j).ne.symm,l.injective.eq_iff]
  have step (i : ZMod n) : w s (l (i+1))-w s (l i) = f s (l (i+1)) := by
    have e := jump _ _ (ray (i+1))
    have h := (around _ _ _ (rim i)).trans (around _ _ _ (T.cycle (rim i)))
    omega
  have interval (m : ℕ) (lo : b.val ≤ m) (hi : m ≤ d.val) :
      w s (l (m : ZMod n)) = w s (l b) - (if c.val ≤ m then 1 else 0) := by
    induction m,lo using Nat.le_induction with
    | base => simp [not_le.mpr bc]
    | succ m lo ih =>
      have prev := ih (by omega)
      have rise := step (m : ZMod n)
      rw [coeff,←Nat.cast_succ] at rise
      have val : ((m+1 : ℕ) : ZMod n).val=m+1 := ZMod.val_natCast_of_lt (lt_of_le_of_lt hi (ZMod.val_lt d))
      have na : ((m+1 : ℕ) : ZMod n)≠a := fun eq => by have h := congrArg ZMod.val eq; rw [val] at h; omega
      have iffC : ((m+1 : ℕ) : ZMod n)=c ↔ m+1=c.val := by
        constructor
        · intro eq; exact val.symm.trans (congrArg ZMod.val eq)
        · intro eq; exact ZMod.val_injective n (val.trans eq)
      simp only [if_neg na,iffC] at rise
      simp only [Nat.succ_eq_add_one] at rise ⊢
      split_ifs at prev rise ⊢ <;> omega
  have endValue := interval d.val (bc.le.trans cd.le) le_rfl
  simp only [ZMod.natCast_zmod_val,if_pos cd.le] at endValue
  omega

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
