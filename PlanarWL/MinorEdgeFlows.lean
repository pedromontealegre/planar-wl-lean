import PlanarWL.MinorEdgeSubdivision

/-! En la subdivisión estelar, se proyecta una circulación identificando el
centro con uno de los extremos. Los saltos en los cuatro radios recuperan
los potenciales de las cuatro caras nuevas. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces.EdgePatch

open Set
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : TriangleFaces G} (D : EdgePatch T)

theorem spherical (sphere : T.Spherical) : D.faces.Spherical := by
  classical
  intro f flow
  obtain ⟨ab,al,ar,bl,br,lr⟩ := D.distinct
  let out (i : V) := f none (some i)
  have inwards (i : V) : f (some i) none = -out i := flow.skew _ _
  have diagonal (x : Option V) : f x x = 0 := by have := flow.skew x x; omega
  have away (i : V) (h : ¬D.onRim i) : out i = 0 := flow.supported _ _ h
  have bound (i : V) (ne : i ≠ D.a) (ri : D.onRim i) : G.Adj D.a i := by
    rcases ri with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact T.side D.left
    · exact (T.side (T.cycle (T.cycle D.left))).symm
    · exact T.side (T.cycle D.right)
  let g (i j : V) := f (some i) (some j) + (if i=D.a then out j else 0) -
    (if j=D.a then out i else 0)
  have center : ∑ j, out j = 0 := by simpa [Fintype.sum_option,diagonal,out] using flow.closed none
  have balance (i : V) : ∑ j, f (some i) (some j) = out i := by
    have h := flow.closed (some i)
    rw [Fintype.sum_option,inwards] at h
    omega
  have push : Circulation G g := by
    constructor
    · intro i j
      dsimp only [g]
      have := flow.skew (some i) (some j)
      omega
    · intro i j miss
      have zero := flow.supported (some i) (some j) (fun h => miss h.1)
      by_cases ia : i=D.a <;> by_cases ja : j=D.a
      · simp [g,ia,ja,diagonal]
      · subst i
        have z := away j (fun h => miss (bound j ja h))
        simp [g,ja,zero,z]
      · subst j
        have z := away i (fun h => miss (bound i ia h).symm)
        simp [g,ia,zero,z]
      · simp [g,ia,ja,zero]
    · intro i
      simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,balance]
      by_cases ia : i = D.a <;> simp [ia,center]
  obtain ⟨w,around,jump⟩ := sphere g push
  let old (i j : V) := w i j + (if i=D.l ∧ j=D.a then out D.l else 0) -
    (if i=D.a ∧ j=D.r then out D.r else 0)
  let fromCenter (i : V) := if i=D.b then w D.a D.b else if i=D.l then w D.a D.b + out D.l
    else if i=D.a then w D.b D.a - out D.r else w D.b D.a
  let toCenter (i : V) := if i=D.b then w D.b D.a else if i=D.l then w D.a D.b
    else if i=D.a then w D.a D.b + out D.l else w D.b D.a - out D.r
  let potential : Option V → Option V → ℤ
    | none,none => 0
    | none,some i => fromCenter i
    | some i,none => toCenter i
    | some i,some j => old i j
  have l1 := around _ _ _ D.left
  have l2 := around _ _ _ (T.cycle D.left)
  have r1 := around _ _ _ D.right
  have r2 := around _ _ _ (T.cycle D.right)
  have rimValues {i j : V} (rim : D.rim i j) :
      fromCenter i = old i j ∧ old i j = toCenter j := by
    rcases rim with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [fromCenter,toCenter,old,ab,ab.symm,al,al.symm,ar,ar.symm,bl,bl.symm,br,br.symm,lr,lr.symm] <;> omega
  have unchanged {i j k : V} (fijk : T.Face i j k) (keep : D.survives i j k) : old i j = w i j := by
    have one : ¬(i=D.l ∧ j=D.a) := by
      rintro ⟨rfl,rfl⟩
      have eq := T.unique fijk (T.cycle (T.cycle D.left))
      exact keep.2.1 (Or.inl ⟨rfl,eq⟩)
    have two : ¬(i=D.a ∧ j=D.r) := by
      rintro ⟨rfl,rfl⟩
      have eq := T.unique fijk (T.cycle D.right)
      exact keep.2.2 (Or.inr ⟨eq,rfl⟩)
    simp only [old,if_neg one,if_neg two,add_zero,sub_zero]
  have splitSum : out D.a + out D.b + out D.l + out D.r = 0 := by
    let S : Finset V := {D.a,D.b,D.l,D.r}
    have total : ∑ x ∈ S, out x = ∑ x, out x :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => away i (by simpa [onRim,S] using hi))
    simp [S,ab,al,ar,bl,br,lr,center] at total
    omega
  have noCut : f (some D.a) (some D.b) = 0 :=
    flow.supported _ _ (fun h => h.2 (Or.inl ⟨rfl,rfl⟩))
  have base : w D.a D.b - w D.b D.a = out D.b := by
    simpa [g,noCut,ab.symm] using jump _ _ (T.side D.left)
  have radial {i : V} (rim : D.onRim i) : fromCenter i - toCenter i = out i := by
    rcases rim with rfl|rfl|rfl|rfl <;>
      simp [fromCenter,toCenter,ab,ab.symm,al,al.symm,ar,ar.symm,bl,bl.symm,br,br.symm,lr,lr.symm] <;> omega
  have fromA {j : V} (aj : D.graph.Adj (some D.a) (some j)) :
      old D.a j - old j D.a = f (some D.a) (some j) := by
    have ja := aj.1.ne.symm
    have jb : j ≠ D.b := fun eq => aj.2 (Or.inl ⟨rfl,eq⟩)
    have eq := jump _ _ aj.1
    by_cases jl : j=D.l
    · subst j
      simp [old,g,al,al.symm,ar,ar.symm,lr,lr.symm] at eq ⊢
      omega
    by_cases jr : j=D.r
    · subst j
      simp [old,g,al,al.symm,ar,ar.symm,lr,lr.symm] at eq ⊢
      omega
    have zero := away j (by simp [onRim,ja,jb,jl,jr])
    simp [old,g,ja,jl,jr,al,ar,zero] at eq ⊢
    omega
  refine ⟨potential,?_,?_⟩
  · rintro (_|i) (_|j) (_|k) h <;> first
    | exact False.elim h
    | exact (rimValues h).1
    | exact (rimValues h).2
    | exact ((rimValues h).1.trans (rimValues h).2).symm
    | exact (unchanged h.1 h.2).trans ((around _ _ _ h.1).trans (unchanged (T.cycle h.1) ⟨h.2.2.1,h.2.2.2,h.2.1⟩).symm)
  · rintro (_|i) (_|j) edge
    · exact edge.elim
    · exact radial edge
    · have h := radial (i:=i) edge
      change toCenter i - fromCenter i = _
      rw [inwards]; omega
    · change old i j - old j i = _
      by_cases ia : i=D.a
      · exact ia ▸ fromA (ia ▸ edge)
      by_cases ja : j=D.a
      · subst j
        have h := fromA edge.symm
        have sk := flow.skew (some i) (some D.a)
        omega
      have h := jump _ _ edge.1
      simpa [old,g,ia,ja] using h

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces.EdgePatch
