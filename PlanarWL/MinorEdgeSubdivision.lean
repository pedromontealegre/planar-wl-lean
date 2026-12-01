import PlanarWL.FaryWoodInduction

/-! Subdivisión estelar de una arista en una triangulación. Al dividir las
dos caras incidentes se conservan los enlaces y las circulaciones del mapa. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {T : TriangleFaces G}

/-- Las dos caras a ambos lados de la arista orientada de a a b. -/
structure EdgePatch (T : TriangleFaces G) where
  a : V
  b : V
  l : V
  r : V
  left : T.Face a b l
  right : T.Face b a r
  different : l ≠ r

namespace EdgePatch

variable (D : EdgePatch T)

theorem distinct : D.a ≠ D.b ∧ D.a ≠ D.l ∧ D.a ≠ D.r ∧ D.b ≠ D.l ∧ D.b ≠ D.r ∧ D.l ≠ D.r :=
  ⟨(T.distinct D.left).1,(T.distinct D.left).2.2.symm,(T.distinct D.right).2.1,
    (T.distinct D.left).2.1,(T.distinct D.right).2.2.symm,D.different⟩

def cut (i j : V) : Prop := (i=D.a ∧ j=D.b) ∨ (i=D.b ∧ j=D.a)

def onRim (i : V) : Prop := i=D.a ∨ i=D.b ∨ i=D.l ∨ i=D.r

def rim (i j : V) : Prop :=
  (i=D.b ∧ j=D.l) ∨ (i=D.l ∧ j=D.a) ∨ (i=D.a ∧ j=D.r) ∨ (i=D.r ∧ j=D.b)

def survives (i j k : V) : Prop := ¬D.cut i j ∧ ¬D.cut j k ∧ ¬D.cut k i

def graph : SimpleGraph (Option V) where
  Adj
    | some i,some j => G.Adj i j ∧ ¬D.cut i j
    | none,some i | some i,none => D.onRim i
    | none,none => False
  symm := by
    rintro (_|i) (_|j) h <;> try exact h
    exact ⟨h.1.symm,fun e => h.2 (e.elim (fun z => Or.inr ⟨z.2,z.1⟩) fun z => Or.inl ⟨z.2,z.1⟩)⟩
  loopless := by rintro (_|i) h; exact h; exact h.1.ne rfl

def face : Option V → Option V → Option V → Prop
  | some i,some j,some k => T.Face i j k ∧ D.survives i j k
  | none,some i,some j | some j,none,some i | some i,some j,none => D.rim i j
  | _,_,_ => False

private theorem rim_data {i j} (h : D.rim i j) :
    G.Adj i j ∧ ¬D.cut i j ∧ D.onRim i ∧ D.onRim j := by
  obtain ⟨ab,al,ar,bl,br,lr⟩ := D.distinct
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp_all [cut,onRim,Ne.symm] <;> first | exact T.side (T.cycle D.left) |
      exact T.side (T.cycle (T.cycle D.left)) | exact T.side (T.cycle D.right) | exact T.side (T.cycle (T.cycle D.right))

private theorem rim_next {i} (hi : D.onRim i) : ∃! j, D.rim i j := by
  obtain ⟨ab,al,ar,bl,br,lr⟩ := D.distinct
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨D.r,by simp [rim],fun j h => by simpa [rim,ab,al,ar] using h⟩
  · exact ⟨D.l,by simp [rim],fun j h => by simpa [rim,ab.symm,bl,br] using h⟩
  · exact ⟨D.a,by simp [rim],fun j h => by simpa [rim,al.symm,bl.symm,lr] using h⟩
  · exact ⟨D.b,by simp [rim],fun j h => by simpa [rim,ar.symm,br.symm,lr.symm] using h⟩

private theorem rim_prev {i} (hi : D.onRim i) : ∃! j, D.rim j i := by
  obtain ⟨ab,al,ar,bl,br,lr⟩ := D.distinct
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨D.l,by simp [rim],fun j h => by simpa [rim,ab,al,ar] using h⟩
  · exact ⟨D.r,by simp [rim],fun j h => by simpa [rim,ab.symm,bl,br] using h⟩
  · exact ⟨D.b,by simp [rim],fun j h => by simpa [rim,al.symm,bl.symm,lr] using h⟩
  · exact ⟨D.a,by simp [rim],fun j h => by simpa [rim,ar.symm,br.symm,lr.symm] using h⟩

private theorem removed_cases {i j k} (f : T.Face i j k) (h : ¬ D.survives i j k) :
    (i=D.a ∧ j=D.b ∧ k=D.l) ∨ (i=D.b ∧ j=D.l ∧ k=D.a) ∨ (i=D.l ∧ j=D.a ∧ k=D.b) ∨
    (i=D.b ∧ j=D.a ∧ k=D.r) ∨ (i=D.a ∧ j=D.r ∧ k=D.b) ∨ (i=D.r ∧ j=D.b ∧ k=D.a) := by
  have cuts : D.cut i j ∨ D.cut j k ∨ D.cut k i := by
    by_cases one : D.cut i j
    · exact Or.inl one
    by_cases two : D.cut j k
    · exact Or.inr (Or.inl two)
    exact Or.inr (Or.inr (by_contra fun three => h ⟨one,two,three⟩))
  rcases cuts with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    first | simp [T.unique f D.left] | simp [T.unique f D.right] |
      simp [T.unique (T.cycle f) D.left] | simp [T.unique (T.cycle f) D.right] |
      simp [T.unique (T.cycle (T.cycle f)) D.left] | simp [T.unique (T.cycle (T.cycle f)) D.right]

private theorem rim_removed {i j k} (f : T.Face i j k) (rim : D.rim i j) : ¬D.survives i j k := by
  rcases rim with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [T.unique f (T.cycle D.left),survives,cut]
  · simp [T.unique f (T.cycle (T.cycle D.left)),survives,cut]
  · simp [T.unique f (T.cycle D.right),survives,cut]
  · simp [T.unique f (T.cycle (T.cycle D.right)),survives,cut]

def faces : TriangleFaces D.graph where
  Face := D.face
  side := by
    rintro (_|i) (_|j) (_|k) h <;> first
      | exact False.elim h
      | exact ⟨T.side h.1,h.2.1⟩
      | exact (D.rim_data h).2.2.1
      | exact (D.rim_data h).2.2.2
      | exact ⟨(D.rim_data h).1,(D.rim_data h).2.1⟩
  cycle := by
    rintro (_|i) (_|j) (_|k) h <;> first | exact h | exact ⟨T.cycle h.1,h.2.2.1,h.2.2.2,h.2.1⟩
  incident := by
    rintro (_|i) (_|j) edge
    · exact edge.elim
    · obtain ⟨k,ok,uniq⟩ := D.rim_next (show D.onRim j from edge)
      exact ⟨some k,ok,by rintro (_|t) h; exact h.elim; exact congrArg some (uniq _ h)⟩
    · obtain ⟨k,ok,uniq⟩ := D.rim_prev (show D.onRim i from edge)
      exact ⟨some k,ok,by rintro (_|t) h; exact h.elim; exact congrArg some (uniq _ h)⟩
    · obtain ⟨k,f,uniq⟩ := T.incident (show G.Adj i j from edge.1)
      by_cases keep : D.survives i j k
      · exact ⟨some k,⟨f,keep⟩,by rintro (_|t) h; exact (D.rim_removed f h keep).elim; exact congrArg some (uniq _ h.1)⟩
      have r : D.rim i j := by
        have nc : ¬D.cut i j := edge.2
        rcases D.removed_cases f keep with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> simp_all [cut,rim]
      exact ⟨none,r,by rintro (_|t) h; rfl; exact (D.rim_removed h.1 r h.2).elim⟩

theorem connected (conn : G.Preconnected) : D.graph.Preconnected := by
  have along {i j : V} (adj : G.Adj i j) : D.graph.Reachable (some i) (some j) := by
    by_cases h : D.cut i j
    · have ends : D.onRim i ∧ D.onRim j := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [onRim]
      exact (SimpleGraph.Adj.reachable (show D.graph.Adj (some i) none from ends.1)).trans
        (SimpleGraph.Adj.reachable (show D.graph.Adj none (some j) from ends.2))
    · exact SimpleGraph.Adj.reachable (show D.graph.Adj (some i) (some j) from ⟨adj,h⟩)
  have reach (i j : V) : D.graph.Reachable (some i) (some j) := by
    have path := (G.reachable_iff_reflTransGen _ _).mp (conn i j)
    induction path with
    | refl => exact .refl _
    | tail _ adj ih => exact ih.trans (along adj)
  have root : D.graph.Adj none (some D.a) := Or.inl rfl
  rintro (_|i) (_|j)
  · exact .refl _
  · exact root.reachable.trans (reach _ _)
  · exact (reach _ _).trans root.symm.reachable
  · exact reach _ _

theorem connectedLinks (links : T.ConnectedLinks) : D.faces.ConnectedLinks := by
  intro s f step
  obtain ⟨ab,al,ar,bl,br,lr⟩ := D.distinct
  cases s with
  | none =>
    have same {i j : V} (r : D.rim i j) : f (some i) = f (some j) := step _ _ r
    have bl' := same (i:=D.b) (j:=D.l) (by simp [rim])
    have la' := same (i:=D.l) (j:=D.a) (by simp [rim])
    have ar' := same (i:=D.a) (j:=D.r) (by simp [rim])
    have val {i : V} (inside : D.onRim i) : f (some i) = f (some D.a) := by
      rcases inside with rfl|rfl|rfl|rfl <;> omega
    rintro (_|i) (_|j) hi hj <;> first | exact False.elim hi | exact False.elim hj | exact (val hi).trans (val hj).symm
  | some s =>
    let lift (v : V) := if D.cut s v then f none else f (some v)
    have outgoing {x : V} (h : D.rim s x) : f (some x) = f none := step _ _ h
    have incoming {x : V} (h : D.rim x s) : f none = f (some x) := step _ _ h
    have across (i j : V) (face : T.Face s i j) : lift i = lift j := by
      by_cases keep : D.survives s i j
      · have sj : ¬D.cut s j := fun h => keep.2.2 (h.elim (fun z => Or.inr ⟨z.2,z.1⟩) fun z => Or.inl ⟨z.2,z.1⟩)
        simpa only [lift,if_neg keep.1,if_neg sj] using step (some i) (some j) (show D.faces.Face (some s) (some i) (some j) from ⟨face,keep⟩)
      rcases D.removed_cases face keep with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;>
        simp [lift,cut,ab,ab.symm,al,al.symm,ar,ar.symm,bl,bl.symm,br,br.symm,lr,lr.symm]
      · exact incoming (x:=D.l) (by simp [rim])
      · exact outgoing (x:=D.l) (by simp [rim])
      · exact (outgoing (x:=D.a) (by simp [rim])).trans (incoming (x:=D.b) (by simp [rim]))
      · exact incoming (x:=D.r) (by simp [rim])
      · exact outgoing (x:=D.r) (by simp [rim])
      · exact (outgoing (x:=D.b) (by simp [rim])).trans (incoming (x:=D.a) (by simp [rim]))
    have represent (v : Option V) (sv : D.graph.Adj (some s) v) : ∃ i, G.Adj s i ∧ f v = lift i := by
      cases v with
      | some i => exact ⟨i,sv.1,by simp [lift,sv.2]⟩
      | none =>
        rcases (show D.onRim s from sv) with rfl|rfl|rfl|rfl
        · exact ⟨D.b,T.side D.left,by simp [lift,cut]⟩
        · exact ⟨D.a,T.side D.right,by simp [lift,cut]⟩
        · exact ⟨D.b,(T.side (T.cycle D.left)).symm,by simpa [lift,cut,al.symm,bl.symm] using incoming (x:=D.b) (by simp [rim])⟩
        · exact ⟨D.a,(T.side (T.cycle D.right)).symm,by simpa [lift,cut,ar.symm,br.symm] using incoming (x:=D.a) (by simp [rim])⟩
    intro i j si sj
    obtain ⟨x,sx,hx⟩ := represent i si
    obtain ⟨y,sy,hy⟩ := represent j sj
    exact hx.trans ((links s lift across x y sx sy).trans hy.symm)

end EdgePatch
end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
