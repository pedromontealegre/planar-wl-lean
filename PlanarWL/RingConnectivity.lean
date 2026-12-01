import PlanarWL.RingEmbedding

/-! El esqueleto del anillo es 2-conexo antes de aplicar el teorema
de las fronteras faciales de un grafo plano. -/

namespace PlanarWL.Article

open scoped Classical
variable {n : ℕ}

theorem ring_delete_one (size : 3 ≤ n)
    (D : Finset (Fin n ⊕ ((SimpleGraph.cycleGraph n).edgeSet × Fin 2))) (small : D.card ≤ 1) :
    ((subdivision (SimpleGraph.cycleGraph n) 2).induce {v | v ∉ D}).Preconnected := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let J := subdivision (SimpleGraph.cycleGraph n) 2
  let H := J.induce {v | v ∉ D}
  let f := (ZMod.finEquiv n).symm
  let removed := D.toLeft.map f.symm.toEmbedding
  have gone (i : ZMod n) : i ∈ removed ↔ Sum.inl (f i) ∈ D := by simp [removed]
  have card : removed.card ≤ 1 := by simpa [removed] using (Finset.card_toLeft_le (u := D)).trans small
  let R := (Tutte.polygonGraph n).induce {i | i ∉ removed}
  let corner (i : {j // j ∉ removed}) : {v // v ∉ D} := ⟨.inl (f i),i.property ∘ (gone i).mpr⟩
  have next (i : ZMod n) : (Tutte.polygonGraph n).Adj i (i+1) :=
    ⟨fun h => ((cycle_neighbors_mod size i (i+1)).mpr (Or.inr rfl)).ne ((congrArg f h).symm),Or.inl rfl⟩
  have step (i j : {k // k ∉ removed}) (eq : j.val=i.val+1) : H.Reachable (corner i) (corner j) := by
    have existsMid : ∃ b : Bool, Sum.inr (ringLane size (i.val,b)) ∉ D := by
      by_cases hf : Sum.inr (ringLane size (i.val,false)) ∈ D
      · refine ⟨true,fun ht => ?_⟩
        have same := Finset.card_le_one.mp small _ hf _ ht
        exact Bool.noConfusion (congrArg Prod.snd ((ringLane size).injective (Sum.inr.inj same)))
      · exact ⟨false,hf⟩
    obtain ⟨b,live⟩ := existsMid
    let u : {v // v ∉ D} := ⟨.inr (ringLane size (i.val,b)),live⟩
    have left : H.Adj (corner i) u := by
      change f i.val ∈ (ringLane size (i.val,b)).1.val
      rw [ringLane_ends]
      exact Sym2.mem_mk_left ..
    have right : H.Adj u (corner j) := by
      change f j.val ∈ (ringLane size (i.val,b)).1.val
      rw [ringLane_ends,eq]
      exact Sym2.mem_mk_right ..
    exact left.reachable.trans right.reachable
  have linked (i j : {k // k ∉ removed}) : H.Reachable (corner i) (corner j) := by
    have path := Tutte.cycle_delete_one size (Tutte.polygonGraph n) next removed card i j
    have lift {u v : {k // k ∉ removed}} (w : R.Walk u v) : H.Reachable (corner u) (corner v) := by
      induction w with
      | nil => exact .refl _
      | @cons a b _ edge _ ih =>
        have adj : (Tutte.polygonGraph n).Adj a.val b.val := edge
        rcases adj.2 with h|h
        · exact (step a b h).trans ih
        · exact (step b a h).symm.trans ih
    exact lift path.some
  have reaches (v : {w // w ∉ D}) : ∃ i, H.Reachable v (corner i) := by
    obtain ⟨a|e,live⟩ := v
    · let i := f.symm a
      have keep : i ∉ removed := fun h => live (by simpa [i] using (gone i).mp h)
      refine ⟨⟨i,keep⟩,?_⟩
      have eq : corner ⟨i,keep⟩ = ⟨.inl a,live⟩ := Subtype.ext (congrArg Sum.inl (f.apply_symm_apply a))
      rw [eq]
    · obtain ⟨⟨i,s⟩,rfl⟩ := (ringLane size).surjective e
      let w : {v // v ∉ D} := ⟨.inr (ringLane size (i,s)),live⟩
      have endp (j : ZMod n) (h : j=i ∨ j=i+1) (keep : j ∉ removed) : H.Adj w (corner ⟨j,keep⟩) := by
        change f j ∈ (ringLane size (i,s)).1.val
        rw [ringLane_ends,Sym2.mem_iff]
        exact h.imp (congrArg f) (congrArg f)
      by_cases keep : i ∉ removed
      · exact ⟨⟨i,keep⟩,(endp _ (Or.inl rfl) keep).reachable⟩
      · have other : i+1 ∉ removed := fun h => (next i).1 (Finset.card_le_one.mp card _ (not_not.mp keep) _ h)
        exact ⟨⟨i+1,other⟩,(endp _ (Or.inr rfl) other).reachable⟩
  intro u v
  obtain ⟨i,ui⟩ := reaches u
  obtain ⟨j,vj⟩ := reaches v
  exact ui.trans ((linked i j).trans vj.symm)

end PlanarWL.Article
