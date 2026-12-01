import PlanarWL.OneColorRectification
import PlanarWL.OneColorCubicCuts

/-! La contracción hacia los triángulos proporciona un dibujo planar del
grafo cúbico. Los cortes de aristas preservan la 3-conexión necesaria
para sus contornos faciales. -/

namespace PlanarWL.Article.UniqueTriangles
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V} (d : UniqueTriangles J)
include d

set_option maxHeartbeats 600000 in
theorem root_planar (pl : Planar J) : Planar (rootGraph J) := by
  classical
  have left (t : TriangleOf J) : 3 ≤ Fintype.card {x : V // x ∈ t.val} := by rw [Fintype.card_coe,t.property.card_eq]
  have card {A : Type} (i j : Fintype A) : @Fintype.card A i = @Fintype.card A j := congrArg (@Fintype.card A) (Subsingleton.elim _ _)
  obtain ⟨rep,hit⟩ := distinct_incident (fun (t : TriangleOf J) (x : V) => x ∈ t.val) 3 (by decide)
    (fun t => (left t).trans_eq (card _ _)) (fun x => (card _ _).trans_le ((d.count_at x).trans_le (by decide)))
  let own (x : V) := if h : ∃ t, rep t=x then h.choose else d.first x
  have at_rep (t : TriangleOf J) : own (rep t)=t := by
    have h : ∃ u, rep u=rep t := ⟨t,rfl⟩
    exact (dif_pos h).trans (rep.injective h.choose_spec)
  have inside (x : V) : x ∈ (own x).val := by
    by_cases h : ∃ t, rep t=x
    · rw [show own x=h.choose from dif_pos h]
      exact Eq.mp (congrArg (fun z => z ∈ h.choose.val) h.choose_spec) (hit h.choose)
    · rw [show own x=d.first x from dif_neg h]; exact ((d.ends x).2 _).mpr (Or.inl rfl)
  apply planarMinorClosure _ J pl
  refine ⟨fun t => {x | own x=t},?_,?_,?_⟩
  · intro t
    let r : {x // own x=t} := ⟨rep t,at_rep t⟩
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨r,fun x => by
      by_cases h : r.val=x.val
      · exact (show r=x from Subtype.ext h) ▸ .refl _
      · exact (show (J.induce {z | own z=t}).Adj r x from t.property.isClique (hit t) (by simpa only [show own x.val=t from x.property] using inside x.val) h).reachable⟩
  · intro t u ne
    exact Set.disjoint_left.mpr (fun _ ht hu => ne (ht.symm.trans hu))
  · rintro t u ⟨ne,x,xt,xu⟩
    have options : own x=t ∨ own x=u := by
      rcases ((d.ends x).2 _).mp (inside x) with h|h <;>
        rcases ((d.ends x).2 t).mp xt with k|k <;> rcases ((d.ends x).2 u).mp xu with l|l <;>
        first | exact Or.inl (h.trans k.symm) | exact Or.inr (h.trans l.symm) | exact (ne (k.trans l.symm)).elim
    rcases options with h|h
    · refine ⟨x,h,rep u,at_rep u,u.property.isClique xu (hit u) (fun eq => ne ?_)⟩
      exact h.symm.trans ((congrArg own eq).trans (at_rep u))
    · refine ⟨rep t,at_rep t,x,h,t.property.isClique (hit t) xt (fun eq => ne ?_)⟩
      exact (at_rep t).symm.trans ((congrArg own eq).trans h)

theorem root_three (three : ThreeConnected J) : ThreeConnected (rootGraph J) := by
  have pos : 0 < Fintype.card V := by have := three.1; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  exact CubicCut.three_of_cuts ⟨d.first v⟩ d.root_degree (CubicCut.cuts_of_line d.lineIso.symm three d.root_degree)

theorem root_connected (three : ThreeConnected J) : (rootGraph J).Connected := by
  have ht := d.root_three three
  have nonempty := Fintype.card_pos_iff.mp (show 0 < Fintype.card (TriangleOf J) by have := ht.1; omega)
  have con := ht.2 ∅ (by simp)
  rw [show {v : TriangleOf J | v ∉ (∅ : Finset _)}=Set.univ by ext; simp] at con
  exact ⟨(rootGraph J).induceUnivIso.preconnected_iff.mp con⟩

end PlanarWL.Article.UniqueTriangles
