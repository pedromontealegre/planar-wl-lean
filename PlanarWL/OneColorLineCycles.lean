import PlanarWL.OneColorEdgeCycles
import PlanarWL.OneColorRectifiedPlane

/-! Correspondencia entre contornos del grafo cúbico y contornos
inducidos de su grafo de líneas. Una arista de este último fija la cuña
del primero por la que pasa la cara. -/

namespace PlanarWL.Article
open scoped Classical
variable {X Y : Type} {H : SimpleGraph X} {J : SimpleGraph Y} {p : ℕ} [NeZero p]

namespace ShortRim
def map (r : ShortRim H p) (e : H ≃g J) : ShortRim J p where
  corner := r.corner.trans e.toEquiv.toEmbedding
  step i := e.map_rel_iff.mpr (r.step i)
  induced i j h := r.induced i j (e.map_rel_iff.mp h)

def dart (r : ShortRim H p) (i : ZMod p) : H.edgeSet := ⟨s(r.corner i,r.corner (i+1)),r.step i⟩

omit [NeZero p] in
theorem dart_inj (r : ShortRim H p) (sp : p=4 ∨ p=5) : Function.Injective r.dart := by
  intro i j eq
  have h := Sym2.eq_iff.mp (show s(r.corner i,r.corner (i+1)) = s(r.corner j,r.corner (j+1)) from congrArg Subtype.val eq)
  rcases h with ⟨h,_⟩|⟨h,k⟩
  · exact r.corner.injective h
  · have idx : ∀ i j : ZMod p, i=j+1 → i+1=j → False := by rcases sp with rfl|rfl <;> decide
    exact (idx i j (r.corner.injective h) (r.corner.injective k)).elim

def toLine (r : ShortRim H p) (sp : p=4 ∨ p=5) : ShortRim H.lineGraph p where
  corner := ⟨r.dart,r.dart_inj sp⟩
  step i := SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨(r.dart_inj sp).ne (fun h => (r.step i).ne (congrArg r.corner h)),_,Sym2.mem_mk_right ..,Sym2.mem_mk_left ..⟩
  induced i j adj := by
    obtain ⟨ne,v,hi,hj⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
    rcases Sym2.mem_iff.mp hi with h|h <;> rcases Sym2.mem_iff.mp hj with k|k
    · exact (ne (congrArg r.dart (r.corner.injective (h.symm.trans k)))).elim
    · exact Or.inr (r.corner.injective (h.symm.trans k))
    · exact Or.inl (r.corner.injective (k.symm.trans h))
    · have eq : i+1=j+1 := r.corner.injective (h.symm.trans k)
      exact (ne (congrArg r.dart (add_right_cancel eq))).elim

end ShortRim

namespace LineCycle
def pair {a b : X} (ab : H.Adj a b) : H.edgeSet := ⟨s(a,b),ab⟩

theorem wedge_adj (w : Wedge H) : H.lineGraph.Adj (pair w.ac) (pair w.ab) := by
  apply SimpleGraph.lineGraph_adj_iff_exists.mpr
  refine ⟨?_,w.a,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩
  intro eq
  have h := Sym2.eq_iff.mp (show s(w.a,w.c) = s(w.a,w.b) from congrArg Subtype.val eq)
  exact h.elim (fun v => w.ne v.2.symm) (fun v => w.ab.ne v.1)

variable (r : ShortRim H.lineGraph p)

omit [NeZero p] in
private theorem meet (i : ZMod p) : ∃ x : X, x ∈ (r.corner (i-1)).val ∧ x ∈ (r.corner i).val := by
  have h := r.step (i-1)
  rw [sub_add_cancel] at h
  exact (SimpleGraph.lineGraph_adj_iff_exists.mp h).2

noncomputable def point (i : ZMod p) := (meet r i).choose

omit [NeZero p] in
theorem on (i : ZMod p) : point r i ∈ (r.corner (i-1)).val ∧ point r i ∈ (r.corner i).val := (meet r i).choose_spec

omit [NeZero p] in
theorem point_inj (sp : p=4 ∨ p=5) : Function.Injective (point r) := by
  intro i j eq
  by_contra ne
  have indices : ∀ i j : ZMod p, i ≠ j → ∃ u v, (u=i-1 ∨ u=i) ∧ (v=j-1 ∨ v=j) ∧
      u ≠ v ∧ v ≠ u+1 ∧ u ≠ v+1 := by rcases sp with rfl|rfl <;> decide
  obtain ⟨u,v,hu,hv,uv,nu,nv⟩ := indices i j ne
  have mem {t k : ZMod p} (h : k=t-1 ∨ k=t) : point r t ∈ (r.corner k).val :=
    h.elim (fun e => e ▸ (on r t).1) (fun e => e ▸ (on r t).2)
  have edge := SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨r.corner.injective.ne uv,point r i,mem hu,eq ▸ mem hv⟩
  exact (r.induced u v edge).elim nu nv

omit [NeZero p] in
theorem joins (sp : p=4 ∨ p=5) (i : ZMod p) :
    (r.corner i).val = s(point r i,point r (i+1)) := by
  have neI : ∀ j : ZMod p, j ≠ j+1 := by rcases sp with rfl|rfl <;> decide
  exact (Sym2.mem_and_mem_iff ((point_inj r sp).ne (neI i))).mp
    ⟨(on r i).2,by simpa only [add_sub_cancel_right] using (on r (i+1)).1⟩

omit [NeZero p] in
theorem step (sp : p=4 ∨ p=5) (i : ZMod p) : H.Adj (point r i) (point r (i+1)) :=
  (show s(point r i,point r (i+1)) ∈ H.edgeSet from (joins r sp i) ▸ (r.corner i).property)

include r in
omit [NeZero p] in
theorem cycle (sp : p=4 ∨ p=5) : CycleOfLength H p := ⟨⟨point r,point_inj r sp⟩,step r sp⟩

omit [NeZero p] in
theorem anchored (sp : p=4 ∨ p=5) (nt : NoTriangle H) (w : Wedge H)
    (atW : r.OnEdge (pair w.ac) (pair w.ab)) : ∃ q : ShortRim H p, q.Anchored w := by
  have at0 : (r.corner 0).val = s(w.a,w.c) := congrArg Subtype.val atW.1
  have at1 : (r.corner 1).val = s(w.a,w.b) := congrArg Subtype.val atW.2
  have ha : point r 1 = w.a := by
    have left := (on r 1).1
    rw [sub_self,at0] at left
    have right := (on r 1).2
    rw [at1] at right
    rcases Sym2.mem_iff.mp left with h|h
    · exact h
    · exact (Sym2.mem_iff.mp right).resolve_right (fun k => w.ne (k.symm.trans h))
  have hb : point r (1+1) = w.b := by
    have h := (joins r sp 1).symm.trans at1
    rw [ha] at h
    exact Sym2.congr_right.mp h
  have hc : point r 0 = w.c := by
    have h := (joins r sp 0).symm.trans at0
    rw [zero_add,ha,(show s(point r 0,w.a) = s(w.a,point r 0) from Sym2.eq_swap)] at h
    exact Sym2.congr_right.mp h
  obtain ⟨q,hq⟩ := shortInduced sp nt ⟨point r,point_inj r sp⟩ (step r sp)
  refine ⟨q.shift 1,?_⟩
  change q.corner (0+1)=w.a ∧ q.corner (1+1)=w.b ∧ q.corner (-1+1)=w.c
  simpa only [hq,Function.Embedding.coeFn_mk,zero_add,neg_add_cancel] using And.intro ha (And.intro hb hc)

end LineCycle
end PlanarWL.Article
