import PlanarWL.RingEmbedding
import PlanarWL.SidePatch

/-! Recorte de las caras largas siguiendo las esquinas e intermedios del
contorno en su orden circular. -/

namespace PlanarWL.Article

open scoped Classical
variable {n : ℕ} [NeZero n]

def ringFaceSlots (n : ℕ) [NeZero n] : ZMod (n*2) ≃ Bool × ZMod n where
  toFun j := (decide (j.val % 2 = 1),((j.val/2 : ℕ) : ZMod n))
  invFun u := ((2*u.2.val + (if u.1 then 1 else 0) : ℕ) : ZMod (n*2))
  left_inv j := by
    have h := j.val_lt
    have half : j.val/2 < n := by omega
    dsimp only
    rw [ZMod.val_natCast_of_lt half]
    have eq : 2*(j.val/2)+(if decide (j.val%2=1) then 1 else 0) = j.val := by
      by_cases odd : j.val%2=1 <;> simp only [odd,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> omega
    rw [eq,ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨flag,i⟩
    have h := i.val_lt
    cases flag <;> dsimp only <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      rw [ZMod.val_natCast_of_lt (by omega)] <;> congr 1
    all_goals simp [show (2*i.val+0)%2=0 by omega,show (2*i.val+1)%2=1 by omega,
      show (2*i.val+0)/2=i.val by omega,show (2*i.val+1)/2=i.val by omega]

theorem ringFaceSlots_middle_val (i : ZMod n) : ((ringFaceSlots n).symm (true,i)).val = 2*i.val+1 := by
  have := i.val_lt
  exact ZMod.val_natCast_of_lt (by omega : 2*i.val+1<n*2)

theorem ringFaceSlots_step (size : 2 ≤ n) (j : ZMod (n*2)) :
    ∃ i last, ((ringFaceSlots n) j=(false,ringEndpoint i last) ∧ (ringFaceSlots n) (j+1)=(true,i)) ∨
      ((ringFaceSlots n) (j+1)=(false,ringEndpoint i last) ∧ (ringFaceSlots n) j=(true,i)) := by
  obtain ⟨⟨b,i⟩,rfl⟩ := (ringFaceSlots n).symm.surjective j
  have congrSlot (b c : Bool) (i k : ZMod n)
      (one : (ringFaceSlots n).symm (b,i)+1=(ringFaceSlots n).symm (c,k)) :
      (ringFaceSlots n) ((ringFaceSlots n).symm (b,i)+1)=(c,k) := one ▸ (ringFaceSlots n).apply_symm_apply _
  cases b with
  | false =>
    refine ⟨i,false,Or.inl ⟨(ringFaceSlots n).apply_symm_apply _,congrSlot _ _ _ _ ?_⟩⟩
    change ((2*i.val+0 : ℕ) : ZMod (n*2))+1 = ((2*i.val+1 : ℕ) : ZMod (n*2))
    push_cast; ring
  | true =>
    refine ⟨i,true,Or.inr ⟨congrSlot _ _ _ _ ?_,(ringFaceSlots n).apply_symm_apply _⟩⟩
    change ((2*i.val+1 : ℕ) : ZMod (n*2))+1 = ((2*(i+1).val+0 : ℕ) : ZMod (n*2))
    rw [ZMod.val_add,ZMod.val_one'' (by omega : n≠1)]
    by_cases less : i.val+1 < n
    · rw [Nat.mod_eq_of_lt less]; push_cast; ring
    · have last : i.val+1=n := by have := i.val_lt; omega
      rw [last,Nat.mod_self]
      calc
        _ = ((n*2 : ℕ) : ZMod (n*2)) := by
          rw [← Nat.cast_succ]
          exact congrArg (fun q : ℕ => (q : ZMod (n*2))) (by omega)
        _ = _ := by simp

variable {V : Type} [Fintype V] {G : Graph V}
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} {size : 3 ≤ n}

noncomputable def RingRegions.laneAt (r : RingRegions o size) {f : Fin (n+2)}
    (long : 3 ≤ (r.map.face f).length) (i : ZMod n) : Bool := ((r.map.face f).global long).2 i |>.exists.choose

theorem RingRegions.usesLane (r : RingRegions o size) {f : Fin (n+2)}
    (long : 3 ≤ (r.map.face f).length) (i : ZMod n) : (r.map.face f).Uses (i,r.laneAt long i) :=
  (((r.map.face f).global long).2 i).exists.choose_spec

private noncomputable def RingRegions.label (r : RingRegions o size) {f : Fin (n+2)}
    (long : 3 ≤ (r.map.face f).length) : Bool × ZMod n ↪ V where
  toFun u := if u.1 then o.midVertex (ringLane size (u.2,r.laneAt long u.2)) else o.ringCorner u.2
  inj' := by
    rintro ⟨b,i⟩ ⟨c,k⟩ eq
    cases b <;> cases c <;> dsimp only at eq <;> simp only [Bool.false_eq_true,↓reduceIte] at eq
    · exact Prod.ext rfl (o.ringCorner.injective eq)
    · exact Sum.noConfusion (o.vertex.injective eq)
    · exact Sum.noConfusion (o.vertex.injective eq)
    · exact Prod.ext rfl (congrArg Prod.fst ((ringLane size).injective (Sum.inr.inj (o.vertex.injective eq))))

noncomputable def RingRegions.rim (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) :
    ZMod (n*2) ↪ V := (ringFaceSlots n).toEmbedding.trans (r.label long)

theorem RingRegions.rim_middle (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length)
    (i : ZMod n) : r.rim long ((ringFaceSlots n).symm (true,i)) = o.midVertex (ringLane size (i,r.laneAt long i)) :=
  congrArg (r.label long) ((ringFaceSlots n).apply_symm_apply (true,i))

private noncomputable def RingRegions.labelIndex (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length)
    (u : Bool × ZMod n) : Fin n ⊕ ((SimpleGraph.cycleGraph n).edgeSet × Fin 2) :=
  if u.1 then .inr (ringLane size (u.2,r.laneAt long u.2)) else .inl ((ZMod.finEquiv n).symm u.2)

private theorem RingRegions.fromIndex (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length)
    (u : Bool × ZMod n) : o.vertex (r.labelIndex long u)=r.label long u := by
  obtain ⟨b,i⟩ := u
  cases b <;> rfl

noncomputable def RingRegions.rimNode (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) :
    ZMod (n*2) ↪ Fin n ⊕ ((SimpleGraph.cycleGraph n).edgeSet × Fin 2) where
  toFun j := r.labelIndex long (ringFaceSlots n j)
  inj' := fun _ _ h => (r.rim long).injective ((r.fromIndex long _).symm.trans ((congrArg o.vertex h).trans (r.fromIndex long _)))

theorem RingRegions.fromNode (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) (j) :
    o.vertex (r.rimNode long j)=r.rim long j := r.fromIndex long _

theorem RingRegions.rimNode_corner (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length)
    (b : Fin n) : Sum.inl b ∈ Set.range (r.rimNode long) := by
  let i := ZMod.finEquiv n b
  refine ⟨(ringFaceSlots n).symm (false,i),?_⟩
  change r.labelIndex long (ringFaceSlots n _)=_
  rw [Equiv.apply_symm_apply]
  exact congrArg Sum.inl ((ZMod.finEquiv n).symm_apply_apply b)

theorem RingRegions.rimNode_middle (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length)
    (w : ZMod n × Bool) : Sum.inr (ringLane size w) ∈ Set.range (r.rimNode long) ↔ (r.map.face f).Uses w := by
  refine ⟨fun ⟨j,h⟩ => ?_,fun uses => ?_⟩
  · obtain ⟨⟨b,i⟩,rfl⟩ := (ringFaceSlots n).symm.surjective j
    change r.labelIndex long (ringFaceSlots n _) = _ at h
    rw [Equiv.apply_symm_apply] at h
    cases b with
    | false => exact Sum.noConfusion h
    | true => exact (ringLane size).injective (Sum.inr.inj h) ▸ r.usesLane long i
  · obtain ⟨i,b⟩ := w
    refine ⟨(ringFaceSlots n).symm (true,i),?_⟩
    change r.labelIndex long (ringFaceSlots n _)=_
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun b => Sum.inr (ringLane size (i,b))) ((((r.map.face f).global long).2 i).unique (r.usesLane long i) uses)

theorem RingRegions.rim_index_edge (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) (j) :
    (subdivision (SimpleGraph.cycleGraph n) 2).Adj (r.rimNode long j) (r.rimNode long (j+1)) := by
  change (subdivision (SimpleGraph.cycleGraph n) 2).Adj (r.labelIndex long (ringFaceSlots n j)) (r.labelIndex long (ringFaceSlots n (j+1)))
  have half (i : ZMod n) (last : Bool) :
      (subdivision (SimpleGraph.cycleGraph n) 2).Adj (r.labelIndex long (false,ringEndpoint i last)) (r.labelIndex long (true,i)) := by
    change (ZMod.finEquiv n).symm (ringEndpoint i last) ∈ (ringLane size (i,r.laneAt long i)).1.val
    rw [ringLane_ends]
    cases last <;> first | exact Sym2.mem_mk_left .. | exact Sym2.mem_mk_right ..
  obtain ⟨i,b,h|h⟩ := ringFaceSlots_step (by omega : 2 ≤ n) j
  · rw [h.1,h.2]; exact half i b
  · rw [h.1,h.2]; exact (half i b).symm

theorem RingRegions.rim_edge (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) (j) :
    G.graph.Adj (r.rim long j) (r.rim long (j+1)) := by
  change G.graph.Adj (r.label long _) (r.label long _)
  rw [← r.fromIndex,← r.fromIndex]
  exact (o.iso.map_rel_iff.mpr (r.rim_index_edge long j)).1

theorem RingRegions.rim_trace_subset (r : RingRegions o size) {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) :
    Tutte.boundaryTrace r.p (r.rim long) ⊆ ringTrace o r.p := by
  intro z on
  obtain ⟨j,seg⟩ := Set.mem_iUnion.mp on
  refine Or.inr ⟨_,_,r.rim_index_edge long j,?_⟩
  simpa only [Function.comp_apply,r.fromNode] using seg

/-- Una cara es uno de los lados de su propio contorno y su interior
está en el complemento del esqueleto. Ambos enunciados son topológicos. -/
def RingRegions.IsFacialSide (r : RingRegions o size) {f : Fin (n+2)}
    (long : 3 ≤ (r.map.face f).length) : Prop :=
  ∃ z ∉ ringTrace o r.p, r.region f = connectedComponentIn (ringTrace o r.p)ᶜ z ∧
    r.region f = connectedComponentIn (Tutte.boundaryTrace r.p (r.rim long))ᶜ z

theorem RingRegions.faceCut_of_side (r : RingRegions o size) (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    {f : Fin (n+2)} (long : 3 ≤ (r.map.face f).length) (side : r.IsFacialSide long) : Nonempty (r.FaceCut f) := by
  obtain ⟨z,_,actual,face⟩ := side
  let c := r.rim long
  let F := markedSet G o.marks.skeleton
  have support : F = Set.range o.vertex := o.subdivision_support (ring_marks n size o)
  have pins : Set.range c ⊆ F := by
    rintro _ ⟨j,rfl⟩
    rw [support]
    change (if (ringFaceSlots n j).1 then _ else _) ∈ Set.range o.vertex
    split <;> exact ⟨_,rfl⟩
  have free (v) (hv : v ∈ F) : r.p v ∉ connectedComponentIn (Tutte.boundaryTrace r.p c)ᶜ z := by
    rw [← face,actual]
    obtain ⟨i,rfl⟩ := support ▸ hv
    exact fun h => connectedComponentIn_subset _ _ h (Or.inl ⟨i,rfl⟩)
  let disk := Tutte.patchOfSide jordan fary r.draw (by omega : 3 ≤ n*2) c (r.rim_edge long) F pins z free
  refine ⟨⟨disk,ringFaceSlots n,?_,?_,ringFaceSlots_step (by omega : 2 ≤ n),?_⟩⟩
  · intro j i eq
    exact congrArg (r.label long) (show ringFaceSlots n j=(false,i) from eq)
  · intro j i eq
    refine ⟨r.laneAt long i,r.usesLane long i,?_⟩
    exact congrArg (r.label long) (show ringFaceSlots n j=(true,i) from eq)
  · intro x hx
    exact Or.inr (face ▸ hx)

end PlanarWL.Article
