import PlanarWL.TutteCurrentContacts
import PlanarWL.TutteDiskCurrent
import PlanarWL.TutteCollarPaths
import PlanarWL.TutteRimSigns
import PlanarWL.PlanarMinorClosure
import PlanarWL.BipartiteMinorEuler
import PlanarWL.PlaneFacialCycles

/-! La corriente adjunta distingue dos cargas de igual masa con soportes
disjuntos en vértices o aristas. Una corriente nula en los radios produce
un menor K₃,₃. Una corriente no nula con momento cero alterna en el borde. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {n : ℕ} [NeZero n] {J : SimpleGraph X} {c : ZMod n ↪ X}
variable {p : X → Plane} {q : ZMod n → Plane}

private def oldSet (S : Set X) : Set (X ⊕ ZMod n) := Sum.elim (· ∈ S) (fun _ => False)

omit [Fintype X] [NeZero n] in
private theorem old_preconnected (S : Set X) (pre : (J.induce S).Preconnected) :
    ((collarGraph J (polygonGraph n) c).induce (oldSet S)).Preconnected := by
  let inc : J.induce S →g (collarGraph J (polygonGraph n) c).induce (oldSet S) :=
    ⟨fun a => ⟨.inl a.val,a.property⟩,fun e => e⟩
  rintro ⟨x|i,hx⟩ ⟨y|j,hy⟩
  · exact (pre ⟨x,hx⟩ ⟨y,hy⟩).map inc
  · exact hy.elim
  · exact hx.elim
  · exact hx.elim

omit [Fintype X] [NeZero n] in
private theorem old_supported {S : Set X} (h : SupportedOnEdge J S) :
    SupportedOnEdge (collarGraph J (polygonGraph n) c) (oldSet S) := by
  obtain ⟨a,b,e,cover⟩ := h
  refine ⟨.inl a,.inl b,e.imp (congrArg Sum.inl) id,?_⟩
  rintro (x|i) hx
  · exact (cover x hx).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · exact hx.elim

omit [Fintype X] [NeZero n] in
private theorem near_old (S : Set X) (x : X) :
    AdjacentTo (collarGraph J (polygonGraph n) c) (.inl x) (oldSet S) ↔ AdjacentTo J x S := by
  constructor
  · rintro ⟨y|i,hy,e⟩
    · exact ⟨y,hy,e⟩
    · exact hy.elim
  · rintro ⟨y,hy,e⟩; exact ⟨.inl y,hy,e⟩

omit [Fintype X] [NeZero n] in
private theorem near_copy (S : Set X) (i : ZMod n) :
    AdjacentTo (collarGraph J (polygonGraph n) c) (.inr i) (oldSet S) ↔ c i ∈ S := by
  constructor
  · rintro ⟨x|j,hx,e⟩
    · exact (show x=c i from e) ▸ hx
    · exact hx.elim
  · intro h; exact ⟨.inl (c i),h,rfl⟩

private theorem model_if_no_outflow (D : DiskNetwork J c p q) (three : ThreeConnected (collarGraph J (polygonGraph n) c))
    {s f : X → ℝ} (bal : D.Current s f) (live : ∃ x, s x ≠ 0)
    (left : SupportedOnEdge J {x | 0<s x}) (right : SupportedOnEdge J {x | s x<0})
    (rimZero : ∀ i, f (c i)=0) : HasK33ContactModel (collarGraph J (polygonGraph n) c) := by
  classical
  let K := collarGraph J (polygonGraph n) c
  let P : Set X := {x | 0<f x}
  let M : Set X := {x | f x<0}
  let A : Set X := {x | 0<s x}
  let B : Set X := {x | s x<0}
  have backward := bal.neg D.toGroundedNetwork
  have flip : {x | 0<(-f) x}=M := by ext x; simp [M]
  have flipS : {x | 0<(-s) x}=B := by ext x; simp [B]
  have cp := D.positive_preconnected bal (fun _ _ sa sb ne => left.clique sa sb ne)
  have cm := D.positive_preconnected backward (fun a b sa sb ne =>
    right.clique (neg_pos.mp sa) (neg_pos.mp sb) ne)
  rw [flip] at cm
  have nonzero : ∃ x, f x≠0 := by
    by_contra! all
    obtain ⟨x,hx⟩ := live
    have h := bal x
    simp only [all,zero_mul,Finset.sum_const_zero,add_zero] at h
    exact hx h.symm
  obtain ⟨v,hv⟩ := nonzero
  have used : (oldSet (n:=n) P).Nonempty ∨ (oldSet (n:=n) M).Nonempty := by
    rcases lt_or_gt_of_ne hv with neg|pos
    · exact Or.inr ⟨.inl v,neg⟩
    · exact Or.inl ⟨.inl v,pos⟩
  have atSource {t u : X → ℝ} (h : D.Current t u) :
      (oldSet (n:=n) {x | 0<u x}).Nonempty →
      (oldSet (n:=n) {x | 0<u x} ∩ oldSet {x | 0<t x}).Nonempty := by
    rintro ⟨x|i,hx⟩
    · obtain ⟨y,_,hy⟩ := D.positive_reaches_source h ⟨x,hx⟩
      exact ⟨.inl y.val,y.property,hy⟩
    · exact hx.elim
  have touch {t u : X → ℝ} (h : D.Current t u) (atRim : ∀ i, u (c i)=0) :
      ∀ x ∉ oldSet (n:=n) {y | 0<u y}, x ∉ oldSet {y | u y<0} →
        AdjacentTo K x (oldSet {y | 0<u y}) →
        AdjacentTo K x (oldSet {y | u y<0}) ∨ x ∈ oldSet {y | t y<0} := by
    rintro (x|i) xp xm near
    · have z : u x=0 := le_antisymm (not_lt.mp xp) (not_lt.mp xm)
      exact (h.negative_source z ((near_old _ _).mp near)).imp (near_old _ _).mpr id
    · have hp : 0<u (c i) := (near_copy _ _).mp near
      exact (hp.ne' (atRim i)).elim
  have sep : Disjoint (oldSet (n:=n) P) (oldSet M) := by
    apply Set.disjoint_left.mpr
    rintro (x|i) hx hy
    · exact (show 0<f x from hx).asymm hy
    · exact hx.elim
  refine contact_model_of_signed_current three (oldSet P) (oldSet M) (oldSet A) (oldSet B) sep used
    (old_supported left) (old_supported right) (old_preconnected P cp) (old_preconnected M cm)
    (atSource bal) ?_ (touch bal rimZero) ?_ (z:=.inr 0) id id ?_ ?_
  · simpa only [flip,flipS] using atSource backward
  · have negRim (i) : (-f) (c i)=0 := by simp [rimZero]
    have t := touch backward negRim
    simp only [Pi.neg_apply,neg_pos,neg_neg_iff_pos] at t
    exact fun x xp xm => t x xm xp
  · intro near
    have h : 0<f (c 0) := (near_copy _ _).mp near
    exact h.ne' (rimZero 0)
  · intro near
    have h : f (c 0)<0 := (near_copy _ _).mp near
    exact h.ne (rimZero 0)

theorem DiskNetwork.nonzero_moment (D : DiskNetwork J c p q) (size : 3 ≤ n)
    (strict : StrictConvexRim q) (three : ThreeConnected (collarGraph J (polygonGraph n) c))
    (planar : Planar (collarGraph J (polygonGraph n) c)) (s : X → ℝ)
    (mass : ∑ x, s x=0) (live : ∃ x, s x≠0)
    (left : SupportedOnEdge J {x | 0<s x}) (right : SupportedOnEdge J {x | s x<0}) :
    ∑ x, s x • p x ≠ 0 := by
  intro zero
  obtain ⟨f,bal⟩ := D.exists_current s
  have out : ∃ i, D.boundaryCurrent f i ≠ 0 := by
    by_contra! none
    have dead (i) := (mul_eq_zero.mp (none i)).resolve_right (D.port_pos i).ne'
    have model := model_if_no_outflow D three bal live left right dead
    exact forbidsK33_of_bipartiteMinorEdgeBound (bipartiteMinorEdgeBound_of_euler planarMinorClosure planeSubdivisionFaces)
      _ planar (contact_minor model)
  obtain ⟨i,j,k,l,ij,jk,kl,signs⟩ := strict.alternating_coefficients size
    ((D.conserved bal).trans mass) ((D.moment bal).trans zero) out
  let P : Set X := {x | 0<f x}
  let M : Set X := {x | f x<0}
  have cp := D.positive_preconnected bal (fun _ _ hx hy ne => left.clique hx hy ne)
  have cm := D.positive_preconnected (bal.neg D.toGroundedNetwork)
    (fun _ _ hx hy ne => right.clique (neg_pos.mp hx) (neg_pos.mp hy) ne)
  have flip : {x | 0<(-f) x}=M := by ext x; simp [M]
  rw [flip] at cm
  have apart : Disjoint P M := Set.disjoint_left.mpr fun x hp hm => (show 0<f x from hp).asymm hm
  have pos (a) (h : 0<D.boundaryCurrent f a) : c a ∈ P :=
    (mul_pos_iff_of_pos_right (D.port_pos a)).mp h
  have neg (a) (h : D.boundaryCurrent f a<0) : c a ∈ M :=
    lt_of_not_ge fun nonneg => (not_le_of_gt h) (mul_nonneg nonneg (D.port_pos a).le)
  rcases signs with ⟨a,b,d,e⟩|⟨a,b,d,e⟩
  · exact no_alternation_in_collar size D.connected planar apart cp cm ij jk kl (pos _ a) (neg _ b) (pos _ d) (neg _ e)
  · exact no_alternation_in_collar size D.connected planar apart.symm cm cp ij jk kl (neg _ a) (pos _ b) (neg _ d) (pos _ e)

end
end PlanarWL.Tutte
