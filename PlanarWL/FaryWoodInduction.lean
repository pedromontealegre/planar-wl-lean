import PlanarWL.FaryWoodContraction
import PlanarWL.FaryWoodFacePlacement

/-! Inducción de Wood sobre el número de vértices de una triangulación
esférica con un lado dirigido marcado. El paso obtiene la arista
contraíble del propio mapa, aplica la hipótesis y deshace la contracción. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
open PolygonSeparation (Plane)
noncomputable section
open scoped Classical
universe u
variable {V X : Type u} {G : SimpleGraph V}

def relabel (T : TriangleFaces G) (e : X ≃ V) : TriangleFaces (G.comap e) where
  Face a b c := T.Face (e a) (e b) (e c)
  side := T.side
  cycle := T.cycle
  incident := by
    intro a b ab
    obtain ⟨c,face,uniq⟩ := T.incident ab
    exact ⟨e.symm c,by simpa using face,fun k f => e.apply_eq_iff_eq_symm_apply.mp (uniq _ f)⟩

theorem relabel_links (T : TriangleFaces G) (e : X ≃ V) (links : T.ConnectedLinks) :
    (relabel T e).ConnectedLinks := by
  intro s f step i j si sj
  have lift (a b : V) (face : T.Face (e s) a b) : f (e.symm a)=f (e.symm b) :=
    step _ _ (show T.Face (e s) (e (e.symm a)) (e (e.symm b)) by simpa using face)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    links (e s) (f ∘ e.symm) lift _ _ si sj

theorem relabel_sphere [Fintype V] [Fintype X] (T : TriangleFaces G) (e : X ≃ V) (sp : T.Spherical) :
    (relabel T e).Spherical := by
  intro f flow
  let g (a b : V) := f (e.symm a) (e.symm b)
  have circ : Circulation G g := by
    refine ⟨fun a b => flow.skew _ _,fun a b ne => flow.supported _ _ ?_,?_⟩
    · simpa only [SimpleGraph.comap_adj,Equiv.apply_symm_apply] using ne
    · intro a
      exact (Fintype.sum_equiv e.symm (g a) (f (e.symm a)) (fun _ => rfl)).trans (flow.closed _)
  obtain ⟨w,around,jump⟩ := sp g circ
  refine ⟨fun a b => w (e a) (e b),fun _ _ _ face => around _ _ _ face,?_⟩
  intro i j edge
  simpa only [g,Equiv.symm_apply_apply] using jump (e i) (e j) edge

theorem contract_connected {H : SimpleGraph (X ⊕ Bool)} (conn : H.Preconnected) :
    (contractGraph H).Preconnected := by
  have onto : Function.Surjective (collapse : X ⊕ Bool → Option X) := by
    rintro (_|x)
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inl x,rfl⟩
  rintro a b
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  have reach := (H.reachable_iff_reflTransGen _ _).mp (conn i j)
  induction reach with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ edge ih =>
    by_cases same : collapse v=collapse w
    · exact same ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G:=contractGraph H) ⟨same,v,w,edge,rfl,rfl⟩)

def splitEquiv (s w : V) (sw : s≠w) : ({x : V // x≠s ∧ x≠w} ⊕ Bool) ≃ V where
  toFun
    | .inl i => i.val
    | .inr false => s
    | .inr true => w
  invFun x := if h : x=s then .inr false else if k : x=w then .inr true else .inl ⟨x,h,k⟩
  left_inv := by rintro (⟨i,hi,wi⟩|(_|_)) <;> simp [*,sw.symm]
  right_inv := by intro x; by_cases h : x=s <;> by_cases k : x=w <;> simp [h,k,sw.symm]

private theorem triangle_placement [Fintype V] (T : TriangleFaces G) {a b : V} (ab : G.Adj a b)
    (small : Fintype.card V ≤ 3) :
    ∃ p : V → Plane, GeneralPosition p ∧ T.Oriented a b p ∧ SupportingEdge p a b := by
  classical
  obtain ⟨c,face,_⟩ := T.incident ab
  obtain ⟨dab,dbc,dca⟩ := T.distinct face
  have cover (x : V) : x=a ∨ x=b ∨ x=c := by
    by_contra! miss
    have h := Finset.card_le_univ ({x,a,b,c} : Finset V)
    simp [miss.1,miss.2.1,miss.2.2,dab,dbc,dca.symm] at h
    omega
  let p (x : V) : Plane := if x=a then (0,0) else if x=b then (1,0) else (0,1)
  have pa : p a=(0,0) := by simp [p]
  have pb : p b=(1,0) := by simp [p,dab.symm]
  have pc : p c=(0,1) := by simp [p,dca,dbc.symm]
  refine ⟨p,?_,?_,pa,pb,fun i ia ib => by simp [p,ia,ib]⟩
  · intro i j k ij ik jk
    rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl <;> rcases cover k with rfl|rfl|rfl <;>
      first | contradiction | norm_num [pa,pb,pc,orient]
  · intro i j k f
    obtain ⟨ij,jk,ki⟩ := T.distinct f
    rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl <;> rcases cover k with rfl|rfl|rfl <;>
      first | contradiction | norm_num [OuterDart,pa,pb,pc,orient,dab,dbc,dca,dab.symm,dbc.symm,dca.symm]

/-- Realización de los signos de todas las caras por inducción completa.
La cara que recorre el lado marcado en sentido inverso tiene área
orientada negativa. El resto tiene área positiva. -/
theorem exists_oriented_placement [Fintype V] (T : TriangleFaces G) (links : T.ConnectedLinks)
    (sphere : T.Spherical) (conn : G.Preconnected) {a b : V} (ab : G.Adj a b) :
    ∃ p : V → Plane, GeneralPosition p ∧ T.Oriented a b p ∧ SupportingEdge p a b := by
  classical
  suffices all : ∀ (n : ℕ) (U : Type u) [Fintype U] (_ : Fintype.card U=n) (J : SimpleGraph U)
      (S : TriangleFaces J), S.ConnectedLinks → S.Spherical → J.Preconnected →
      ∀ r t, J.Adj r t → ∃ q : U → Plane, GeneralPosition q ∧ S.Oriented r t q ∧ SupportingEdge q r t by
    exact all _ V rfl G T links sphere conn _ _ ab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U inst card J S lk sp connected r t rt
    by_cases small : Fintype.card U ≤ 3
    · exact triangle_placement S rt small
    obtain ⟨s,w,u,v,avoid,uv,fl,fr,common⟩ := exists_contraction S lk sp connected (lt_of_not_ge small) rt
    have sw := (S.side fl).ne
    let X := {x : U // x≠s ∧ x≠w}
    let e : (X ⊕ Bool) ≃ U := splitEquiv s w sw
    let H := J.comap e
    let R : TriangleFaces H := relabel S e
    have keep (x : U) (h : x∈({r,t} : Set U)) : x≠s ∧ x≠w :=
      ⟨fun eq => disjoint_left.mp avoid (eq ▸ mem_insert _ _) h,
       fun eq => disjoint_left.mp avoid (eq ▸ mem_insert_of_mem _ (mem_singleton _)) h⟩
    let A : X := ⟨r,keep _ (mem_insert _ _)⟩
    let B : X := ⟨t,keep _ (mem_insert_of_mem _ (mem_singleton _))⟩
    let I : X := ⟨u,(S.distinct fl).2.2,(S.distinct fl).2.1.symm⟩
    let K : X := ⟨v,(S.distinct fr).2.1.symm,(S.distinct fr).2.2⟩
    have cond : R.LinkCondition I K :=
      ⟨fun eq => uv (congrArg Subtype.val eq),fl,fr,fun i l h => (common i l h).imp Subtype.ext Subtype.ext⟩
    have smaller : Fintype.card (Option X) < n := by
      have eq := Fintype.card_congr e
      rw [Fintype.card_sum,Fintype.card_bool,card] at eq
      rw [Fintype.card_option]; omega
    have connectedH : H.Preconnected := (SimpleGraph.Iso.comap e J).preconnected_iff.mpr connected
    have root : (contractGraph H).Adj (some A) (some B) :=
      ⟨fun eq => rt.ne (congrArg Subtype.val (Option.some.inj eq)),.inl A,.inl B,rt,rfl,rfl⟩
    obtain ⟨p,gp,faces,support⟩ := ih _ smaller (Option X) rfl _ (R.contract cond)
      (R.contract_links cond (relabel_links S e lk)) (R.contract_spherical cond (relabel_sphere S e sp))
      (contract_connected connectedH) _ _ root
    obtain ⟨q,gq,fq,sq⟩ := R.expand_oriented cond p gp faces support
    have ar : e (.inl A)=r := rfl
    have bt : e (.inl B)=t := rfl
    have er : e.symm r=.inl A := e.symm_apply_eq.mpr ar.symm
    have et : e.symm t=.inl B := e.symm_apply_eq.mpr bt.symm
    refine ⟨q ∘ e.symm,fun i j k ij ik jk => gq _ _ _ (e.symm.injective.ne ij)
      (e.symm.injective.ne ik) (e.symm.injective.ne jk),?_,by simp [er,sq.first],by simp [et,sq.last],?_⟩
    · intro i j k f
      have old : R.Face (e.symm i) (e.symm j) (e.symm k) := by change S.Face _ _ _; simpa using f
      have signs := fq _ _ _ old
      rw [←er,←et] at signs
      simpa only [OuterDart,e.symm.injective.eq_iff,Function.comp_apply] using signs
    · intro i ir it
      exact sq.above _ (er ▸ e.symm.injective.ne ir) (et ▸ e.symm.injective.ne it)

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
