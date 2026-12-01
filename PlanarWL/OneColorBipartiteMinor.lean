import PlanarWL.OneColorBipartite
import PlanarWL.PlanarMinorClosure

/-! Al suprimir simultáneamente los centros cúbicos, cada arista del
auxiliar dispone de dos centros posibles. Hall permite realizar el
auxiliar como menor del grafo dibujado. -/

namespace PlanarWL.Article.CubicSide
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V} (d : CubicSide J)

noncomputable def oppositeEdge (l : d.Low) (i : Fin 3) : d.aux.edgeSet :=
  ⟨s(d.corners l (i+1),d.corners l (i+2)),d.corners_link l ((by decide : ∀ j : Fin 3, j+1 ≠ j+2) i)⟩

theorem opposite_mem (l : d.Low) (i j : Fin 3) :
    d.corners l j ∈ (d.oppositeEdge l i).val ↔ j ≠ i := by
  change _ ∈ s(_,_) ↔ _
  rw [Sym2.mem_iff]
  simp only [(d.corners l).injective.eq_iff]
  revert i j
  decide

theorem opposite_injective (l : d.Low) : Function.Injective (d.oppositeEdge l) := by
  intro i j eq
  by_contra ne
  have h := (d.opposite_mem l j i).mpr ne
  rw [←eq,d.opposite_mem] at h
  exact h rfl

theorem opposite_range (l : d.Low) {a b : d.High} (ab : d.aux.Adj a b) :
    (⟨s(a,b),ab⟩ : d.aux.edgeSet) ∈ Set.range (d.oppositeEdge l) ↔ J.Adj a.val l.val ∧ J.Adj l.val b.val := by
  constructor
  · rintro ⟨i,eq⟩
    have ends := Sym2.eq_iff.mp (show s(d.corners l (i+1),d.corners l (i+2)) = s(a,b) from congrArg Subtype.val eq)
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨(d.corner_adj l _).symm,d.corner_adj l _⟩
  · rintro ⟨al,lb⟩
    obtain ⟨i,rfl⟩ := (d.mem_corners l a).mpr al.symm
    obtain ⟨j,rfl⟩ := (d.mem_corners l b).mpr lb
    have ij : i ≠ j := fun h => ab.1 (congrArg _ h)
    have pairs : ∀ u v : Fin 3, u ≠ v → ∃ k, (k+1=u ∧ k+2=v) ∨ (k+1=v ∧ k+2=u) := by decide
    obtain ⟨k,h⟩ := pairs i j ij
    refine ⟨k,Subtype.ext ?_⟩
    apply Sym2.eq_iff.mpr
    exact h.imp (fun ⟨p,q⟩ => ⟨congrArg _ p,congrArg _ q⟩) (fun ⟨p,q⟩ => ⟨congrArg _ p,congrArg _ q⟩)

private theorem card_instances {X : Type} (i j : Fintype X) : @Fintype.card X i = @Fintype.card X j :=
  congrArg (@Fintype.card X) (Subsingleton.elim _ _)

set_option maxHeartbeats 800000 in
theorem assigned (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) :
    ∃ f : d.aux.edgeSet ↪ d.Low × Bool, ∀ e, e ∈ Set.range (d.oppositeEdge (f e).1) := by
  classical
  apply distinct_incident (fun e (z : d.Low × Bool) => e ∈ Set.range (d.oppositeEdge z.1)) 3 (by decide)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      let P (l : d.Low) := J.Adj a.val l.val ∧ J.Adj l.val b.val
      let E := (⟨s(a,b),he⟩ : d.aux.edgeSet)
      let f : {l : d.Low // P l} × Bool ↪ {z : d.Low × Bool // E ∈ Set.range (d.oppositeEdge z.1)} :=
        ⟨fun t => ⟨(t.1.val,t.2),(d.opposite_range _ he).mpr t.1.property⟩,by
          rintro ⟨u,i⟩ ⟨v,j⟩ h
          have h' : (u.val,i) = (v.val,j) := congrArg Subtype.val h
          have sameU : u=v := Subtype.ext (congrArg (fun z : d.Low × Bool => z.1) h')
          have sameI : i=j := congrArg (fun z : d.Low × Bool => z.2) h'
          exact Prod.ext sameU sameI⟩
      have h := Fintype.card_le_of_embedding f
      rw [Fintype.card_prod,Fintype.card_bool] at h
      have ge : 2 ≤ Fintype.card {l : d.Low // P l} := d.two_centers pl dense (show d.aux.Adj a b from he)
      have bound : 3 ≤ Fintype.card {z : d.Low × Bool // E ∈ Set.range (d.oppositeEdge z.1)} := by omega
      exact bound.trans_eq (card_instances _ _)
  · intro z
    exact (card_instances _ _).trans_le ((Fintype.card_range_le (d.oppositeEdge z.1)).trans_eq (Fintype.card_fin 3))

theorem aux_planar (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) : Planar d.aux := by
  classical
  obtain ⟨f,hf⟩ := d.assigned pl dense
  have free (l : d.Low) : ∃ k, (f (d.oppositeEdge l k)).1 ≠ l := by
    by_contra! h
    let g (i : Fin 3) := (f (d.oppositeEdge l i)).2
    have inj : Function.Injective g := fun i j eq => d.opposite_injective l (f.injective (Prod.ext ((h i).trans (h j).symm) eq))
    have bound := Fintype.card_le_of_injective g inj
    simp at bound
  choose index avoid using free
  let own (x : V) : d.High := if h : d.small x then d.corners ⟨x,h⟩ (index ⟨x,h⟩) else ⟨x,h⟩
  have high (x : d.High) : own x.val = x := by simp [own,x.property]
  have low (l : d.Low) : own l.val = d.corners l (index l) := by simp [own,l.property]
  have incident {x : V} (h : x ≠ (own x).val) : J.Adj x (own x).val := by
    by_cases hx : d.small x
    · let l : d.Low := ⟨x,hx⟩
      rw [show own x = _ from low l]
      exact d.corner_adj l (index l)
    · exact (h (by simp [own,hx])).elim
  apply planarMinorClosure _ J pl
  refine ⟨fun a => {x | own x = a},?_,?_,?_⟩
  · intro a
    let root : {x // own x=a} := ⟨a.val,high a⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨root,fun x => ?_⟩
    by_cases eq : x.val=a.val
    · exact (show x=root from Subtype.ext eq) ▸ .refl _
    · have edge := incident (x:=x.val) (by rwa [x.property])
      rw [x.property] at edge
      exact (show (J.induce {x | own x=a}).Adj root x from edge.symm).reachable
  · intro a b ne
    exact Set.disjoint_left.mpr (fun _ ha hb => ne (ha.symm.trans hb))
  · intro a b ab
    let e := (⟨s(a,b),ab⟩ : d.aux.edgeSet)
    let l := (f e).1
    obtain ⟨i,hi⟩ := hf e
    have different : index l ≠ i := fun h => avoid l (by rw [h,hi])
    have mem := (d.opposite_mem l i (index l)).mpr different
    rw [hi,←low] at mem
    obtain ⟨al,lb⟩ := (d.opposite_range l ab).mp (hf e)
    rcases Sym2.mem_iff.mp mem with h|h
    · exact ⟨l.val,h,b.val,high b,lb⟩
    · exact ⟨a.val,high a,l.val,h,al⟩

end PlanarWL.Article.CubicSide
