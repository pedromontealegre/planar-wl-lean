import PlanarWL.OneColorRectification
import PlanarWL.OneColorCubicFlags

/-! Detección de cuadrados y pentágonos que pasan por una arista en
el caso de un triángulo por arista (lema 10 aplicado en el lema 14). -/

namespace PlanarWL.Article
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V}

namespace ShortRim
variable {p : ℕ} [NeZero p]

def OnEdge (r : ShortRim J p) (a b : V) := r.corner 0=a ∧ r.corner 1=b

omit [Fintype V] [NeZero p] in
theorem swap_on {a b : V} (r : ShortRim J p) (h : r.OnEdge a b) :
    ∃ t : ShortRim J p, t.OnEdge b a := by
  refine ⟨(r.shift 1).reverse,?_⟩
  change r.corner (-0+1)=b ∧ r.corner (-1+1)=a
  simpa using And.intro h.2 h.1

end ShortRim

namespace UniqueTriangles
variable (d : UniqueTriangles J)

include d in
theorem common_unique {a b u v : V} (ab : J.Adj a b) (au : J.Adj a u) (bu : J.Adj b u)
    (av : J.Adj a v) (bv : J.Adj b v) : u=v := by
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp (d.one ab)
  exact congrArg Subtype.val ((hz ⟨u,au,bu⟩).trans (hz ⟨v,av,bv⟩).symm)

include d in
theorem square_rim (e : ZMod 4 ↪ V) (step : ∀ i, J.Adj (e i) (e (i+1))) : ∃ r : ShortRim J 4, r.corner=e := by
  refine ⟨⟨e,step,?_⟩,rfl⟩
  intro i j edge
  by_contra! away
  have indices : ∀ i j : ZMod 4, i ≠ j → j ≠ i+1 → i ≠ j+1 →
      ∃ u v, u ≠ v ∧ (u=i+1 ∨ i=u+1) ∧ (u=j+1 ∨ j=u+1) ∧ (v=i+1 ∨ i=v+1) ∧ (v=j+1 ∨ j=v+1) := by decide
  have adj {a b : ZMod 4} : b=a+1 ∨ a=b+1 → J.Adj (e a) (e b) := by
    rintro (rfl|rfl); exact step _; exact (step _).symm
  obtain ⟨u,v,ne,iu,ju,iv,jv⟩ := indices i j (fun h => edge.ne (congrArg _ h)) away.1 away.2
  exact ne (e.injective (d.common_unique edge (adj iu) (adj ju) (adj iv) (adj jv)))

omit [Fintype V] in
theorem pentagon_rim (ns : NoSquare J) (e : ZMod 5 ↪ V) (step : ∀ i, J.Adj (e i) (e (i+1))) :
    ∃ r : ShortRim J 5, r.corner=e := by
  refine ⟨⟨e,step,?_⟩,rfl⟩
  intro i j edge
  by_contra! away
  have indices : ∀ i j : ZMod 5, i ≠ j → j ≠ i+1 → i ≠ j+1 →
      ∃ u v, i ≠ u ∧ j ≠ v ∧ (u=j+1 ∨ j=u+1) ∧ (v=u+1 ∨ u=v+1) ∧ (i=v+1 ∨ v=i+1) := by decide
  have adj {a b : ZMod 5} : b=a+1 ∨ a=b+1 → J.Adj (e a) (e b) := by
    rintro (rfl|rfl); exact step _; exact (step _).symm
  obtain ⟨u,v,iu,jv,ju,uv,vi⟩ := indices i j (fun h => edge.ne (congrArg _ h)) away.1 away.2
  exact ns edge (adj ju) (adj uv) (adj vi) (e.injective.ne iu) (e.injective.ne jv)

include d in
theorem make_square {a b u z : V} (ab : J.Adj a b) (bu : J.Adj b u) (uz : J.Adj u z) (za : J.Adj z a)
    (au : a ≠ u) (bz : b ≠ z) : ∃ r : ShortRim J 4, r.OnEdge a b := by
  let t : Fin 4 → V := ![a,b,u,z]
  have inj : Function.Injective t := by
    have h1 := ab.ne; have h2 := bu.ne; have h3 := uz.ne; have h4 := za.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [t,eq_comm]
  let e : ZMod 4 ↪ V := ⟨t,inj⟩
  have step (i : ZMod 4) : J.Adj (e i) (e (i+1)) := by
    change Fin 4 at i
    fin_cases i <;> first | exact ab | exact bu | exact uz | exact za
  obtain ⟨r,eq⟩ := d.square_rim e step
  exact ⟨r,by rw [ShortRim.OnEdge,eq]; exact ⟨rfl,rfl⟩⟩

include d in
theorem square_transfer (one : OneEdgeColor J) (r : ShortRim J 4) {x y : V} (xy : J.Adj x y) :
    ∃ s : ShortRim J 4, s.OnEdge x y := by
  classical
  let a := r.corner 0
  let b := r.corner 1
  let z := r.corner 3
  have ab : J.Adj a b := r.step 0
  have az : J.Adj a z := (r.step 3).symm
  have bz : b ≠ z := r.corner.injective.ne (by decide)
  have move {u v : V} (uv : J.Adj u v) (h : profile (uncolored J) a b = profile (uncolored J) u v) :
      ∃ s : ShortRim J 4, s.OnEdge u v := by
    obtain ⟨σ,hs⟩ := match_witnesses h
    have uz := (adj_of_atom (profile_atom (hs z).1)).mp az
    have zv := Ne.symm ((profile_diagonal (hs z).2).not.mp bz.symm)
    let A := {k : V // J.Adj z k ∧ J.Adj k b}
    let B := {k : V // J.Adj (σ z) k ∧ J.Adj k v}
    let f : A ≃ B := OneEdgeColor.commonEquiv (hs z).2
    let a' : A := ⟨a,az.symm,ab⟩
    let w' : A := ⟨r.corner 2,(r.step 2).symm,(r.step 1).symm⟩
    have ne : f a' ≠ f w' := f.injective.ne (fun e => (by decide : (0:ZMod 4) ≠ 2)
      (r.corner.injective (congrArg Subtype.val e)))
    letI : Nontrivial B := ⟨⟨_,_,ne⟩⟩
    obtain ⟨k,nk⟩ := exists_ne (⟨u,uz.symm,uv⟩ : B)
    exact d.make_square uv k.property.2.symm k.property.1.symm uz.symm (fun eq => nk (Subtype.ext eq.symm)) zv
  rcases one.compare xy ab with h|h
  · exact move xy h
  · obtain ⟨s,hs⟩ := move xy.symm h
    exact s.swap_on hs

def leg (J : SimpleGraph V) (a j : V) := a ≠ j ∧ ¬J.Adj a j ∧ ∃ v, J.Adj a v ∧ J.Adj v j

theorem leg_profile {a b x y : V} (eq : profile (uncolored J) a b = profile (uncolored J) x y) :
    leg J a b ↔ leg J x y := by
  let σ := OneEdgeColor.commonEquiv eq
  apply and_congr (profile_diagonal eq).not
  apply and_congr (adj_of_atom (profile_atom eq)).not
  exact ⟨fun ⟨v,h⟩ => ⟨_,(σ ⟨v,h⟩).property⟩,fun ⟨v,h⟩ => ⟨_,(σ.symm ⟨v,h⟩).property⟩⟩

noncomputable def candidates (J : SimpleGraph V) (a b : V) : Finset V :=
  Finset.univ.filter fun j => leg J a j ∧ leg J b j

private theorem candidate_count {a b x y : V} (eq : profile (uncolored J) a b = profile (uncolored J) x y) :
    (candidates J a b).card = (candidates J x y).card := by
  obtain ⟨σ,hs⟩ := match_witnesses eq
  let e : ↥(candidates J a b) ≃ ↥(candidates J x y) := σ.subtypeEquiv fun z => by
    simp only [candidates,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr (leg_profile (hs z).1) (leg_profile (profile_reverse (hs z).2))
  simpa only [Fintype.card_coe] using Fintype.card_congr e

noncomputable def otherNeighbors (J : SimpleGraph V) (a b z : V) := ((J.neighborFinset z).erase a).erase b

include d in
theorem other_count {a b z : V} (ab : J.Adj a b) (az : J.Adj a z) (bz : J.Adj b z) :
    (otherNeighbors J a b z).card = 2 := by
  rw [otherNeighbors,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.ne.symm,(J.mem_neighborFinset _ _).mpr bz.symm⟩),
    Finset.card_erase_of_mem ((J.mem_neighborFinset _ _).mpr az.symm),J.card_neighborFinset_eq_degree,d.reg]

include d in
theorem other_subset {a b z : V} (ab : J.Adj a b) (az : J.Adj a z) (bz : J.Adj b z) :
    otherNeighbors J a b z ⊆ candidates J a b := by
  intro j h
  obtain ⟨jb,ja,zj⟩ : j ≠ b ∧ j ≠ a ∧ J.Adj z j := by simpa [otherNeighbors] using h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨ja.symm,fun aj => jb (d.common_unique az aj zj ab bz.symm),
    z,az,zj⟩,⟨jb.symm,fun bj => ja (d.common_unique bz bj zj ab.symm az.symm),z,bz,zj⟩⟩

omit [Fintype V] in
theorem unique_common_of_noSquare (ns : NoSquare J) {a b u v : V} (ab : a ≠ b)
    (au : J.Adj a u) (ub : J.Adj u b) (av : J.Adj a v) (vb : J.Adj v b) : u=v :=
  by_contra fun ne => ns au ub vb.symm av.symm ab ne

include d in
theorem pentagon_lower (ns : NoSquare J) (r : ShortRim J 5) : 3 ≤ (candidates J (r.corner 0) (r.corner 1)).card := by
  classical
  let a := r.corner 0; let b := r.corner 1; let j := r.corner 3
  have ab : J.Adj a b := r.step 0
  obtain ⟨z,_⟩ := Fintype.card_eq_one_iff.mp (d.one ab)
  let D := otherNeighbors J a b z.val
  have ne {i k : ZMod 5} (h : i ≠ k) := r.corner.injective.ne h
  have noedge {i k : ZMod 5} (h : ¬(k=i+1 ∨ i=k+1)) := fun adj => h (r.induced i k adj)
  have cand : j ∈ candidates J a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨ne (by decide),noedge (by decide),r.corner 4,(r.step 4).symm,(r.step 3).symm⟩,
    ⟨ne (by decide),noedge (by decide),r.corner 2,r.step 1,r.step 2⟩⟩
  have away : j ∉ D := by
    intro h
    have zj := (J.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hi := unique_common_of_noSquare ns (ne (by decide : (0:ZMod 5) ≠ 3)) z.property.1 zj (r.step 4).symm (r.step 3).symm
    have hj := unique_common_of_noSquare ns (ne (by decide : (1:ZMod 5) ≠ 3)) z.property.2 zj (r.step 1) (r.step 2)
    exact ne (by decide : (4:ZMod 5) ≠ 2) (hi.symm.trans hj)
  have count := Finset.card_le_card (Finset.insert_subset cand (d.other_subset ab z.property.1 z.property.2))
  rw [Finset.card_insert_of_not_mem away,d.other_count ab z.property.1 z.property.2] at count
  exact count

include d in
private theorem pentagon_if_candidates (ns : NoSquare J) {a b : V} (ab : J.Adj a b) (large : 3 ≤ (candidates J a b).card) :
    ∃ r : ShortRim J 5, r.OnEdge a b := by
  classical
  obtain ⟨z,_⟩ := Fintype.card_eq_one_iff.mp (d.one ab)
  let D := otherNeighbors J a b z.val
  have card : D.card=2 := d.other_count ab z.property.1 z.property.2
  obtain ⟨j,hj,off⟩ := Finset.exists_mem_not_mem_of_card_lt_card (show D.card < (candidates J a b).card by omega)
  obtain ⟨⟨aj,na,v,av,vj⟩,bj,nb,u,bu,uj⟩ := (Finset.mem_filter.mp hj).2
  have diff : u ≠ v := by
    intro eq
    have same := d.common_unique ab (eq ▸ av) bu z.property.1 z.property.2
    exact off (Finset.mem_erase.mpr ⟨bj.symm,Finset.mem_erase.mpr ⟨aj.symm,(J.mem_neighborFinset _ _).mpr (same ▸ uj)⟩⟩)
  let t : Fin 5 → V := ![a,b,u,j,v]
  have inj : Function.Injective t := by
    have h1 := ab.ne; have h2 := bu.ne; have h3 := uj.ne; have h4 := vj.ne; have h5 := av.ne
    have au : a ≠ u := fun h => na (h ▸ uj)
    have bv : b ≠ v := fun h => nb (h ▸ vj)
    intro i k h
    fin_cases i <;> fin_cases k <;> first | rfl |
      exfalso; first | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h3 h | exact h3 h.symm | exact h4 h | exact h4 h.symm | exact h5 h | exact h5 h.symm | exact aj h | exact aj h.symm | exact bj h | exact bj h.symm | exact diff h | exact diff h.symm | exact au h | exact au h.symm | exact bv h | exact bv h.symm
  let e : ZMod 5 ↪ V := ⟨t,inj⟩
  have steps (i : ZMod 5) : J.Adj (e i) (e (i+1)) := by
    change Fin 5 at i
    fin_cases i <;> first | exact ab | exact bu | exact uj | exact vj.symm | exact av.symm
  obtain ⟨r,eq⟩ := pentagon_rim ns e steps
  exact ⟨r,by rw [ShortRim.OnEdge,eq]; exact ⟨rfl,rfl⟩⟩

include d in
theorem pentagon_transfer (one : OneEdgeColor J) (ns : NoSquare J) (r : ShortRim J 5) {x y : V} (xy : J.Adj x y) :
    ∃ s : ShortRim J 5, s.OnEdge x y := by
  have lower := d.pentagon_lower ns r
  rcases one.compare xy (r.step 0) with h|h
  · exact d.pentagon_if_candidates ns xy ((candidate_count h) ▸ lower)
  · obtain ⟨s,hs⟩ := d.pentagon_if_candidates ns xy.symm ((candidate_count h) ▸ lower)
    exact s.swap_on hs

end UniqueTriangles
end PlanarWL.Article
