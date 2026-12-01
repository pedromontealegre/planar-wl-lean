import PlanarWL.RingContacts

namespace PlanarWL.Article

open Matrix PolyhedralPins
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

/-- Los dos contornos grandes, con un intermedio por haz en cada uno. -/
structure RingContours (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)) where
  mid : Bool × ZMod n ≃ (SimpleGraph.cycleGraph n).edgeSet × Fin 2
  endpoints : ∀ s i, (mid (s,i)).1.val = s((ZMod.finEquiv n).symm i,(ZMod.finEquiv n).symm (i+1))
  side : ∀ s i t j, ringLink G o.marks (o.midVertex (mid (s,i))) (o.midVertex (mid (t,j))) → s=t
  noncrossing : ∀ s (a b c d : ZMod n), a.val < b.val → b.val < c.val → c.val < d.val →
    ringClass G o.marks (o.midVertex (mid (s,a))) (o.midVertex (mid (s,c))) →
    ringClass G o.marks (o.midVertex (mid (s,b))) (o.midVertex (mid (s,d))) →
    ringClass G o.marks (o.midVertex (mid (s,a))) (o.midVertex (mid (s,b)))

variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)}


variable (d : RingContours o)

def RingContours.pin (s : Bool) (i : ZMod n) := o.midVertex (d.mid (s,i))

theorem RingContours.pin_inj {s t : Bool} {i j : ZMod n} (h : d.pin s i = d.pin t j) :
    (s,i) = (t,j) := d.mid.injective (Sum.inr.inj (o.vertex.injective h))

theorem RingContours.is_mid (marks : o.matchesSubdivision o.marks) (v : V) :
    o.marks.middle (profile G v v) ↔ ∃ s i, d.pin s i = v := by
  rw [marks.2.1]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨⟨s,i⟩,rfl⟩ := d.mid.surjective w
    exact ⟨s,i,h⟩
  · rintro ⟨s,i,h⟩
    exact ⟨_,h⟩

theorem RingContours.walk (marks : o.matchesSubdivision o.marks) {s i v}
    (h : ringClass G o.marks (d.pin s i) v) :
    (∃ j, d.pin s j = v) ∧ ringClass G o.marks v (d.pin s i) := by
  induction h with
  | refl => exact ⟨⟨i,rfl⟩,.refl⟩
  | @tail x y _ link ih =>
    obtain ⟨⟨j,rfl⟩,back⟩ := ih
    obtain ⟨t,l,rfl⟩ := (d.is_mid marks _).mp link.1
    have st := d.side s j t l link
    subst t
    have hw := (o.ring_link_iff marks _ _).mp link
    have reverse := (o.ring_link_iff marks _ _).mpr ⟨hw.1.symm,hw.2.symm⟩
    exact ⟨⟨l,rfl⟩,back.head reverse⟩

def RingContours.partition (marks : o.matchesSubdivision o.marks) (s : Bool) : Setoid (ZMod n) where
  r i j := ringClass G o.marks (d.pin s i) (d.pin s j)
  iseqv := ⟨fun _ => .refl,fun h => (d.walk marks h).2,fun h g => h.trans g⟩

private theorem RingContours.pair_counts (marks : o.matchesSubdivision o.marks) (s : Bool) (i j : ZMod n)
    (size : 3 ≤ n) :
    let E : Matrix V V ℕ := fun x y => if ringClass G o.marks x y then 1 else 0
    let I : Matrix V V ℕ := fun x y => if o.marks.middle (profile G x x) ∧
      o.marks.corner (profile G y y) ∧ o.marks.incident (profile G x y) then 1 else 0
    (E*I) (d.pin s i) (o.ringCorner j) = branchIncidence (d.partition marks s) i j := by
  classical
  have on : o.marks.corner (profile G (o.ringCorner j) (o.ringCorner j)) := (o.ring_marked marks _).mpr ⟨_,rfl⟩
  have one : (1 : ZMod n) ≠ 0 := by
    haveI : Fact (1 < n) := ⟨by omega⟩
    intro eq
    have val := congrArg ZMod.val eq
    simp [ZMod.val_one] at val
  have diff : d.pin s j ≠ d.pin s (j-1) := fun eq =>
    one (sub_eq_self.mp (congrArg Prod.snd (d.pin_inj eq)).symm)
  let P : V → Prop := fun z => ringClass G o.marks (d.pin s i) z
  let Q : V → Prop := fun z => o.marks.middle (profile G z z) ∧ o.marks.corner (profile G (o.ringCorner j) (o.ringCorner j)) ∧
    o.marks.incident (profile G z (o.ringCorner j))
  let term (v : V) : ℕ := (if P v then 1 else 0) * (if Q v then 1 else 0)
  have incidence (t : Bool) (k : ZMod n) : Q (d.pin t k) ↔ j=k ∨ j=k+1 := by
    change o.marks.middle (profile G (d.pin t k) (d.pin t k)) ∧ o.marks.corner (profile G (o.ringCorner j) (o.ringCorner j)) ∧ _ ↔ _
    have marked : o.marks.middle (profile G (d.pin t k) (d.pin t k)) := o.middle_at marks _
    rw [and_iff_right marked,and_iff_right on]
    change o.marks.incident (profile G (o.vertex (.inr (d.mid (t,k)))) (o.vertex (.inl ((ZMod.finEquiv n).symm j)))) ↔ _
    rw [marks.2.2,d.endpoints,Sym2.mem_iff]
    exact or_congr (ZMod.finEquiv n).symm.injective.eq_iff (ZMod.finEquiv n).symm.injective.eq_iff
  have restrict : (∑ v ∈ ({d.pin s j,d.pin s (j-1)} : Finset V), term v) = ∑ v, term v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ away
    by_cases hv : P v
    · obtain ⟨k,rfl⟩ := (d.walk marks hv).1
      have no : ¬ Q (d.pin s k) := by
        intro q
        rcases (incidence s k).mp q with e | e
        · exact away (Finset.mem_insert.mpr (Or.inl (congrArg (d.pin s) e.symm)))
        · exact away (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg (d.pin s) (by rw [e,add_sub_cancel_right])))))
      simp [term,no]
    · simp [term,hv]
  change (∑ v, term v) = _
  rw [← restrict,Finset.sum_pair diff]
  have here := (incidence s j).mpr (Or.inl rfl)
  have prev := (incidence s (j-1)).mpr (Or.inr (sub_add_cancel ..).symm)
  simp [term,here,prev,branchIncidence,RingContours.partition,P]

/-- La igualdad de valencias se usa una sola vez. Basta una clase con dos
intermedios distintos para que todas las clases tengan al menos dos. -/
private theorem RingContours.multiple (marks : o.matchesSubdivision o.marks) (size : 3 ≤ n)
    (witness : ∃ x y : V, x ≠ y ∧ ringLink G o.marks x y) (s : Bool) (i : ZMod n) :
    ∃ j, i ≠ j ∧ (d.partition marks s).r i j := by
  classical
  obtain ⟨x,y,ne,link⟩ := witness
  have xmid : o.marks.middle (profile G x x) := by
    by_contra h
    have zero : outsideBundle G o.marks x y = 0 := by simp [outsideBundle,indicator,h]
    exact (not_lt_of_ge zero.le) link.2
  obtain ⟨t,k,rfl⟩ := (d.is_mid marks _).mp xmid
  let C (u : V) := Finset.univ.filter (ringClass G o.marks u)
  have self (v : V) : v ∈ C v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
  have others : y ∈ C (d.pin t k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.single link⟩
  have two := Finset.one_lt_card.mpr ⟨d.pin t k,self _,y,others,ne⟩
  have count : (C (d.pin t k)).card = (C (d.pin s i)).card :=
    o.ring_class_sizes size (d.mid (t,k)) (d.mid (s,i))
  change 1 < (C (d.pin t k)).card at two
  rw [count] at two
  obtain ⟨z,hz,diff⟩ := Finset.exists_mem_ne two (d.pin s i)
  have path := (Finset.mem_filter.mp hz).2
  obtain ⟨j,rfl⟩ := (d.walk marks path).1
  exact ⟨j,fun eq => diff (congrArg (d.pin s) eq.symm),path⟩

/-- Los dos bloques del artículo. La hipótesis topológica solo describe
los contornos y el no cruce. El tamaño de los bloques se deduce en Lean. -/
theorem RingContours.classes (marks : o.matchesSubdivision o.marks) (size : 3 ≤ n)
    (witness : ∃ x y : V, x ≠ y ∧ ringLink G o.marks x y) (s t : Bool) (i j : ZMod n) :
    ringClass G o.marks (d.pin s i) (d.pin t j) ↔ s=t := by
  constructor
  · intro path
    obtain ⟨k,h⟩ := (d.walk marks path).1
    exact congrArg Prod.fst (d.pin_inj h)
  · rintro rfl
    apply ring_block_fills_face (d.partition marks s) (d.noncrossing s) (d.multiple marks size witness s) _ i j
    intro u
    rw [← d.pair_counts marks s u u size,← d.pair_counts marks s u (u+1) size]
    let w := d.mid (s,u)
    exact o.ring_endpoint_counts marks w (d.endpoints s u ▸ Sym2.mem_mk_left ..) (d.endpoints s u ▸ Sym2.mem_mk_right ..)

end PlanarWL.Article
