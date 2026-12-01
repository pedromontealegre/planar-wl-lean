import PlanarWL.PolygonJordan

/-! Índices de cadenas poligonales abiertas y de los dos arcos del contorno
entre los extremos del primer camino. Se permite que la cadena repita vértices. -/

namespace PlanarWL.Tutte.DiskPaths

open Set Filter PolygonSeparation
open scoped Topology
noncomputable section

def partTrace (v : ℕ → Plane) (s t : ℕ) : Set Plane :=
  {x | ∃ h, s ≤ h ∧ h < t ∧ x ∈ segment ℝ (v h) (v (h+1))}

def partIndex (v : ℕ → Plane) (s t : ℕ) (z : Plane) : ℤ :=
  ∑ h ∈ Finset.Ico s t, sideIndex (v h) (v (h+1)) z

theorem partIndex_change (v : ℕ → Plane) {s t : ℕ} (st : s ≤ t) {z : Plane}
    (regular : ∀ h, s ≤ h → h < t → (v h).1 ≠ (v (h+1)).1)
    (off : z ∉ partTrace v s t) : ∀ᶠ w in 𝓝 z,
    partIndex v s t w - partIndex v s t z = endpointChange (v s) z w - endpointChange (v t) z w := by
  induction t, st using Nat.le_induction with
  | base => simp [partIndex]
  | succ t st ih =>
    have prev := ih (fun h lo hi => regular h lo (by omega))
      (fun ⟨h,lo,hi,on⟩ => off ⟨h,lo,by omega,on⟩)
    have last := sideIndex_change (regular t st (by omega)) (fun on => off ⟨t,st,by omega,on⟩)
    filter_upwards [prev,last] with w hp hl
    simp only [partIndex,Finset.sum_Ico_succ_top st] at hp ⊢
    omega

variable {n : ℕ} [NeZero n]

abbrev rimPoints (u : ZMod n → Plane) (h : ℕ) := u (h : ZMod n)

def otherTrace (u : ZMod n → Plane) (i k : ZMod n) :=
  partTrace (rimPoints u) 0 i.val ∪ partTrace (rimPoints u) k.val n

def otherIndex (u : ZMod n → Plane) (i k : ZMod n) (z : Plane) :=
  partIndex (rimPoints u) 0 i.val z + partIndex (rimPoints u) k.val n z

theorem part_plus_other (u : ZMod n → Plane) {i k : ZMod n} (ik : i.val ≤ k.val) (z : Plane) :
    partIndex (rimPoints u) i.val k.val z + otherIndex u i k z = crossingIndex u z := by
  let f (h : ℕ) := sideIndex (rimPoints u h) (rimPoints u (h+1)) z
  have first := Finset.sum_Ico_consecutive f (Nat.zero_le i.val) ik
  have second := Finset.sum_Ico_consecutive f (Nat.zero_le k.val) k.val_lt.le
  have full : (∑ h ∈ Finset.Ico 0 n, f h) = crossingIndex u z := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range f n, crossingIndex_eq_sum]
    let e : Fin n ≃ ZMod n :=
      ⟨fun j => (j.val : ZMod n), fun j => ⟨j.val,j.val_lt⟩,
       fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt), ZMod.natCast_zmod_val⟩
    apply Fintype.sum_equiv e
    intro j
    simp [e, f, rimPoints]
  change (∑ h ∈ Finset.Ico i.val k.val, f h) +
    ((∑ h ∈ Finset.Ico 0 i.val, f h) + ∑ h ∈ Finset.Ico k.val n, f h) = _
  omega

omit [NeZero n] in
theorem rimPart_subset_trace (u : ZMod n → Plane) (s t : ℕ) :
    partTrace (rimPoints u) s t ⊆ boundaryTrace u id := by
  rintro x ⟨h,_,_,on⟩
  exact mem_trace.mpr ⟨h,by simpa only [rimPoints,Nat.cast_add,Nat.cast_one,edgeSegment] using on⟩

omit [NeZero n] in
theorem other_subset_trace (u : ZMod n → Plane) (i k : ZMod n) :
    otherTrace u i k ⊆ boundaryTrace u id :=
  union_subset (rimPart_subset_trace ..) (rimPart_subset_trace ..)

theorem otherIndex_change {u : ZMod n → Plane} (regular : ∀ h, (u h).1 ≠ (u (h+1)).1)
    (i k : ZMod n) {z : Plane} (off : z ∉ otherTrace u i k) : ∀ᶠ w in 𝓝 z,
    otherIndex u i k w - otherIndex u i k z = endpointChange (u k) z w - endpointChange (u i) z w := by
  have reg (h : ℕ) : (rimPoints u h).1 ≠ (rimPoints u (h+1)).1 := by simpa [rimPoints] using regular h
  have first := partIndex_change (rimPoints u) (Nat.zero_le i.val) (fun h _ _ => reg h)
    (fun on => off (Or.inl on))
  have last := partIndex_change (rimPoints u) k.val_lt.le (fun h _ _ => reg h)
    (fun on => off (Or.inr on))
  filter_upwards [first,last] with w hf hl
  simp only [rimPoints,Nat.cast_zero,ZMod.natCast_self,ZMod.natCast_zmod_val] at hf hl
  unfold otherIndex
  omega

omit [NeZero n] in
private theorem vertex_on_side {u : ZMod n → Plane} (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {v : ZMod n} {h : ℕ} (hn : h < n)
    (on : u v ∈ segment ℝ (rimPoints u h) (rimPoints u (h+1))) :
    v.val = h ∨ (v.val = h+1 ∧ h+1 < n) ∨ (v.val = 0 ∧ h+1 = n) := by
  have ends : v = (h : ZMod n) ∨ v = ((h+1 : ℕ) : ZMod n) := by
    by_contra! miss
    apply no_vertex_in_edge draw (step_adj size (h : ZMod n)) v
    simpa only [rimPoints,Nat.cast_add,Nat.cast_one] using
      mem_openSegment_of_ne_left_right (draw.1.ne miss.1.symm) (draw.1.ne miss.2.symm) on
  rcases ends with rfl|rfl
  · exact Or.inl (ZMod.val_natCast_of_lt hn)
  · by_cases last : h+1 = n
    · exact Or.inr (Or.inr ⟨by simp [last],last⟩)
    · have lt : h+1 < n := by omega
      exact Or.inr (Or.inl ⟨ZMod.val_natCast_of_lt lt,lt⟩)

private theorem vertex_on_part {u : ZMod n → Plane} (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {i k v : ZMod n} (on : u v ∈ partTrace (rimPoints u) i.val k.val) : i.val ≤ v.val ∧ v.val ≤ k.val := by
  obtain ⟨h,lo,hi,edge⟩ := on
  have ends := vertex_on_side size draw (hi.trans k.val_lt) edge
  have := k.val_lt
  omega

private theorem vertex_on_other {u : ZMod n → Plane} (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {i k v : ZMod n} (on : u v ∈ otherTrace u i k) : v.val ≤ i.val ∨ k.val ≤ v.val := by
  rcases on with ⟨h,_,hi,edge⟩|⟨h,lo,hi,edge⟩
  · have ends := vertex_on_side size draw (hi.trans i.val_lt) edge
    omega
  · have ends := vertex_on_side size draw hi edge
    omega

/-- Los dos arcos cerrados sólo se encuentran en sus dos extremos. -/
theorem arcs_meet_at_ends {u : ZMod n → Plane} (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {i k : ZMod n} {x : Plane} (hp : x ∈ partTrace (rimPoints u) i.val k.val) (hq : x ∈ otherTrace u i k) :
    x = u i ∨ x = u k := by
  by_cases vertex : x ∈ range u
  · obtain ⟨v,rfl⟩ := vertex
    obtain ⟨lo,hi⟩ := vertex_on_part size draw hp
    rcases vertex_on_other size draw hq with left|right
    · exact Or.inl (congrArg u (ZMod.val_injective n (le_antisymm left lo)))
    · exact Or.inr (congrArg u (ZMod.val_injective n (le_antisymm hi right)))
  obtain ⟨h,lo,hi,edge⟩ := hp
  have miss (v) : u v ≠ x := fun eq => vertex ⟨v,eq⟩
  have interiorH : x ∈ openSegment ℝ (u (h : ZMod n)) (u ((h : ZMod n)+1)) := by
    simpa only [rimPoints,Nat.cast_add,Nat.cast_one] using
      mem_openSegment_of_ne_left_right (miss _) (miss _) edge
  have disjoint (s : ℕ) (sn : s < n) (ne : h ≠ s)
      (on : x ∈ segment ℝ (rimPoints u s) (rimPoints u (s+1))) : False := by
    have diff : (h : ZMod n) ≠ (s : ZMod n) := fun eq => ne (by
      simpa only [ZMod.val_natCast_of_lt (hi.trans k.val_lt),ZMod.val_natCast_of_lt sn] using congrArg ZMod.val eq)
    apply interior_off_other size draw interiorH diff
    simpa only [edgeSegment,rimPoints,Nat.cast_add,Nat.cast_one] using on
  rcases hq with ⟨s,_,lt,on⟩|⟨s,le,sn,on⟩
  · exact (disjoint s (lt.trans i.val_lt) (by omega) on).elim
  · exact (disjoint s sn (by omega) on).elim

theorem alternating_arc_membership {u : ZMod n → Plane} (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {i j k l : ZMod n} (ij : i.val < j.val) (jk : j.val < k.val) (kl : k.val < l.val) :
    u j ∈ partTrace (rimPoints u) i.val k.val ∧ u j ∉ otherTrace u i k ∧
      u l ∉ partTrace (rimPoints u) i.val k.val := by
  refine ⟨⟨j.val,ij.le,jk,?_⟩,fun h => ?_, fun h => ?_⟩
  · simpa only [rimPoints,ZMod.natCast_zmod_val] using left_mem_segment ℝ (rimPoints u j.val) (rimPoints u (j.val+1))
  · have := vertex_on_other size draw h
    omega
  · have := vertex_on_part size draw h
    omega

end
end PlanarWL.Tutte.DiskPaths
