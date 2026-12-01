import PlanarWL.PolygonJordanCharts

/-! La traza de un ciclo dibujado es cerrada, conexa y admite cartas en
cada punto. Un cambio lineal puede separar las abscisas de los extremos
de todas las aristas a la vez. -/

namespace PlanarWL.Tutte.PolygonSeparation

open Set Filter
open scoped Topology

variable {n : ℕ} [NeZero n] {u : ZMod n → Plane}

abbrev edgeSegment (u : ZMod n → Plane) (i : ZMod n) := segment ℝ (u i) (u (i + 1))

omit [NeZero n] in
theorem mem_trace {z : Plane} : z ∈ boundaryTrace u id ↔ ∃ i, z ∈ edgeSegment u i :=
  Set.mem_iUnion

theorem trace_closed (u : ZMod n → Plane) : IsClosed (boundaryTrace u id) :=
  isClosed_iUnion_of_finite (fun _ => closed_segment _ _)

theorem trace_connected (u : ZMod n → Plane) : IsConnected (boundaryTrace u id) := by
  apply IsConnected.iUnion_of_reflTransGen (fun i =>
    ⟨⟨u i, left_mem_segment ℝ _ _⟩, (convex_segment _ _).isPreconnected⟩)
  intro i j
  have walk (k : ℕ) : Relation.ReflTransGen
      (fun l m => (edgeSegment u l ∩ edgeSegment u m).Nonempty) i (i + k) := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Nat.cast_succ, ←add_assoc]
      exact ih.tail ⟨u (i + k + 1), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  simpa using walk (j - i).val

omit [NeZero n] in
theorem step_adj (size : 3 ≤ n) (i : ZMod n) : (polygonGraph n).Adj i (i + 1) := by
  refine ⟨fun eq => ?_, Or.inl rfl⟩
  have hz : (1 : ZMod n) = 0 := by linear_combination -eq
  have small := Nat.le_of_dvd (by decide : 0 < 1) ((ZMod.natCast_zmod_eq_zero_iff_dvd 1 n).mp (by simpa using hz))
  omega

omit [NeZero n] in
private theorem distinct_edges (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    {i j : ZMod n} (ne : i ≠ j) :
    Disjoint (openSegment ℝ (u i) (u (i + 1))) (openSegment ℝ (u j) (u (j + 1))) := by
  apply draw.2.2 _ _ _ _ (step_adj size i) (step_adj size j) (fun h => ne h.1)
  rintro ⟨back, fwd⟩
  have hz : (2 : ZMod n) = 0 := by linear_combination fwd - back
  have small := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 n).mp hz)
  omega

omit [NeZero n] in
theorem interior_off_other {i j : ZMod n} {x : Plane} (size : 3 ≤ n)
    (draw : Drawing (polygonGraph n) u) (inside : x ∈ openSegment ℝ (u i) (u (i + 1))) (ne : i ≠ j) :
    x ∉ edgeSegment u j := by
  intro h
  have off (k) : u k ≠ x := fun eq => no_vertex_in_edge draw (step_adj size i) k (eq ▸ inside)
  exact Set.disjoint_left.mp (distinct_edges size draw ne) inside
    (mem_openSegment_of_ne_left_right (off _) (off _) h)

private theorem eventually_avoid {x : Plane} (P : ZMod n → Prop)
    (away : ∀ i, P i → x ∉ edgeSegment u i) :
    ∀ᶠ z in 𝓝 x, ∀ i, P i → z ∉ edgeSegment u i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : P i
  · filter_upwards [(closed_segment _ _).isOpen_compl.mem_nhds (away i hi)] with z hz
    exact fun _ => hz
  · exact .of_forall (fun _ h => (hi h).elim)

theorem trace_flat (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    (regular : ∀ i, (u i).1 ≠ (u (i + 1)).1) (x : Plane) (hx : x ∈ boundaryTrace u id) :
    FlatAt (boundaryTrace u id) x := by
  by_cases vertex : x ∈ Set.range u
  · obtain ⟨i, rfl⟩ := vertex
    have prev : i - 1 + 1 = i := sub_add_cancel _ _
    have ip : i - 1 ≠ i := by simpa [prev] using (step_adj size (i - 1)).1
    have disj := distinct_edges size draw ip
    rw [prev, openSegment_symm ℝ (u (i - 1)) (u i)] at disj
    apply flat_corner (draw.1.ne ip) (draw.1.ne (step_adj size i).1.symm) disj
    have avoid := eventually_avoid (u := u) (x := u i) (fun j => j ≠ i - 1 ∧ j ≠ i) (by
      rintro j ⟨hp, hi⟩ h
      have hj : j + 1 ≠ i := by
        intro eq
        exact hp (by rw [←eq]; abel)
      exact no_vertex_in_edge draw (step_adj size j) i
        (mem_openSegment_of_ne_left_right (draw.1.ne hi) (draw.1.ne hj) h))
    filter_upwards [avoid] with z hz
    rw [mem_trace, segment_symm ℝ (u i) (u (i - 1))]
    constructor
    · rintro ⟨j, edge⟩
      by_cases pred : j = i - 1
      · subst j; exact Or.inl (by simpa [edgeSegment, prev] using edge)
      by_cases here : j = i
      · subst j; exact Or.inr edge
      exact (hz j ⟨pred, here⟩ edge).elim
    · rintro (h|h)
      · exact ⟨i - 1, by simpa [edgeSegment, prev] using h⟩
      · exact ⟨i, h⟩
  · obtain ⟨i, hi⟩ := mem_trace.mp hx
    have ne (j) : u j ≠ x := fun h => vertex ⟨j, h⟩
    have inside := mem_openSegment_of_ne_left_right (ne i) (ne (i + 1)) hi
    apply flat_segment inside (regular i)
    have avoid := eventually_avoid (u := u) (x := x) (fun j => i ≠ j)
      (fun j h => interior_off_other size draw inside h)
    filter_upwards [avoid] with z hz
    constructor
    · intro on
      obtain ⟨j, hj⟩ := mem_trace.mp on
      by_cases same : i = j
      · simpa only [same] using hj
      · exact (hz j same hj).elim
    · exact fun h => mem_trace.mpr ⟨i, h⟩

private theorem map_openSegment_iff (e : Plane ≃L[ℝ] Plane) (a b z : Plane) :
    e z ∈ openSegment ℝ (e a) (e b) ↔ z ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨r, s, hr, hs, sum, eq⟩
    exact ⟨r, s, hr, hs, sum, e.injective (by simpa using eq)⟩
  · rintro ⟨r, s, hr, hs, sum, rfl⟩
    exact ⟨r, s, hr, hs, sum, by simp⟩

omit [NeZero n] in
theorem drawing_coordinates (e : Plane ≃L[ℝ] Plane) (draw : Drawing (polygonGraph n) u) :
    Drawing (polygonGraph n) (e ∘ u) := by
  refine ⟨e.injective.comp draw.1, fun i j k adj hi hj h =>
    draw.2.1 _ _ _ adj hi hj ((map_openSegment_iff e _ _ _).mp h), ?_⟩
  intro i j k l ij kl ne rev
  apply Set.disjoint_left.mpr
  rintro z h₁ h₂
  obtain ⟨w, rfl⟩ := e.surjective z
  exact Set.disjoint_left.mp (draw.2.2 _ _ _ _ ij kl ne rev)
    ((map_openSegment_iff e _ _ _).mp h₁) ((map_openSegment_iff e _ _ _).mp h₂)

omit [NeZero n] in
theorem trace_coordinates (e : Plane ≃L[ℝ] Plane) (z : Plane) :
    e z ∈ boundaryTrace (e ∘ u) id ↔ z ∈ boundaryTrace u id := by
  simp only [mem_trace, edgeSegment, Function.comp_apply, map_segment_iff]

theorem generic_coordinates (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u) :
    ∃ e : Plane ≃L[ℝ] Plane, ∀ i, (e (u i)).1 ≠ (e (u (i + 1))).1 := by
  let forbidden (i : ZMod n) := ((u (i + 1)).2 - (u i).2) / ((u i).1 - (u (i + 1)).1)
  obtain ⟨t, good⟩ := (Set.finite_range forbidden).exists_not_mem
  let shear := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (t • ContinuousLinearMap.id ℝ ℝ)
  let swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  refine ⟨shear.trans swap, ?_⟩
  intro i eq
  change (u i).2 + t * (u i).1 = (u (i + 1)).2 + t * (u (i + 1)).1 at eq
  by_cases same : (u i).1 = (u (i + 1)).1
  · rw [same] at eq
    exact (step_adj size i).1 (draw.1 (Prod.ext same (add_right_cancel eq)))
  · apply good
    refine ⟨i, (div_eq_iff (sub_ne_zero.mpr same)).mpr ?_⟩
    linarith only [show t * ((u i).1 - (u (i + 1)).1) = t * (u i).1 - t * (u (i + 1)).1 by ring, eq]

end PlanarWL.Tutte.PolygonSeparation
