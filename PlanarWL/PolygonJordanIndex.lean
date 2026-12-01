import PlanarWL.PolygonJordanDrawing

/-! Índice entero de cruces con una semirrecta vertical. Al pasar por la
abscisa de un vértice, las contribuciones de sus dos aristas se cancelan.
Al atravesar el interior de un lado, el índice cambia en una unidad. -/

namespace PlanarWL.Tutte.PolygonSeparation

open Set Filter
open scoped Topology

noncomputable section

variable {n : ℕ} [NeZero n] {u : ZMod n → Plane}

/-- El extremo izquierdo cuenta al empezar un intervalo de abscisas. -/
private def level (u : ZMod n → Plane) (i : ZMod n) (s : ℝ) : ℤ :=
  if (u i).1 ≤ s then 1 else 0

/-- Indica si la prolongación del lado pasa por encima de z. -/
private def above (u : ZMod n → Plane) (i : ZMod n) (z : Plane) : ℤ :=
  if z.2 < lineHeight (u i) (u (i + 1)) z.1 then 1 else 0

private def weight (u : ZMod n → Plane) (i : ZMod n) (s : ℝ) : ℤ :=
  level u i s - level u (i + 1) s

def crossingIndex (u : ZMod n → Plane) (z : Plane) : ℤ :=
  ∑ i, weight u i z.1 * above u i z

/-- Contribución dirigida de un segmento al índice vertical. -/
def sideIndex (a b z : Plane) : ℤ :=
  ((if a.1 ≤ z.1 then 1 else 0) - (if b.1 ≤ z.1 then 1 else 0)) *
    (if z.2 < lineHeight a b z.1 then 1 else 0)

theorem crossingIndex_eq_sum (u : ZMod n → Plane) (z : Plane) :
    crossingIndex u z=∑ i, sideIndex (u i) (u (i+1)) z := rfl

theorem crossingIndex_zero_left {z : Plane} (left : ∀ i, z.1 < (u i).1) : crossingIndex u z=0 := by
  simp only [crossingIndex_eq_sum,sideIndex,if_neg (not_le.mpr (left _)),sub_self,zero_mul,Finset.sum_const_zero]

/-- Contribución del extremo de una cadena al cruzar su abscisa. -/
def endpointChange (a z w : Plane) : ℤ :=
  ((if a.1 ≤ w.1 then 1 else 0) - (if a.1 ≤ z.1 then 1 else 0)) *
    (if z.2 < a.2 then 1 else 0)

/-- Fuera de un lado se puede fijar la comparación con su recta. Si el
punto está en la prolongación, el peso del lado se anula en un entorno. -/
private theorem freeze_side {a b z : Plane} (regular : a.1 ≠ b.1)
    (off : z ∉ segment ℝ a b) : ∀ᶠ w in 𝓝 z,
    sideIndex a b w = ((if a.1 ≤ w.1 then 1 else 0) - (if b.1 ≤ w.1 then 1 else 0)) *
      (if z.2 < lineHeight a b z.1 then 1 else 0) := by
  have height := ((continuous_lineHeight a b).comp continuous_fst).continuousAt (x := z)
  rcases lt_trichotomy z.2 (lineHeight a b z.1) with lt|eq|gt
  · filter_upwards [continuous_snd.continuousAt.eventually_lt height lt] with w h
    change w.2 < lineHeight a b w.1 at h
    simp [sideIndex, lt, h]
  · have beyond : z.1 < min a.1 b.1 ∨ max a.1 b.1 < z.1 := by
      have outside : ¬ (min a.1 b.1 ≤ z.1 ∧ z.1 ≤ max a.1 b.1) :=
        fun h => off ((segment_iff_height regular).mpr ⟨h, eq⟩)
      exact (not_and_or.mp outside).imp lt_of_not_ge lt_of_not_ge
    rcases beyond with left|right
    · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const left] with w hw
      obtain ⟨ha, hb⟩ := lt_min_iff.mp hw
      simp [sideIndex, not_le.mpr ha, not_le.mpr hb]
    · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt right] with w hw
      obtain ⟨ha, hb⟩ := max_lt_iff.mp hw
      simp [sideIndex, ha.le, hb.le]
  · filter_upwards [height.eventually_lt continuous_snd.continuousAt gt] with w h
    change lineHeight a b w.1 < w.2 at h
    simp [sideIndex, not_lt.mpr gt.le, not_lt.mpr h.le]

omit [NeZero n] in
private theorem freeze_edge {i : ZMod n} {z : Plane} (regular : (u i).1 ≠ (u (i + 1)).1)
    (off : z ∉ edgeSegment u i) : ∀ᶠ w in 𝓝 z,
    weight u i w.1 * above u i w = weight u i w.1 * above u i z :=
  freeze_side regular off

private theorem endpoint_factor (a z : Plane) (h : ℝ) (atEndpoint : z.1 = a.1 → h = a.2) :
    ∀ᶠ w : Plane in 𝓝 z,
      ((if a.1 ≤ w.1 then 1 else 0) - (if a.1 ≤ z.1 then 1 else 0)) *
        (if z.2 < h then 1 else 0) = endpointChange a z w := by
  rcases lt_trichotomy z.1 a.1 with lt|eq|gt
  · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const lt] with w hw
    simp [endpointChange, not_le.mpr lt, not_le.mpr hw]
  · exact .of_forall (fun _ => by rw [atEndpoint eq]; rfl)
  · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt gt] with w hw
    simp [endpointChange, gt.le, hw.le]

/-- La variación local del índice de un lado fuera de su segmento sólo
depende de los extremos. Al sumar lados consecutivos los términos interiores se cancelan. -/
theorem sideIndex_change {a b z : Plane} (regular : a.1 ≠ b.1) (off : z ∉ segment ℝ a b) :
    ∀ᶠ w in 𝓝 z, sideIndex a b w - sideIndex a b z =
      endpointChange a z w - endpointChange b z w := by
  filter_upwards [freeze_side regular off,
    endpoint_factor a z (lineHeight a b z.1) (fun eq => eq ▸ lineHeight_left _ _),
    endpoint_factor b z (lineHeight a b z.1) (fun eq => eq ▸ lineHeight_right regular)] with w frozen left right
  rw [frozen, ← left, ← right]
  unfold sideIndex
  ring

private theorem cyclic_sum (f g : ZMod n → ℤ) :
    ∑ i, (f i - f (i + 1)) * g i = ∑ i, f i * (g i - g (i - 1)) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
  intro i
  change f (i + 1) * g i = f (i + 1) * g (i + 1 - 1)
  simp

omit [NeZero n] in
private theorem freeze_vertex {i : ZMod n} {z : Plane} (regular : ∀ j, (u j).1 ≠ (u (j + 1)).1) :
    ∀ᶠ w : Plane in 𝓝 z, level u i w.1 * (above u i z - above u (i - 1) z) =
      level u i z.1 * (above u i z - above u (i - 1) z) := by
  rcases lt_trichotomy z.1 (u i).1 with lt|eq|gt
  · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const lt] with w h
    simp [level, not_le.mpr h, not_le.mpr lt]
  · have pred : i - 1 + 1 = i := sub_add_cancel _ _
    have ne : (u (i - 1)).1 ≠ (u i).1 := by simpa only [pred] using regular (i - 1)
    have same : above u i z = above u (i - 1) z := by
      simp only [above, pred, eq, lineHeight_left, lineHeight_right ne]
    simp [same]
  · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt gt] with w h
    simp [level, h.le, gt.le]

theorem index_locally_constant (regular : ∀ i, (u i).1 ≠ (u (i + 1)).1)
    {z : Plane} (off : z ∉ boundaryTrace u id) :
    ∀ᶠ w in 𝓝 z, crossingIndex u w = crossingIndex u z := by
  have edges := eventually_all.mpr (fun i => freeze_edge (regular i) (fun h => off (mem_trace.mpr ⟨i, h⟩)))
  have vertices := eventually_all.mpr (fun i => freeze_vertex (i := i) (z := z) regular)
  filter_upwards [edges, vertices] with w he hv
  calc
    crossingIndex u w = ∑ i, weight u i w.1 * above u i z := Finset.sum_congr rfl (fun i _ => he i)
    _ = ∑ i, level u i w.1 * (above u i z - above u (i - 1) z) :=
      cyclic_sum (fun i => level u i w.1) (fun i => above u i z)
    _ = ∑ i, level u i z.1 * (above u i z - above u (i - 1) z) := Finset.sum_congr rfl (fun i _ => hv i)
    _ = crossingIndex u z := (cyclic_sum (fun i => level u i z.1) (fun i => above u i z)).symm

/-- A cada lado del punto medio de una arista, las demás aristas aportan
exactamente lo mismo y el peso de la arista atravesada es uno o menos uno. -/
theorem index_jump (size : 3 ≤ n) (draw : Drawing (polygonGraph n) u)
    (regular : ∀ i, (u i).1 ≠ (u (i + 1)).1) :
    ∃ p ∉ boundaryTrace u id, ∃ q ∉ boundaryTrace u id, crossingIndex u p ≠ crossingIndex u q := by
  let i : ZMod n := 0
  let a := u i
  let b := u (i + 1)
  let s := (a.1 + b.1) / 2
  let m : Plane := (s, lineHeight a b s)
  have ne : a.1 ≠ b.1 := regular i
  have mid : min a.1 b.1 < s ∧ s < max a.1 b.1 := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [min_eq_left h.le, max_eq_right h.le]; dsimp [s]; constructor <;> linarith
    · rw [min_eq_right h.le, max_eq_left h.le]; dsimp [s]; constructor <;> linarith
  have mseg : m ∈ edgeSegment u i := (segment_iff_height ne).mpr ⟨⟨mid.1.le, mid.2.le⟩, rfl⟩
  have interiorM : m ∈ openSegment ℝ a b := by
    apply mem_openSegment_of_ne_left_right _ _ mseg
    · intro eq
      have h : a.1 = s := congrArg Prod.fst eq
      dsimp [s] at h; apply ne; linarith
    · intro eq
      have h : b.1 = s := congrArg Prod.fst eq
      dsimp [s] at h; apply ne; linarith
  have other (j : ZMod n) (h : j ≠ i) := interior_off_other size draw interiorM h.symm
  let vertical (t : ℝ) : Plane := (s, t)
  have cv : Continuous vertical := continuous_const.prodMk continuous_id
  have localOthers (j : ZMod n) : ∀ᶠ t in 𝓝 m.2, j ≠ i →
      vertical t ∉ edgeSegment u j ∧ weight u j s * above u j (vertical t) = weight u j s * above u j m := by
    by_cases h : j = i
    · exact .of_forall (fun _ hj => (hj h).elim)
    have stay : ∀ᶠ w in 𝓝 m, w ∉ edgeSegment u j := (closed_segment _ _).isOpen_compl.mem_nhds (other j h)
    have both := stay.and (freeze_edge (regular j) (other j h))
    exact (cv.continuousAt.tendsto.eventually both).mono (fun _ hw _ => hw)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr localOthers)
  let l := m.2 - r / 2
  let h := m.2 + r / 2
  have left : l < m.2 := by dsimp [l]; linarith
  have right : m.2 < h := by dsimp [h]; linarith
  have inL : l ∈ Metric.ball m.2 r := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [l]; constructor <;> linarith
  have inH : h ∈ Metric.ball m.2 r := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [h]; constructor <;> linarith
  have lo := ball inL
  have hi := ball inH
  have outside (t : ℝ) (diff : t ≠ m.2) (rest : ∀ j, j ≠ i → vertical t ∉ edgeSegment u j) :
      vertical t ∉ boundaryTrace u id := by
    intro on
    obtain ⟨j, hj⟩ := mem_trace.mp on
    by_cases same : j = i
    · subst j; exact diff ((segment_iff_height ne).mp hj).2
    · exact rest j same hj
  refine ⟨vertical l, outside l left.ne (fun j hj => (lo j hj).1),
    vertical h, outside h right.ne' (fun j hj => (hi j hj).1), ?_⟩
  have loAbove : above u i (vertical l) = 1 := if_pos left
  have hiAbove : above u i (vertical h) = 0 := if_neg (not_lt.mpr right.le)
  have nonzero : weight u i s ≠ 0 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have ha : a.1 ≤ s := by dsimp [s]; linarith
      have hb : ¬ b.1 ≤ s := by dsimp [s]; linarith
      change (if a.1 ≤ s then (1 : ℤ) else 0) - (if b.1 ≤ s then 1 else 0) ≠ 0
      simp [ha, hb]
    · have hb : b.1 ≤ s := by dsimp [s]; linarith
      have ha : ¬ a.1 ≤ s := by dsimp [s]; linarith
      change (if a.1 ≤ s then (1 : ℤ) else 0) - (if b.1 ≤ s then 1 else 0) ≠ 0
      simp [ha, hb]
  intro equal
  apply nonzero
  calc
    weight u i s = weight u i s * above u i (vertical l) - weight u i s * above u i (vertical h) := by
      rw [loAbove, hiAbove]; ring
    _ = ∑ j, (weight u j s * above u j (vertical l) - weight u j s * above u j (vertical h)) := by
      symm
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact sub_eq_zero.mpr (((lo j hj).2).trans (hi j hj).2.symm)
      · simp
    _ = crossingIndex u (vertical l) - crossingIndex u (vertical h) := Finset.sum_sub_distrib
    _ = 0 := sub_eq_zero.mpr equal

end
end PlanarWL.Tutte.PolygonSeparation
