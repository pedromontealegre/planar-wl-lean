import PlanarWL.PolygonJordanTopology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Cartas explícitas para el interior de un segmento y para la unión de
dos segmentos que solo comparten su extremo. -/

namespace PlanarWL.Tutte.PolygonSeparation

open Set Filter
open scoped Topology

noncomputable section

/-- Ordenada de la recta por dos puntos, en función de la abscisa. -/
def lineHeight (a b : Plane) (s : ℝ) : ℝ :=
  a.2 + (s - a.1) * ((b.2 - a.2) / (b.1 - a.1))

theorem continuous_lineHeight (a b : Plane) : Continuous (lineHeight a b) := by
  unfold lineHeight
  fun_prop

@[simp] theorem lineHeight_left (a b : Plane) : lineHeight a b a.1 = a.2 := by
  simp [lineHeight]

theorem lineHeight_symm {a b : Plane} (ne : a.1 ≠ b.1) (s : ℝ) :
    lineHeight a b s = lineHeight b a s := by
  unfold lineHeight
  field_simp [sub_ne_zero.mpr ne, sub_ne_zero.mpr ne.symm]
  ring

theorem lineHeight_right {a b : Plane} (ne : a.1 ≠ b.1) : lineHeight a b b.1 = b.2 := by
  rw [lineHeight_symm ne, lineHeight_left]

private theorem ordered_segment {a b z : Plane} (ord : a.1 < b.1) :
    z ∈ segment ℝ a b ↔ z.1 ∈ Icc a.1 b.1 ∧ z.2 = lineHeight a b z.1 := by
  have pos := sub_pos.mpr ord
  constructor
  · rintro ⟨u, v, hu, hv, sum, rfl⟩
    have sub : u = 1 - v := by linarith
    change (a.1 ≤ u * a.1 + v * b.1 ∧ u * a.1 + v * b.1 ≤ b.1) ∧
      u * a.2 + v * b.2 = lineHeight a b (u * a.1 + v * b.1)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [sub]
      nlinarith only [mul_nonneg hv pos.le]
    · rw [show v = 1 - u by linarith]
      nlinarith only [mul_nonneg hu pos.le]
    · rw [sub]
      unfold lineHeight
      field_simp
      ring
  · rintro ⟨⟨left, right⟩, on⟩
    let v := (z.1 - a.1) / (b.1 - a.1)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr left) pos.le
    have hv' : v ≤ 1 := (div_le_one pos).mpr (by linarith)
    refine ⟨1 - v, v, by linarith, hv, by ring, Prod.ext ?_ ?_⟩
    · change (1 - v) * a.1 + v * b.1 = z.1
      dsimp [v]
      field_simp
      ring
    · change (1 - v) * a.2 + v * b.2 = z.2
      rw [on]
      dsimp [v, lineHeight]
      ring

theorem segment_iff_height {a b z : Plane} (ne : a.1 ≠ b.1) :
    z ∈ segment ℝ a b ↔ z.1 ∈ uIcc a.1 b.1 ∧ z.2 = lineHeight a b z.1 := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [uIcc_of_le h.le, ordered_segment h]
  · rw [segment_symm ℝ a b, uIcc_of_ge h.le, ordered_segment h, lineHeight_symm ne]

theorem map_segment_iff (e : Plane ≃L[ℝ] Plane) (a b z : Plane) :
    e z ∈ segment ℝ (e a) (e b) ↔ z ∈ segment ℝ a b := by
  constructor
  · rintro ⟨u, v, hu, hv, hs, eq⟩
    exact ⟨u, v, hu, hv, hs, e.injective (by simpa using eq)⟩
  · rintro ⟨u, v, hu, hv, hs, rfl⟩
    exact ⟨u, v, hu, hv, hs, by simp⟩

/-- Restar la altura de un gráfico continuo lo endereza en todo el plano. -/
private def straighten (g : ℝ → ℝ) (hg : Continuous g) : Plane ≃ₜ Plane where
  toFun z := (z.1, z.2 - g z.1)
  invFun z := (z.1, z.2 + g z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

theorem flat_segment {F : Set Plane} {x a b : Plane} (inside : x ∈ openSegment ℝ a b)
    (sep : a.1 ≠ b.1) (model : ∀ᶠ z in 𝓝 x, z ∈ F ↔ z ∈ segment ℝ a b) : FlatAt F x := by
  have between (a b : Plane) (ord : a.1 < b.1) (hx : x ∈ openSegment ℝ a b) :
      x.1 ∈ Ioo a.1 b.1 := by
    obtain ⟨u, v, hu, hv, hs, rfl⟩ := hx
    change a.1 < u * a.1 + v * b.1 ∧ u * a.1 + v * b.1 < b.1
    constructor
    · rw [show u = 1 - v by linarith]
      nlinarith only [mul_pos hv (sub_pos.mpr ord)]
    · rw [show v = 1 - u by linarith]
      nlinarith only [mul_pos hu (sub_pos.mpr ord)]
  have span : ∀ᶠ z : Plane in 𝓝 x, z.1 ∈ uIcc a.1 b.1 := by
    rcases lt_or_gt_of_ne sep with h|h
    · rw [uIcc_of_le h.le]
      exact (continuous_fst.continuousAt.tendsto.eventually
        (isOpen_Ioo.mem_nhds (between a b h inside))).mono (fun _ h => ⟨h.1.le, h.2.le⟩)
    · rw [uIcc_of_ge h.le]
      rw [openSegment_symm ℝ a b] at inside
      exact (continuous_fst.continuousAt.tendsto.eventually
        (isOpen_Ioo.mem_nhds (between b a h inside))).mono (fun _ h => ⟨h.1.le, h.2.le⟩)
  have on := ((segment_iff_height sep).mp (openSegment_subset_segment _ _ _ inside)).2
  refine ⟨straighten _ (continuous_lineHeight a b), sub_eq_zero.mpr on, ?_⟩
  filter_upwards [span, model] with z hz hm
  change z ∈ F ↔ z.2 - lineHeight a b z.1 = 0
  rw [hm, segment_iff_height sep, and_iff_right hz, sub_eq_zero]

theorem closed_segment (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- Una proyección estrictamente creciente desde un extremo hasta la
esquina y desde la esquina hasta el otro extremo. -/
private theorem separating_form {a b x : Plane} (ha : a ≠ x) (hb : b ≠ x)
    (disj : Disjoint (openSegment ℝ x a) (openSegment ℝ x b)) :
    ∃ f : Plane →L[ℝ] ℝ, f b < f x ∧ f x < f a := by
  have outside : (0 : Plane) ∉ segment ℝ (a - x) (x - b) := by
    rintro ⟨u, v, hu, hv, hs, h⟩
    have up : 0 < u := lt_of_le_of_ne hu (by
      rintro rfl
      simp at hs
      simp [hs] at h
      exact hb (sub_eq_zero.mp h).symm)
    have vp : 0 < v := lt_of_le_of_ne hv (by
      rintro rfl
      simp at hs
      simp [hs] at h
      exact ha (sub_eq_zero.mp h))
    apply Set.disjoint_left.mp disj (show v • x + u • a ∈ openSegment ℝ x a from
      ⟨v, u, vp, up, by linarith, rfl⟩)
    refine ⟨u, v, up, vp, hs, ?_⟩
    calc
      _ = (v • x + u • a) - (u • (a - x) + v • (x - b)) := by simp only [smul_sub]; abel
      _ = _ := by rw [h, sub_zero]
  obtain ⟨f, t, zero, positive⟩ := geometric_hahn_banach_point_closed
    (convex_segment (a - x) (x - b)) (closed_segment _ _) outside
  have left := zero.trans (positive _ (left_mem_segment ℝ _ _))
  have right := zero.trans (positive _ (right_mem_segment ℝ _ _))
  simp only [map_zero, map_sub, sub_pos] at left right
  exact ⟨f, right, left⟩

/-- Cambio lineal de coordenadas con primera fila (c,d). -/
private def coordinates (c d : ℝ) (hn : c ^ 2 + d ^ 2 ≠ 0) : Plane ≃L[ℝ] Plane where
  toFun z := (c * z.1 + d * z.2, -d * z.1 + c * z.2)
  invFun z := ((c * z.1 - d * z.2) / (c ^ 2 + d ^ 2), (d * z.1 + c * z.2) / (c ^ 2 + d ^ 2))
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring
  map_add' z w := by ext <;> dsimp <;> ring
  map_smul' r z := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem corner_coordinates {a b x : Plane} (ha : a ≠ x) (hb : b ≠ x)
    (disj : Disjoint (openSegment ℝ x a) (openSegment ℝ x b)) :
    ∃ e : Plane ≃L[ℝ] Plane, (e b).1 < (e x).1 ∧ (e x).1 < (e a).1 := by
  obtain ⟨f, hb', ha'⟩ := separating_form ha hb disj
  let c := f (1, 0)
  let d := f (0, 1)
  have value (z : Plane) : f z = c * z.1 + d * z.2 := by
    have split : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [split, map_add, map_smul, map_smul]
    change z.1 * c + z.2 * d = _
    ring
  have hn : c ^ 2 + d ^ 2 ≠ 0 := by
    intro h
    have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg d])
    have hd : d = 0 := by simpa [hc] using h
    simp [value, hc, hd] at ha'
  exact ⟨coordinates c d hn, by simpa only [value] using hb', by simpa only [value] using ha'⟩

theorem flat_corner {F : Set Plane} {x a b : Plane} (ha : a ≠ x) (hb : b ≠ x)
    (disj : Disjoint (openSegment ℝ x a) (openSegment ℝ x b))
    (model : ∀ᶠ z in 𝓝 x, z ∈ F ↔ z ∈ segment ℝ x a ∨ z ∈ segment ℝ x b) : FlatAt F x := by
  obtain ⟨e, bl, ar⟩ := corner_coordinates ha hb disj
  let X := e x
  let A := e a
  let B := e b
  let g (s : ℝ) := X.2 + min (s - X.1) 0 * ((B.2 - X.2) / (B.1 - X.1)) +
    max (s - X.1) 0 * ((A.2 - X.2) / (A.1 - X.1))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have center : g X.1 = X.2 := by simp [g]
  refine ⟨e.toHomeomorph.trans (straighten g hg), sub_eq_zero.mpr center.symm, ?_⟩
  have strip : ∀ᶠ z : Plane in 𝓝 x, (e z).1 ∈ Ioo B.1 A.1 :=
    (continuous_fst.comp e.continuous).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds ⟨bl, ar⟩)
  filter_upwards [model, strip] with z hm bounds
  change z ∈ F ↔ (e z).2 - g (e z).1 = 0
  rw [sub_eq_zero, hm, ←map_segment_iff e, ←map_segment_iff e x b,
    segment_iff_height ar.ne, segment_iff_height bl.ne', uIcc_of_le ar.le, uIcc_of_ge bl.le]
  change ((X.1 ≤ (e z).1 ∧ (e z).1 ≤ A.1) ∧ _ ∨ (B.1 ≤ (e z).1 ∧ (e z).1 ≤ X.1) ∧ _) ↔ _
  rcases lt_trichotomy (e z).1 X.1 with h|h|h
  · simp [not_le.mpr h, h.le, bounds.1.le, g, lineHeight, min_eq_left (sub_nonpos.mpr h.le),
      max_eq_right (sub_nonpos.mpr h.le), X, B]
  · simp [h, bl.le, ar.le, center, X, A, B]
  · simp [not_le.mpr h, h.le, bounds.2.le, g, lineHeight, min_eq_right (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr h.le), X, A]

end
end PlanarWL.Tutte.PolygonSeparation
