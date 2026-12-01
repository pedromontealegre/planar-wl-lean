import PlanarWL.PoleDisks
import PlanarWL.PolyhedralPins
import PlanarWL.RingPartition

/-! Dibujo del anillo de la sección 5. Los dos bloques faciales determinan
el producto de alturas y los extremos de cada intermedio determinan su
proyección. Las posiciones interiores se obtienen por primer impacto. -/

namespace PlanarWL

open scoped Classical
variable {V : Type*} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

noncomputable def ringPins (G : Graph V) (m : PolyhedralPins.Marks) (c : ZMod n → V) (t : ℝ) (x : V) : ℝ × ℝ :=
  ∑ u, PolyhedralPins.coefficients G m false t x u • equatorPins c u

noncomputable def ringHeight (G : Graph V) (m : PolyhedralPins.Marks) (side : V → Bool) (t : ℝ) (x : V) : ℝ :=
  if m.middle (profile G x x) then (if side x then t else -t) else 0

/-- La fila de T en un intermedio del haz da el promedio de sus dos
extremos multiplicado por 1+t. -/
theorem ringPins_midpoint (m : PolyhedralPins.Marks) (c : ZMod n ↪ V) (t : ℝ) (mid : V) (i : ZMod n)
    (different : i ≠ i+1) (off : ¬ m.corner (profile G mid mid)) (middle : m.middle (profile G mid mid))
    (ends : ∀ v, m.corner (profile G v v) ∧ m.incident (profile G mid v) ↔ v = c i ∨ v = c (i+1)) :
    ringPins G m c t mid = ((1+t)/2) • (equatorPoint i + equatorPoint (i+1)) := by
  classical
  let a := (1+t)/2
  let T := PolyhedralPins.coefficients G m false t
  have zero (v : V) : PolyhedralPins.cornerDiag G m mid v = 0 := by
    by_cases h : mid = v
    · subst v; simp [PolyhedralPins.cornerDiag,indicator,off]
    · simp [PolyhedralPins.cornerDiag,indicator,h]
  have coeff (v : V) : T mid v = if v = c i ∨ v = c (i+1) then a else 0 := by
    simp only [T,PolyhedralPins.coefficients,Bool.false_eq_true,if_false,sub_self,smul_zero,add_zero,
      Matrix.add_apply,Matrix.smul_apply,zero,zero_add,PolyhedralPins.incidence,middle,true_and,indicator,ends v,smul_eq_mul]
    split_ifs <;> simp [a,div_eq_mul_inv]
  let term (v : V) := T mid v • equatorPins c v
  have reduce : (∑ v ∈ ({c i,c (i+1)} : Finset V), term v) = ∑ v, term v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ outside
    have notEnd : ¬(v = c i ∨ v = c (i+1)) := by simpa using outside
    simp [term,coeff v,notEnd]
  change (∑ v, term v) = _
  rw [← reduce,Finset.sum_pair (c.injective.ne different)]
  simp [term,coeff,equatorPins_on c c.injective,a,smul_add]

theorem ring_height_gram (G : Graph V) (m : PolyhedralPins.Marks) (side : V → Bool) (t : ℝ)
    (block : StableColor → Prop) (same : ∀ x y, m.middle (profile G x x) → m.middle (profile G y y) →
      (block (profile G x y) ↔ side x = side y)) :
    let z := ringHeight G m side t
    Agrees G G (fun x y => z x * z y) (fun x y => z x * z y) := by
  have prod (x y : V) : ringHeight G m side t x * ringHeight G m side t y =
      if m.middle (profile G x x) ∧ m.middle (profile G y y) then
        (if block (profile G x y) then t*t else -(t*t)) else 0 := by
    by_cases hx : m.middle (profile G x x) <;> by_cases hy : m.middle (profile G y y) <;>
      simp only [ringHeight,hx,hy,if_true,if_false,true_and,and_false,false_and,zero_mul,mul_zero]
    rw [if_congr (same x y hx hy) rfl rfl]
    cases side x <;> cases side y <;> simp
  dsimp only
  intro x y u v h
  change ringHeight G m side t x * ringHeight G m side t y = ringHeight G m side t u * ringHeight G m side t v
  rw [prod x y,prod u v,h,profile_right_endpoint h,profile_right_endpoint (profile_reverse h)]

/-- Dato geométrico que queda tras determinar las dos clases de intermedios.
El orden de las ramas, la incidencia y la equivalencia de lado son visibles
en 2-WL. Se pide inyectividad del dibujo armónico para el t elegido. -/
structure RingDisks (G : Graph V) (n : ℕ) [NeZero n] where
  corners : ZMod n ↪ V
  marks : PolyhedralPins.Marks
  marked : ∀ v, marks.corner (profile G v v) ↔ v ∈ Set.range corners
  color : StableColor → Prop
  visible : VisibleCycle G color (fun i : ℤ => corners i)
  t : ℝ
  positive : 0 < t
  side : V → Bool
  block : StableColor → Prop
  blocks : ∀ x y, marks.middle (profile G x x) → marks.middle (profile G y y) →
    (block (profile G x y) ↔ side x = side y)
  mid : V
  middle : marks.middle (profile G mid mid)
  offCorners : ¬ marks.corner (profile G mid mid)
  index : ZMod n
  endpoints : ∀ v, marks.corner (profile G v v) ∧ marks.incident (profile G mid v) ↔
    v = corners index ∨ v = corners (index+1)
  injective : Function.Injective (harmonicLayerPoint G marks.skeleton (ringPins G marks corners t) (ringHeight G marks side t))

theorem RingDisks.mirror (d : RingDisks G n) (size : 3 ≤ n) : HasMirrorRoot G := by
  let A := PolyhedralPins.coefficients G d.marks false d.t
  let q := ringPins G d.marks d.corners d.t
  let z := ringHeight G d.marks d.side d.t
  let S := markedSet G d.marks.skeleton
  have midOn : d.mid ∈ S := Or.inr d.middle
  have cornerGram := equatorPinGram_coherent d.corners d.corners.injective d.visible d.marks.corner d.marked
  have moved := (PolyhedralPins.coefficients_agree G G d.marks false d.t).extendGram cornerGram
  have horizontal : Agrees G G (fun x y => planarDot (q x) (q y)) (fun x y => planarDot (q x) (q y)) := by
    intro x y u v h
    exact (weightedPlanarGram A (equatorPins d.corners) x y).trans
      ((moved h).trans (weightedPlanarGram A (equatorPins d.corners) u v).symm)
  obtain ⟨total,vertical⟩ := harmonicLayer_grams G d.marks.skeleton q z horizontal
    (ring_height_gram G d.marks d.side d.t d.block d.blocks)
  apply mirror_root_of_layers _ d.injective total vertical d.mid
  · change harmonicPlacement G S z d.mid ≠ 0
    rw [harmonicPlacement_boundary G S z midOn]
    cases e : d.side d.mid <;> simp [z,ringHeight,d.middle,e,d.positive.ne']
  · have notZero : q d.mid ≠ 0 := by
      have different : d.index ≠ d.index+1 := by
        intro h
        have eq : (1 : ZMod n) = 0 := add_eq_left.mp h.symm
        have hn := ZMod.val_natCast_of_lt (show 1 < n by omega)
        rw [Nat.cast_one,eq] at hn
        simp at hn
      rw [show q d.mid = _ from ringPins_midpoint d.marks d.corners d.t d.mid d.index different
        d.offCorners d.middle d.endpoints]
      have factor : 0 < (1+d.t)/2 := by have := d.positive; positivity
      intro zero
      have sum := (smul_eq_zero.mp zero).resolve_left factor.ne'
      have coeff := next_directions_independent size d.index 1 1 (by simpa only [one_smul] using sum)
      exact one_ne_zero coeff.1
    change (harmonicPlacement G S q d.mid).1 ≠ 0 ∨ (harmonicPlacement G S q d.mid).2 ≠ 0
    rw [harmonicPlacement_boundary G S q midOn]
    by_contra! vanish
    exact notZero (Prod.ext vanish.1 vanish.2)

end PlanarWL
