import PlanarWL.PoleGeometry

/-! En el caso de los dos polos, los sectores delimitan los soportes del
primer impacto. Cada sector tiene dos direcciones ecuatoriales independientes. -/

namespace PlanarWL

open scoped ComplexConjugate Classical
variable {V : Type*} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

theorem next_directions_independent (size : 3 ≤ n) (i : ZMod n) (a b : ℝ)
    (zero : a • equatorPoint i + b • equatorPoint (i+1) = 0) : a = 0 ∧ b = 0 := by
  let ω := ZMod.stdAddChar (1 : ZMod n)
  have im : ω.im ≠ 0 := by
    intro real
    have eq : conj ω = ω := Complex.ext (by simp) (by simp [real])
    have neg : -(1 : ZMod n) = 1 := ZMod.injective_stdAddChar ((regularPin_neg _).trans eq)
    have twice : (2 : ZMod n) = 0 := by linear_combination -neg
    have val := ZMod.val_natCast_of_lt (show 2 < n by omega)
    change (2 : ZMod n).val = 2 at val
    simp [twice] at val
  have linear := congrArg Complex.equivRealProdLm.symm zero
  simp only [equatorPoint,map_add,map_smul,map_zero,LinearEquiv.symm_apply_apply,Complex.real_smul,
    AddChar.map_add_eq_mul] at linear
  have unit : ZMod.stdAddChar i ≠ 0 := Circle.coe_ne_zero _
  have factor : ZMod.stdAddChar i * ((a : ℂ) + (b : ℂ)*ω) = 0 := by
    dsimp [ω]
    linear_combination linear
  have coeff := (mul_eq_zero.mp factor).resolve_left unit
  have imag := congrArg Complex.im coeff
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,
    zero_add,add_zero,Complex.zero_im] at imag
  have hb := (mul_eq_zero.mp imag).resolve_right im
  exact ⟨by simpa [hb] using congrArg Complex.re coeff,hb⟩

/-- Cuando un camino llega a la frontera evitando D, alguna columna de esa
frontera fuera de D tiene peso estrictamente positivo. -/
theorem positive_pin_after_deletion (G : Graph V) {F D : Set V} (x t : {v // v ∉ D})
    (reachable : (G.graph.induce Dᶜ).Reachable x t) (endOn : t.val ∈ F) :
    ∃ u ∈ F, u ∉ D ∧ 0 < boundaryWeights G F x u := by
  obtain ⟨walk⟩ := reachable
  have find {v w : {a // a ∉ D}} (p : (G.graph.induce Dᶜ).Walk v w) (last : w.val ∈ F) :
      ∃ u ∈ F, u ∉ D ∧ HitWalk G.graph (· ∈ F) u v := by
    induction p with
    | @nil a => exact ⟨a,last,a.property,.finish last⟩
    | @cons v j w edge rest ih =>
      by_cases on : v.val ∈ F
      · exact ⟨v,on,v.property,.finish on⟩
      · obtain ⟨u,uf,ud,hit⟩ := ih last
        exact ⟨u,uf,ud,.step on edge hit⟩
  obtain ⟨u,uf,ud,hit⟩ := find walk endOn
  exact ⟨u,uf,ud,(hitLimit_pos_iff G _ x u).mpr hit⟩

/-- Proyección horizontal como combinación de los dos extremos del sector. -/
theorem equatorPlacement_sector {F : Set V} (c : ZMod n ↪ V) (size : 3 ≤ n) {x : V} {i : ZMod n}
    (sector : ∀ j, 0 < boundaryWeights G F x (c j) → j = i ∨ j = i+1) :
    harmonicPlacement G F (equatorPins c) x =
      boundaryWeights G F x (c i) • equatorPoint i + boundaryWeights G F x (c (i+1)) • equatorPoint (i+1) := by
  classical
  haveI : Fact (1 < n) := ⟨by omega⟩
  have ne : c i ≠ c (i+1) := by
    intro h
    have val := congrArg ZMod.val (add_eq_left.mp (c.injective h).symm)
    simp [ZMod.val_one] at val
  unfold harmonicPlacement
  rw [← Finset.sum_subset (Finset.subset_univ ({c i,c (i+1)} : Finset V)),Finset.sum_pair ne]
  · simp only [equatorPins_on c c.injective]
  · intro u _ off
    by_cases on : u ∈ Set.range c
    · obtain ⟨j,rfl⟩ := on
      have zero : ¬ 0 < boundaryWeights G F x (c j) := by
        intro pos
        rcases sector j pos with rfl | rfl <;> simp at off
      rw [le_antisymm (le_of_not_gt zero) (hitLimit_nonneg (transition_stochastic G) _ _ _ _),zero_smul]
    · rw [show equatorPins c u = 0 from dif_neg on,smul_zero]

private theorem sector_collapse {F : Set V} (c : ZMod n ↪ V) (size : 3 ≤ n) (x : V) (i : ZMod n)
    (sector : ∀ j, 0 < boundaryWeights G F x (c j) → j = i ∨ j = i+1)
    (zero : harmonicPlacement G F (equatorPins c) x = 0) : ∀ j, ¬ 0 < boundaryWeights G F x (c j) := by
  have sum := (equatorPlacement_sector c size sector).symm.trans zero
  obtain ⟨hi,hj⟩ := next_directions_independent size i _ _ sum
  intro j pos
  rcases sector j pos with h | h
  · exact (not_lt_of_ge hi.le) (h ▸ pos)
  · exact (not_lt_of_ge hj.le) (h ▸ pos)

/-- Geometría de la sección 5 anterior al argumento del estabilizador.
Los clavos y las posiciones de todos los vértices están fijados por la
medida de primer impacto y la frontera regular. -/
structure PoleDisks (G : Graph V) (n : ℕ) [NeZero n] where
  equator : ZMod n ↪ V
  north : V
  south : V
  apart : north ≠ south
  northOff : north ∉ Set.range equator
  southOff : south ∉ Set.range equator
  color : StableColor → Prop
  visible : VisibleCycle G color (fun i : ℤ => equator i)
  equatorMark : StableColor → Prop
  poleMark : StableColor → Prop
  middle : ∀ v, equatorMark (profile G v v) ↔ v ∈ Set.range equator
  ends : ∀ v, poleMark (profile G v v) ↔ v = north ∨ v = south
  sector : ∀ x, ∃ i, ∀ j, 0 < boundaryWeights G (markedSet G (fun r => equatorMark r ∨ poleMark r)) x (equator j) →
    j = i ∨ j = i+1
  injective : Function.Injective (harmonicPolePoint G (fun r => equatorMark r ∨ poleMark r) equator north south)

theorem PoleDisks.cases (d : PoleDisks G n) (size : 3 ≤ n) (three : ThreeConnected G.graph) :
    HasMirrorRoot G ∨ HasPlaneAfterTwo G := by
  classical
  let mark := fun r => d.equatorMark r ∨ d.poleMark r
  let F := markedSet G mark
  let D : Finset V := {d.north,d.south}
  have avoid (x : V) : x ∈ D ↔ x = d.north ∨ x = d.south := by simp [D]
  obtain ⟨total,vertical⟩ := harmonicPole_grams d.equator d.north d.south d.apart d.visible
    d.equatorMark d.poleMark mark d.middle d.ends
  apply two_poles_layer_cases _ d.injective total vertical d.north d.south
  intro x x₁ x₂
  by_contra neither
  have offD : x ∉ D := fun h => neither ((avoid x).mp h)
  let t := d.equator 0
  have inE : t ∈ Set.range d.equator := ⟨0,rfl⟩
  have tD : t ∉ D := by
    intro h
    rcases (avoid t).mp h with hn | hs
    · exact d.northOff (hn ▸ inE)
    · exact d.southOff (hs ▸ inE)
  have tf : t ∈ F := Or.inl ((d.middle t).mpr inE)
  have small : D.card ≤ 2 := by simp [D,d.apart]
  obtain ⟨u,uf,ud,pos⟩ := positive_pin_after_deletion G (D := (D : Set V)) ⟨x,offD⟩ ⟨t,tD⟩
    (three.2 D small _ _) tf
  have eqMark : d.equatorMark (profile G u u) :=
    (show d.equatorMark _ ∨ d.poleMark _ from uf).resolve_right fun hp => ud ((avoid u).mpr ((d.ends u).mp hp))
  obtain ⟨j,rfl⟩ := (d.middle u).mp eqMark
  obtain ⟨i,sector⟩ := d.sector x
  exact sector_collapse d.equator size x i sector (Prod.ext x₁ x₂) j pos

end PlanarWL
