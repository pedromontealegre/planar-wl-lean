import PlanarWL.HarmonicPlacement
import PlanarWL.Lens

/-! Pegado de los dibujos de las secciones 5 y 6.2 por las caras expuestas
del polígono o poliedro antes de perturbar los clavos. -/

namespace PlanarWL

open Filter
open scoped Topology

variable {V M : Type*} [Fintype V] [AddCommGroup M] [Module ℝ M]

/-- Hiperplano soporte de las posiciones iniciales de los clavos en F. -/
structure SupportingFace (F : Set V) (p : V → M) where
  height : M →ₗ[ℝ] ℝ
  level : ℝ
  bound : ∀ u ∈ F, height (p u) ≤ level

def SupportingFace.pins {F : Set V} {p : V → M} (face : SupportingFace F p) : Set V :=
  {u | u ∈ F ∧ face.height (p u) = face.level}

private theorem positive_pin {G : Graph V} {F : Set V} {v u : V}
    (pos : 0 < boundaryWeights G F v u) : u ∈ F := by
  by_contra off
  change 0 < hitLimit _ _ _ v u at pos
  rw [hitLimit_boundary_value G (· ∈ F) v u (Or.inr off)] at pos
  simp [indicator,off] at pos

/-- Un baricentro está en una cara expuesta exactamente cuando todos los
clavos con peso positivo pertenecen a esa cara. -/
theorem SupportingFace.placement_eq_iff {G : Graph V} {F : Set V} {p : V → M}
    (face : SupportingFace F p) (reaches : ∀ v, ∃ u ∈ F, G.graph.Reachable v u) (x : V) :
    face.height (harmonicPlacement G F p x) = face.level ↔
      ∀ u, 0 < boundaryWeights G F x u → u ∈ face.pins := by
  classical
  let w := boundaryWeights G F x
  have nn (u : V) : 0 ≤ w u := hitLimit_nonneg (transition_stochastic G) _ _ x u
  have sum : ∑ u, w u = 1 := hitLimit_row_sum G _ reaches x
  have nonneg (u : V) : 0 ≤ w u * (face.level-face.height (p u)) := by
    by_cases pos : 0 < w u
    · exact mul_nonneg (nn u) (sub_nonneg.mpr (face.bound u (positive_pin pos)))
    · rw [le_antisymm (le_of_not_gt pos) (nn u),zero_mul]
  have deficit : (∑ u, w u * (face.level-face.height (p u))) =
      face.level-face.height (harmonicPlacement G F p x) := by
    simp only [harmonicPlacement,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,sum,one_mul,w]
  constructor
  · intro on u pos
    have zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nonneg i).mp
      (deficit.trans (sub_eq_zero.mpr on.symm)) u (Finset.mem_univ _)
    exact ⟨positive_pin pos,(sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')).symm⟩
  · intro support
    have zero : ∀ u, w u * (face.level-face.height (p u)) = 0 := by
      intro u
      by_cases pos : 0 < w u
      · rw [(support u pos).2,sub_self,mul_zero]
      · rw [le_antisymm (le_of_not_gt pos) (nn u),zero_mul]
    exact (sub_eq_zero.mp (deficit.symm.trans (by simp [zero]))).symm

/-- Una coincidencia entre dos parches en t=0 restringe las dos filas de
pesos a los clavos de su cara común (posiblemente una sola esquina). -/
theorem common_face_support {G : Graph V} {F : Set V} {p : V → M}
    (reaches : ∀ v, ∃ u ∈ F, G.graph.Reachable v u) (a b : SupportingFace F p) {x y : V}
    (hx : ∀ u, 0 < boundaryWeights G F x u → u ∈ a.pins)
    (hy : ∀ u, 0 < boundaryWeights G F y u → u ∈ b.pins)
    (same : harmonicPlacement G F p x = harmonicPlacement G F p y) :
    ∀ u, 0 < boundaryWeights G F x u ∨ 0 < boundaryWeights G F y u → u ∈ a.pins ∩ b.pins := by
  have xa := (a.placement_eq_iff reaches x).mpr hx
  have yb := (b.placement_eq_iff reaches y).mpr hy
  rw [same] at xa
  rw [← same] at yb
  intro u h
  exact h.elim (fun pos => ⟨hx u pos,(b.placement_eq_iff reaches x).mp yb u pos⟩)
    (fun pos => ⟨(a.placement_eq_iff reaches y).mp xa u pos,hy u pos⟩)

/-- Dentro de un parche se usa su dibujo de Tutte. Entre parches apoyados
en caras distintas se usa la independencia afín en su intersección.
Un único parámetro positivo sirve simultáneamente para toda la nube. -/
theorem eventually_injective_patches {G : Graph V} {F : Set V}
    (reaches : ∀ v, ∃ u ∈ F, G.graph.Reachable v u) (rows : Function.Injective (boundaryWeights G F))
    (p : ℝ → V → Lens.Vec) (cont : ∀ u, ContinuousAt (fun t => p t u) 0)
    (patches : ∀ x y, x ≠ y →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), harmonicPlacement G F (p t) x ≠ harmonicPlacement G F (p t) y) ∨
      ∃ a b : SupportingFace F (p 0),
        (∀ u, 0 < boundaryWeights G F x u → u ∈ a.pins) ∧
        (∀ u, 0 < boundaryWeights G F y u → u ∈ b.pins) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineIndependent ℝ (fun u : ↥(a.pins ∩ b.pins) => p t u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (harmonicPlacement G F (p t)) := by
  apply Lens.eventually_injective
  · intro x
    unfold harmonicPlacement
    fun_prop (disch := apply cont)
  · intro x y ne same
    rcases patches x y ne with inside | ⟨a,b,hx,hy,independent⟩
    · exact inside
    · have support := common_face_support reaches a b hx hy same
      exact independent.mono fun t indep eq => ne (harmonicPlacement_separates (p t) indep reaches rows support eq)

end PlanarWL
