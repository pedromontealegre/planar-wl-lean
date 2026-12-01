import PlanarWL.ConvexModels
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Variaciones unilaterales de los soportes del polar en la sección 6.1. -/

namespace PlanarWL.Core

open Matrix MeasureTheory Set
open scoped Classical Topology Pointwise

variable {s : Solid}

theorem Solid.polarRegion_isCompact (s : Solid) (h : Fin s.order → ℝ) : IsCompact (s.polarRegion h) := by
  let lower : Fin s.order → ℝ := fun i => -(∑ j ∈ Finset.univ.erase i, h j)
  have eq : s.polarRegion h = s.vertexMatrix.mulVecLin ⁻¹' Icc lower h := by
    ext x
    change (s.vertexMatrix *ᵥ x ≤ h) ↔ lower ≤ s.vertexMatrix *ᵥ x ∧ s.vertexMatrix *ᵥ x ≤ h
    refine ⟨fun hx => ⟨fun i => ?_,hx⟩,And.right⟩
    have sum := Finset.sum_erase_add Finset.univ (fun j => (s.vertexMatrix *ᵥ x) j) (Finset.mem_univ i)
    rw [s.sum_mulVec_zero] at sum
    have le := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hx j)
    dsimp [lower]
    linarith
  rw [eq]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr s.coordinateMap_injective)).isCompact_preimage isCompact_Icc

theorem Solid.polarVolume_pos (s : Solid) : 0 < s.polarVolume 1 := by
  have nb : s.polarRegion 1 ∈ 𝓝 (0 : Fin 3 → ℝ) := by
    have cont := s.vertexMatrix.mulVecLin.continuous_of_finiteDimensional
    have near (i : Fin s.order) : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), (s.vertexMatrix *ᵥ x) i < 1 :=
      ((continuous_apply i).comp cont).continuousAt.eventually_lt continuousAt_const (by simp)
    exact Filter.mem_of_superset (Filter.eventually_all.mpr near) fun x hx i => (hx i).le
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume nb).ne' (s.polarRegion_isCompact 1).measure_lt_top.ne

theorem Solid.polarVolume_scale (s : Solid) {c : ℝ} (pos : 0 < c) (h : Fin s.order → ℝ) :
    s.polarVolume (c • h) = c^3 * s.polarVolume h := by
  have region : s.polarRegion (c • h) = c • s.polarRegion h := by
    ext x
    constructor
    · intro hx
      refine ⟨c⁻¹ • x,?_,smul_inv_smul₀ pos.ne' x⟩
      change s.vertexMatrix *ᵥ (c⁻¹ • x) ≤ h
      rw [mulVec_smul]
      intro i
      exact (inv_mul_le_iff₀ pos).mpr (hx i)
    · rintro ⟨y,hy,rfl⟩
      change s.vertexMatrix *ᵥ (c • y) ≤ c • h
      rw [mulVec_smul]
      exact fun i => mul_le_mul_of_nonneg_left (hy i) pos.le
  simp [Solid.polarVolume,region,Measure.addHaar_smul_of_nonneg volume pos.le,ENNReal.toReal_ofReal (pow_nonneg pos.le 3)]

/-- Los dos vértices estrictamente por encima de todos los demás forman
una arista. Se interpola la forma separadora con otra que expone el segundo. -/
theorem Solid.adj_of_top_pair (s : Solid) (model : s.PolytopeModel) {i j : Fin s.order} (ne : i ≠ j)
    (w : Fin 3 → ℝ) (top : ∀ k, k ≠ i → k ≠ j →
      (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) i ∧
      (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) j) : s.graph.Adj i j := by
  have ordered {a b : Fin s.order} (diff : a ≠ b) (ab : (s.vertexMatrix *ᵥ w) b ≤ (s.vertexMatrix *ᵥ w) a)
      (others : ∀ k, k ≠ a → k ≠ b → (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) b) :
      s.graph.Adj a b := by
    obtain ⟨g,strict⟩ := model.vertices b
    let V := s.vertexMatrix
    let A := (V *ᵥ g) b - (V *ᵥ g) a
    let B := (V *ᵥ w) a - (V *ᵥ w) b
    have pa : 0 < A := sub_pos.mpr (strict a diff)
    have pb : 0 ≤ B := sub_nonneg.mpr ab
    apply (model.edges a b diff).mpr
    refine ⟨A • w + B • g,?_,?_⟩
    · simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,B,V]
      ring
    · intro k ka kb
      change (V *ᵥ (A • w + B • g)) k < (V *ᵥ (A • w + B • g)) a
      simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have low := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (others k ka kb) pa)
        (mul_le_mul_of_nonneg_left (strict k kb).le pb)
      dsimp [A,B,V] at low ⊢
      linarith only [low]
  rcases le_total ((s.vertexMatrix *ᵥ w) j) ((s.vertexMatrix *ᵥ w) i) with h | h
  · exact ordered ne h fun k a b => (top k a b).2
  · exact (ordered ne.symm h fun k b a => (top k a b).1).symm

/-- Si el par es una no arista, el incremento mixto positivo del volumen
es exactamente cero, incluso si las dos facetas del polar se tocan en un vértice. -/
theorem Solid.polarVolume_nonedge_add (s : Solid) (model : s.PolytopeModel) {i j : Fin s.order}
    (ne : i ≠ j) (off : ¬s.graph.Adj i j) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let e (k : Fin s.order) : Fin s.order → ℝ := Pi.single k 1
    s.polarVolume (1 + t • e i + u • e j) + s.polarVolume 1 =
      s.polarVolume (1 + t • e i) + s.polarVolume (1 + u • e j) := by
  let e (k : Fin s.order) : Fin s.order → ℝ := Pi.single k 1
  let A := s.polarRegion (1 + t • e i)
  let B := s.polarRegion (1 + u • e j)
  let C := s.polarRegion (1 + t • e i + u • e j)
  have one (i : Fin s.order) (t : ℝ) (x : Fin 3 → ℝ) :
      x ∈ s.polarRegion (1 + t • e i) ↔ (s.vertexMatrix *ᵥ x) i ≤ 1+t ∧ ∀ k, k ≠ i → (s.vertexMatrix *ᵥ x) k ≤ 1 := by
    change (∀ k, _ ≤ (1 + t • e i : Fin s.order → ℝ) k) ↔ _
    simp only [e,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    constructor
    · exact fun h => ⟨by simpa using h i,fun k hk => by simpa [hk] using h k⟩
    · rintro ⟨p,q⟩ k
      by_cases h : k = i
      · simpa [h] using p
      · simpa [h] using q k h
  have both (x : Fin 3 → ℝ) : x ∈ C ↔ (s.vertexMatrix *ᵥ x) i ≤ 1+t ∧ (s.vertexMatrix *ᵥ x) j ≤ 1+u ∧
      ∀ k, k ≠ i → k ≠ j → (s.vertexMatrix *ᵥ x) k ≤ 1 := by
    change (∀ k, _ ≤ (1 + t • e i + u • e j : Fin s.order → ℝ) k) ↔ _
    simp only [e,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    constructor
    · exact fun h => ⟨by simpa [ne] using h i,by simpa [ne.symm] using h j,
        fun k a b => by simpa [a,b] using h k⟩
    · rintro ⟨p,q,r⟩ k
      by_cases a : k = i
      · simpa [a,ne] using p
      by_cases b : k = j
      · simpa [b,ne.symm] using q
      · simpa [a,b] using r k a b
  have union : A ∪ B = C := by
    ext x
    rw [Set.mem_union,one i t,one j u,both]
    constructor
    · rintro (⟨p,q⟩ | ⟨p,q⟩)
      · exact ⟨p,by linarith [q j ne.symm],fun k a _ => q k a⟩
      · exact ⟨by linarith [q i ne],p,fun k _ b => q k b⟩
    · rintro ⟨p,q,r⟩
      by_cases a : (s.vertexMatrix *ᵥ x) i ≤ 1
      · exact Or.inr ⟨q,fun k b => by by_cases h : k = i; exact h ▸ a; exact r k h b⟩
      by_cases b : (s.vertexMatrix *ᵥ x) j ≤ 1
      · exact Or.inl ⟨p,fun k a => by by_cases h : k = j; exact h ▸ b; exact r k a h⟩
      exact (off (s.adj_of_top_pair model ne x fun k hi hj =>
        ⟨lt_of_le_of_lt (r k hi hj) (lt_of_not_ge a),lt_of_le_of_lt (r k hi hj) (lt_of_not_ge b)⟩)).elim
  have inter : A ∩ B = s.polarRegion 1 := by
    ext x
    rw [Set.mem_inter_iff,one i t,one j u]
    constructor
    · rintro ⟨⟨_,p⟩,_,q⟩ k
      by_cases h : k = i
      · exact q k (h ▸ ne)
      · exact p k h
    · intro h
      change ∀ k, (s.vertexMatrix *ᵥ x) k ≤ 1 at h
      exact ⟨⟨by linarith [h i],fun k _ => h k⟩,⟨by linarith [h j],fun k _ => h k⟩⟩
  have eq := measureReal_union_add_inter (μ := volume) (s := A) (t := B)
    (s.polarRegion_isCompact _).isClosed.measurableSet (s.polarRegion_isCompact _).measure_lt_top.ne
    (s.polarRegion_isCompact _).measure_lt_top.ne
  rwa [union,inter] at eq

end PlanarWL.Core
