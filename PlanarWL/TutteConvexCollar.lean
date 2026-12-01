import PlanarWL.PlanePatch
import PlanarWL.EquatorOrder
import PlanarWL.TutteWeights
import PlanarWL.PolygonJordanDrawing

/-! El anillo de la sección 3 para un ciclo facial estrictamente convexo.
El centro común es el promedio de los vértices del polígono. -/

namespace PlanarWL.Tutte

open PolygonSeparation (Plane)
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

/-- El prisma de la prueba es 3-conexo incluso si el disco original
tiene un separador formado por dos vértices del borde. -/
theorem collar_three_connected_of_internal {X : Type*} [Fintype X]
    (size : 3 ≤ n) (J : SimpleGraph X) (c : ZMod n ↪ X)
    (step : ∀ i, J.Adj (c i) (c (i+1))) (internal : InternallyThreeConnected J c) :
    ThreeConnected (collarGraph J (polygonGraph n) c) := by
  classical
  have count : 3 ≤ Fintype.card (ZMod n) := by simpa only [ZMod.card] using size
  apply collar_three_connected J _ c count
  · rintro i j ⟨_,h|h⟩
    · exact h ▸ step i
    · exact h ▸ (step j).symm
  · exact cycle_delete_one size _ (PolygonSeparation.step_adj size)
  intro D small x
  rcases internal.2 D small with connected | ⟨_,_,escapes⟩
  · have survivor : ∃ i, c i ∉ D := by
      by_contra! all
      have le := Finset.card_le_card_of_injOn c (s := Finset.univ) (t := D)
        (fun i _ => all i) c.injective.injOn
      simp only [Finset.card_univ] at le
      omega
    obtain ⟨i,hi⟩ := survivor
    exact ⟨i,hi,connected x ⟨c i,hi⟩⟩
  · exact escapes x

/-- Homotecia de razón dos que coloca la frontera exterior del prisma. -/
def outerCopy (center v : ℝ × ℝ) := center + (2 : ℝ) • (v-center)

omit [NeZero n] in
theorem StrictConvexRim.outer_copy_strict {q : ZMod n → Plane} (strict : StrictConvexRim q) (center : Plane) :
    StrictConvexRim (outerCopy center ∘ q) := by
  intro i
  obtain ⟨L,side,expose⟩ := strict i
  have val (v : Plane) : L (outerCopy center v) = L center + 2 * (L v-L center) := by
    simp [outerCopy]
  refine ⟨L,?_,?_⟩
  · simp only [Function.comp_apply,val,side]
  · intro j a b
    simp only [Function.comp_apply,val]
    linarith [expose j a b]

/-- Las dos direcciones incidentes forman una base del plano. Los valores
de las dos formas de apoyo separan sus coordenadas. -/
private theorem side_coordinates (u v : Plane) (L R : Plane →ₗ[ℝ] ℝ)
    (lu : L u = 0) (rv : R v = 0) (lv : L v < 0) (ru : R u < 0) (x : Plane) :
    ∃ a b : ℝ, x = a • u + b • v := by
  let B : Plane →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have applyB (z : Plane) : B z = z.1 • u + z.2 • v := rfl
  have inj : Function.Injective B := by
    intro s t eq
    rw [applyB,applyB] at eq
    have h := congrArg R eq
    have k := congrArg L eq
    simp only [map_add,map_smul,smul_eq_mul,rv,lu,mul_zero,zero_add,add_zero] at h k
    exact Prod.ext ((mul_left_inj' ru.ne).mp h) ((mul_left_inj' lv.ne).mp k)
  obtain ⟨z,h⟩ := LinearMap.surjective_of_injective inj x
  exact ⟨z.1,z.2,h.symm⟩

def rimCenter (q : ZMod n → Plane) : Plane := (n : ℝ)⁻¹ • ∑ i, q i

private theorem center_below {q : ZMod n → Plane} (size : 3 ≤ n) (i j : ZMod n)
    (L : Plane →ₗ[ℝ] ℝ) (bound : ∀ k, L (q k) ≤ L (q i)) (strict : L (q j) < L (q i)) :
    L (rimCenter q) < L (q i) := by
  have positive : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have total := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => bound k) ⟨j,Finset.mem_univ _,strict⟩
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at total
  simp only [rimCenter,map_smul,map_sum,smul_eq_mul,inv_mul_eq_div]
  exact (div_lt_iff₀ positive).mpr (by linarith)

/-- Para cada clavo, el centro está estrictamente entre las dos direcciones
incidentes. Las mismas direcciones dan coordenadas a cualquier vector del plano. -/
theorem StrictConvexRim.center_coordinates {q : ZMod n → Plane}
    (strict : StrictConvexRim q) (size : 3 ≤ n) (i : ZMod n) :
    let u := q (i-1) - q i
    let v := q (i+1) - q i
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ rimCenter q - q i = a • u + b • v) ∧
      ∀ x : Plane, ∃ a b : ℝ, x = a • u + b • v := by
  letI : Fact (1 < n) := ⟨by omega⟩
  have before : i-1 ≠ i := fun h => (one_ne_zero : (1:ZMod n)≠0) (sub_eq_self.mp h)
  have after : i ≠ i+1 := (PolygonSeparation.step_adj size i).ne
  have distinct := Article.prev_ne_next size i
  obtain ⟨L,sideL,lessL⟩ := strict (i-1)
  simp only [sub_add_cancel] at sideL lessL
  obtain ⟨R,sideR,lessR⟩ := strict i
  have lv := (lessL (i+1) distinct.symm after.symm).trans_eq sideL
  have ru := lessR (i-1) before distinct
  have allL (k : ZMod n) : L (q k) ≤ L (q i) := by
    by_cases a : k=i-1
    · exact a ▸ sideL.le
    by_cases b : k=i
    · exact b ▸ le_rfl
    exact ((lessL k a b).trans_eq sideL).le
  have allR (k : ZMod n) : R (q k) ≤ R (q i) := by
    by_cases a : k=i
    · exact a ▸ le_rfl
    by_cases b : k=i+1
    · exact b ▸ sideR.symm.le
    exact (lessR k a b).le
  have coord := side_coordinates (q (i-1)-q i) (q (i+1)-q i) L R
    (by rw [map_sub,sideL,sub_self]) (by rw [map_sub,sideR,sub_self])
    (by rw [map_sub]; linarith) (by rw [map_sub]; linarith)
  refine ⟨?_,coord⟩
  obtain ⟨a,b,h⟩ := coord (rimCenter q-q i)
  have left := center_below size i (i+1) L allL lv
  have right := center_below size i (i-1) R allR ru
  have ha := congrArg R h
  have hb := congrArg L h
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at ha hb
  refine ⟨a,b,?_,?_,h⟩
  · rw [←sideR,sub_self,mul_zero,add_zero] at ha
    exact pos_of_mul_neg_left (ha ▸ sub_neg.mpr right) (sub_neg.mpr ru).le
  · rw [sideL,sub_self,mul_zero,zero_add] at hb
    exact pos_of_mul_neg_left (hb ▸ sub_neg.mpr left) (sub_neg.mpr lv).le

/-- Cada clavo antiguo es una combinación estrictamente convexa de sus
dos vecinos del ciclo y su copia ampliada. En coordenadas centradas en
el clavo, los tres resortes están en equilibrio. -/
theorem StrictConvexRim.homothetic_weights {q : ZMod n → Plane} (strict : StrictConvexRim q)
    (size : 3 ≤ n) (i : ZMod n) :
    ∃ a b o : ℝ, 0<a ∧ 0<b ∧ 0<o ∧ a+b+o=1 ∧
      a • (q (i-1)-q i) + b • (q (i+1)-q i) + o • (outerCopy (rimCenter q) (q i)-q i) = 0 := by
  obtain ⟨⟨l,r,hl,hr,center⟩,_⟩ := strict.center_coordinates size i
  obtain ⟨a,b,o,ha,hb,ho,mass,pos⟩ := homothetic_triangle (q i) (q (i-1)) (q (i+1)) (rimCenter q)
    l r 2 hl hr (by norm_num) center
  change a • q (i-1) + b • q (i+1) + o • outerCopy (rimCenter q) (q i) = q i at pos
  refine ⟨a,b,o,ha,hb,ho,mass,?_⟩
  calc
    _ = (a • q (i-1) + b • q (i+1) + o • outerCopy (rimCenter q) (q i)) - (a+b+o) • q i := by
      simp only [smul_sub,add_smul]; abel
    _ = 0 := by rw [pos,mass,one_smul,sub_self]

end
end PlanarWL.Tutte
