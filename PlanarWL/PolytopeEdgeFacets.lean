import PlanarWL.PolytopeEdgePaths
import Mathlib.Data.Matrix.Rank

/-! Por una arista de un 3-politopo pasan dos planos soporte distintos que
contienen un tercer vértice. Se obtienen en los extremos del intervalo de
normales admisibles, normalizado por la condición de origen interior. -/

namespace PlanarWL.Article.Polytope

open Set Matrix Filter
open scoped Topology Classical
noncomputable section

variable {B : Type} {J : SimpleGraph B} {X : B → Vec}

structure Support (X : B → Vec) where
  normal : Vec
  bound : ∀ i, X i ⬝ᵥ normal ≤ 1

def Support.corners (F : Support X) : Set B := {i | X i ⬝ᵥ F.normal = 1}

theorem Support.below (F : Support X) {i : B} (hi : i ∉ F.corners) : X i ⬝ᵥ F.normal < 1 :=
  lt_of_le_of_ne (F.bound i) hi

theorem Support.exposed (F : Support X) : ExposedCorners X F.corners :=
  ⟨F.normal,fun _ h => h,fun _ => F.below⟩

theorem Support.complement_connected [Fintype B] (F : Support X) (P : Skeleton J X) :
    (J.induce F.cornersᶜ).Preconnected := by
  have same : F.cornersᶜ = {i | -1 < X i ⬝ᵥ (-F.normal)} := by
    ext i
    simp only [mem_compl_iff,mem_setOf_eq,dotProduct_neg,neg_lt_neg_iff]
    exact ⟨F.below,fun lt => lt.ne⟩
  rw [same]
  exact P.superlevel _ _

/-- Al restringir a un plano soporte se conservan exactamente las aristas
entre sus vértices. Una inclinación pequeña extiende un soporte de la cara. -/
theorem Support.skeleton [Fintype B] (F : Support X) (P : Skeleton J X) :
    Skeleton (J.induce F.corners) (fun a : F.corners => X a) := by
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨w,peak⟩ := P.vertex i
    exact ⟨w,fun j ne => peak j (fun eq => ne (Subtype.ext eq))⟩
  intro i j ne
  change J.Adj i.val j.val ↔ _
  rw [P.edge i j (fun eq => ne (Subtype.ext eq))]
  constructor
  · rintro ⟨w,eq,low⟩
    exact ⟨w,eq,fun k ki kj => low k (fun h => ki (Subtype.ext h)) (fun h => kj (Subtype.ext h))⟩
  · rintro ⟨w,eq,low⟩
    have hi : X i ⬝ᵥ F.normal = 1 := i.property
    have hj : X j ⬝ᵥ F.normal = 1 := j.property
    obtain ⟨t,pt,keep⟩ := tilt X F.normal w
    refine ⟨F.normal+t • w,by simp only [dotProduct_add,dotProduct_smul,hi,hj,eq],?_⟩
    intro k ki kj
    by_cases on : k ∈ F.corners
    · have small := low ⟨k,on⟩ (fun h => ki (congrArg Subtype.val h)) (fun h => kj (congrArg Subtype.val h))
      change X k ⬝ᵥ F.normal = 1 at on
      simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,on,hi,add_lt_add_iff_left]
      exact mul_lt_mul_of_pos_left small pt
    · exact keep k i (hi ▸ F.below on)

theorem positive_height (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) {d : Vec} (ne : d ≠ 0) :
    ∃ k, 0 < X k ⬝ᵥ d := by
  by_contra! below
  let L : Vec →ₗ[ℝ] ℝ := {
    toFun x := x ⬝ᵥ d
    map_add' x y := add_dotProduct x y d
    map_smul' t x := smul_dotProduct t x d }
  have contained : convexHull ℝ (range X) ⊆ {x | L x ≤ 0} :=
    convexHull_min (by rintro _ ⟨k,rfl⟩; exact below k) (convex_halfSpace_le L.isLinear 0)
  have cont : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
  have around : convexHull ℝ (range X) ∈ 𝓝 ((0 : ℝ) • d) := by
    simpa only [zero_smul] using mem_interior_iff_mem_nhds.mp origin
  have near := (cont.continuousAt (x := 0)).tendsto.eventually (show ∀ᶠ x in 𝓝 ((0 : ℝ) • d),
    x ∈ convexHull ℝ (range X) from around)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,hit⟩ := (pos.and (mem_nhdsWithin_of_mem_nhds near)).exists
  have bound : (t • d) ⬝ᵥ d ≤ 0 := contained hit
  rw [smul_dotProduct,smul_eq_mul] at bound
  exact (not_lt_of_ge bound) (mul_pos pt ((dotProduct_self_star_pos_iff (v := d)).mpr ne))

private theorem common_normal (x y : Vec) : ∃ d : Vec, d ≠ 0 ∧ x ⬝ᵥ d = 0 ∧ y ⬝ᵥ d = 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![x,y]
  by_contra! none
  have inj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    by_contra ne
    have first : x ⬝ᵥ v = 0 := congrFun hv 0
    have last : y ⬝ᵥ v = 0 := congrFun hv 1
    exact none v ne first last))
  have small := LinearMap.finrank_le_finrank_of_injective inj
  simp at small

/-- Primer vértice que alcanza nivel uno al desplazar la normal en el sentido d. -/
private theorem slide [Fintype B] {w d : Vec} {a b : B} (ha : X a ⬝ᵥ w = 1) (hb : X b ⬝ᵥ w = 1)
    (others : ∀ k, k ≠ a → k ≠ b → X k ⬝ᵥ w < 1) (da : X a ⬝ᵥ d = 0) (db : X b ⬝ᵥ d = 0)
    (somePos : ∃ k, 0 < X k ⬝ᵥ d) :
    ∃ t : ℝ, 0 < t ∧ (∀ k, X k ⬝ᵥ (w+t • d) ≤ 1) ∧ ∃ k, 0 < X k ⬝ᵥ d ∧ X k ⬝ᵥ (w+t • d) = 1 := by
  let S := {k | 0 < X k ⬝ᵥ d}
  let time (k : B) := (1-X k ⬝ᵥ w)/(X k ⬝ᵥ d)
  obtain ⟨k,pos,first⟩ := S.exists_min_image time S.toFinite somePos
  have off {v : B} (hv : v ∈ S) : v ≠ a ∧ v ≠ b := by
    exact ⟨fun eq => (eq ▸ hv : 0 < X a ⬝ᵥ d).ne' da,fun eq => (eq ▸ hv : 0 < X b ⬝ᵥ d).ne' db⟩
  have pt : 0 < time k := div_pos (sub_pos.mpr (others k (off pos).1 (off pos).2)) pos
  refine ⟨time k,pt,fun v => ?_,k,pos,?_⟩
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
    by_cases hv : v ∈ S
    · have cmp := (le_div_iff₀ (show 0 < X v ⬝ᵥ d from hv)).mp (first v hv)
      linarith only [cmp]
    · have base : X v ⬝ᵥ w ≤ 1 := by
        by_cases va : v = a
        · exact va ▸ ha.le
        by_cases vb : v = b
        · exact vb ▸ hb.le
        exact (others v va vb).le
      have sign := mul_nonpos_of_nonneg_of_nonpos pt.le (le_of_not_gt hv)
      linarith
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,time]
    field_simp [ne_of_gt (show 0 < X k ⬝ᵥ d from pos)]

/-- Los extremos del intervalo de normales dan dos caras distintas.
Cada una contiene la arista y al menos otro vértice. -/
theorem Skeleton.incident_supports [Fintype B] (P : Skeleton J X)
    (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) {a b : B} (ab : J.Adj a b) :
    ∃ F H : Support X, a ∈ F.corners ∧ b ∈ F.corners ∧ a ∈ H.corners ∧ b ∈ H.corners ∧
      (∃ k ∈ F.corners, k ≠ a ∧ k ≠ b) ∧ (∃ k ∈ H.corners, k ≠ a ∧ k ≠ b) ∧ F.corners ≠ H.corners := by
  obtain ⟨w,tie,low⟩ := (P.edge a b ab.ne).mp ab
  obtain ⟨d,ne,da,db⟩ := common_normal (X a) (X b)
  obtain ⟨k,hk⟩ := positive_height origin ne
  have ka : k ≠ a := fun eq => (eq ▸ hk : 0 < X a ⬝ᵥ d).ne' da
  have kb : k ≠ b := fun eq => (eq ▸ hk : 0 < X b ⬝ᵥ d).ne' db
  have wn : w ≠ 0 := by
    intro eq
    simpa only [eq,dotProduct_zero,lt_self_iff_false] using low k ka kb
  obtain ⟨v,hv⟩ := positive_height origin wn
  have height : 0 < X a ⬝ᵥ w := by
    by_cases va : v = a
    · exact va ▸ hv
    by_cases vb : v = b
    · exact tie ▸ (vb ▸ hv)
    exact hv.trans (low _ va vb)
  let u := (X a ⬝ᵥ w)⁻¹ • w
  have ua : X a ⬝ᵥ u = 1 := by simp [u,dotProduct_smul,height.ne']
  have ub : X b ⬝ᵥ u = 1 := by simpa only [u,dotProduct_smul,←tie] using ua
  have strict (v : B) (va : v ≠ a) (vb : v ≠ b) : X v ⬝ᵥ u < 1 := by
    change X v ⬝ᵥ ((X a ⬝ᵥ w)⁻¹ • w) < 1
    rw [dotProduct_smul,smul_eq_mul,←div_eq_inv_mul,div_lt_one height]
    exact low v va vb
  obtain ⟨t,pt,one,c,hc,fc⟩ := slide ua ub strict da db ⟨k,hk⟩
  obtain ⟨s,ps,two,e,he,ge⟩ := slide ua ub strict (by simp only [dotProduct_neg,da,neg_zero] : X a ⬝ᵥ (-d) = 0)
    (by simp [dotProduct_neg,db]) (positive_height origin (neg_ne_zero.mpr ne))
  let F : Support X := ⟨u+t • d,one⟩
  let H : Support X := ⟨u+s • (-d),two⟩
  have eqs (v : B) (x : X v ⬝ᵥ u = 1) (y : X v ⬝ᵥ d = 0) : v ∈ F.corners ∧ v ∈ H.corners := by
    simp [Support.corners,F,H,dotProduct_add,dotProduct_smul,dotProduct_neg,x,y]
  have ha := eqs a ua da
  have hb := eqs b ub db
  have neg : X e ⬝ᵥ d < 0 := by simpa only [dotProduct_neg,neg_pos] using he
  refine ⟨F,H,ha.1,hb.1,ha.2,hb.2,⟨c,fc,fun eq => hc.ne' (eq ▸ da),fun eq => hc.ne' (eq ▸ db)⟩,
    ⟨e,ge,fun eq => neg.ne (eq ▸ da),fun eq => neg.ne (eq ▸ db)⟩,?_⟩
  intro same
  have other : c ∈ H.corners := same ▸ (show c ∈ F.corners from fc)
  change X c ⬝ᵥ (u+s • (-d)) = 1 at other
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_neg] at fc other
  linarith only [fc,other,mul_pos pt hc,mul_pos ps hc]

end
end PlanarWL.Article.Polytope
