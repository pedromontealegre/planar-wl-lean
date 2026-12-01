import PlanarWL.TutteConvexCollar

/-! Las formas de apoyo que definen la frontera estrictamente convexa
también certifican que la poligonal se recorre sin cruces. -/

namespace PlanarWL.Tutte

open scoped Classical
variable {n : ℕ}

theorem StrictConvexRim.drawing {q : ZMod n → ℝ × ℝ} (strict : StrictConvexRim q)
    (size : 3 ≤ n) : Drawing (polygonGraph n) q := by
  let K := polygonGraph n
  have support {a b : ZMod n} (ab : K.Adj a b) :
      ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, L (q a)=L (q b) ∧ ∀ j, j≠a → j≠b → L (q j)<L (q a) := by
    rcases ab.2 with h|h
    · subst b; exact strict a
    · subst a
      obtain ⟨L,side,less⟩ := strict b
      exact ⟨L,side.symm,fun j s t => (less j t s).trans_eq side⟩
  have flat {a b z : ℝ × ℝ} (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (eq : L a=L b) (on : z∈openSegment ℝ a b) :
      L z=L a := by
    obtain ⟨s,t,_,_,mass,rfl⟩ := on
    simp only [map_add,map_smul,smul_eq_mul,←eq,←add_mul,mass,one_mul]
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    by_contra ne
    by_cases succ : j=i+1
    · subst j
      obtain ⟨L,one,both⟩ := strict (i-1)
      simp only [sub_add_cancel] at one both
      have bad := (both (i+1) (Article.prev_ne_next size i).symm (Ne.symm ne)).trans_eq one
      exact bad.ne (congrArg L eq.symm)
    · obtain ⟨L,_,less⟩ := strict i
      exact (less j (Ne.symm ne) succ).ne (congrArg L eq.symm)
  · intro a b x ab xa xb hit
    obtain ⟨L,side,less⟩ := support ab
    exact (less x xa xb).ne (flat L side hit)
  · intro a b c d ab cd direct reverse
    obtain ⟨L,side,less⟩ := support ab
    have bound (j : ZMod n) : L (q j)≤L (q a) := by
      by_cases l : j=a
      · exact l ▸ le_rfl
      by_cases r : j=b
      · exact r ▸ side.symm.le
      exact (less j l r).le
    apply Set.disjoint_left.mpr
    intro z one two
    have level := flat L side one
    obtain ⟨s,t,hs,ht,mass,place⟩ := two
    rw [←place,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at level
    have zero : s*(L (q a)-L (q c))+t*(L (q a)-L (q d))=0 := by
      linear_combination L (q a)*mass-level
    have both := add_eq_zero_iff_of_nonneg (mul_nonneg hs.le (sub_nonneg.mpr (bound c)))
      (mul_nonneg ht.le (sub_nonneg.mpr (bound d)))
    have ends (i : ZMod n) (eq : L (q a)-L (q i)=0) : i=a ∨ i=b := by
      by_cases ha : i=a
      · exact Or.inl ha
      by_cases hb : i=b
      · exact Or.inr hb
      exact ((sub_pos.mpr (less i ha hb)).ne' eq).elim
    have pair := both.mp zero
    rcases ends c ((mul_eq_zero.mp pair.1).resolve_left hs.ne') with rfl|rfl <;>
      rcases ends d ((mul_eq_zero.mp pair.2).resolve_left ht.ne') with rfl|rfl
    · exact cd.ne rfl
    · exact direct ⟨rfl,rfl⟩
    · exact reverse ⟨rfl,rfl⟩
    · exact cd.ne rfl

end PlanarWL.Tutte
