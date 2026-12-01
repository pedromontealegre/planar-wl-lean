import PlanarWL.TutteRimChord

/-! Un equilibrio afín no nulo de los vértices de un polígono estrictamente
convexo tiene cuatro coeficientes de signos alternados en el orden del borde. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

private theorem val_step (size : 3 ≤ n) (i : ZMod n) :
    (i+1).val = if i.val+1<n then i.val+1 else 0 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega : n≠1)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi := ZMod.val_lt i
    rw [show i.val+1=n by omega,Nat.mod_self]

private theorem propagate_iff {a b c d e : Prop} (same : (a ↔ b) ↔ (c ↔ d)) :
    (((a ↔ e) ↔ c) ↔ ((b ↔ e) ↔ d)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all

private theorem interval_signs (size : 3 ≤ n) {l r : ZMod n} (first : 0<l.val) (order : l.val ≤ r.val)
    {h : ZMod n → ℝ} (steps : ∀ i, (0<h i ↔ 0<h (i+1)) ↔ i≠((l.val-1:ℕ):ZMod n) ∧ i≠r) :
    ∃ sign : Prop, ∀ i, (0<h i ↔ sign) ↔ (l.val ≤ i.val ∧ i.val ≤ r.val) := by
  let A (i : ZMod n) := l.val ≤ i.val ∧ i.val ≤ r.val
  let cut : ZMod n := (l.val-1:ℕ)
  have cutval : cut.val=l.val-1 := ZMod.val_natCast_of_lt (by have := ZMod.val_lt l; omega)
  have border (i : ZMod n) : (A i ↔ A (i+1)) ↔ i≠cut ∧ i≠r := by
    have ic : i=cut ↔ i.val=cut.val := ⟨congrArg _,fun e => ZMod.val_injective n e⟩
    have ir : i=r ↔ i.val=r.val := ⟨congrArg _,fun e => ZMod.val_injective n e⟩
    rw [ne_eq,ne_eq,ic,ir,cutval]
    dsimp only [A]
    rw [val_step size]
    have vi := ZMod.val_lt i
    have vr := ZMod.val_lt r
    split_ifs <;> omega
  let sign : Prop := 0<h l
  have propagate (i : ZMod n) : (((0<h i ↔ sign) ↔ A i) ↔ ((0<h (i+1) ↔ sign) ↔ A (i+1))) := by
    have same : (0<h i ↔ 0<h (i+1)) ↔ (A i ↔ A (i+1)) := (steps i).trans (border i).symm
    exact propagate_iff same
  have at_l : (0<h l ↔ sign) ↔ A l := by simp [sign,A,order]
  have at_step (k : ℕ) : (0<h (l+k) ↔ sign) ↔ A (l+k) := by
    induction k with
    | zero => simpa using at_l
    | succ k ih => simpa only [Nat.cast_succ,←add_assoc] using (propagate (l+k)).mp ih
  refine ⟨sign,fun i => ?_⟩
  simpa using at_step (i-l).val

def AlternatingCoefficients (g : ZMod n → ℝ) : Prop :=
  ∃ i j k l : ZMod n, i.val<j.val ∧ j.val<k.val ∧ k.val<l.val ∧
    ((0<g i ∧ g j<0 ∧ 0<g k ∧ g l<0) ∨ (g i<0 ∧ 0<g j ∧ g k<0 ∧ 0<g l))

private theorem affine_zero {q : ZMod n → Plane} {g : ZMod n → ℝ}
    (mass : ∑ i, g i=0) (moment : ∑ i, g i • q i=0) (L : Plane →ₗ[ℝ] ℝ) (k : ℝ) :
    ∑ i, g i*(L (q i)-k)=0 := by
  have eq := congrArg L moment
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at eq
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass,zero_mul,sub_zero,eq]

private theorem alternates_of_first_positive {q : ZMod n → Plane} (strict : StrictConvexRim q)
    (size : 3 ≤ n) {g : ZMod n → ℝ} (mass : ∑ i, g i=0) (moment : ∑ i, g i • q i=0)
    {a : ZMod n} (positive : 0<g a) (first : ∀ j, g j<0 → a.val<j.val) : AlternatingCoefficients g := by
  classical
  let N := Finset.univ.filter fun i => g i<0
  have mem (i) : i∈N ↔ g i<0 := by simp [N]
  have neg : N.Nonempty := by
    by_contra empty
    have all (i) : 0 ≤ g i := le_of_not_gt fun h => empty ⟨i,(mem i).2 h⟩
    exact (Finset.sum_pos' (fun i _ => all i) ⟨a,Finset.mem_univ _,positive⟩).ne' mass
  obtain ⟨l,hl,low⟩ := N.exists_min_image ZMod.val neg
  obtain ⟨r,hr,high⟩ := N.exists_max_image ZMod.val neg
  have al := first l ((mem _).mp hl)
  by_contra no
  have block (i : ZMod n) : 0<g i → ¬(l.val ≤ i.val ∧ i.val ≤ r.val) := by
    rintro pos ⟨left,right⟩
    have ne (j) (hj : j∈N) : i.val ≠ j.val := fun e => ((mem j).mp hj).asymm (ZMod.val_injective n e ▸ pos)
    exact no ⟨a,l,i,r,al,lt_of_le_of_ne left (ne l hl).symm,lt_of_le_of_ne right (ne r hr),
      Or.inl ⟨positive,(mem _).mp hl,pos,(mem _).mp hr⟩⟩
  let cut : ZMod n := (l.val-1:ℕ)
  have order := low r hr
  have cr : cut≠r := by
    have vc : cut.val=l.val-1 := ZMod.val_natCast_of_lt (by have := ZMod.val_lt l; omega)
    intro e
    rw [e] at vc
    omega
  obtain ⟨L,k,nz,steps⟩ := strict.chord_signs size cr
  let h (i : ZMod n) := L (q i)-k
  obtain ⟨sign,position⟩ := interval_signs size (by omega : 0<l.val) order (h:=h) steps
  have inN (i) (hi : g i<0) := And.intro (low i ((mem _).mpr hi)) (high i ((mem _).mpr hi))
  have eq : ∑ i, g i*h i=0 := affine_zero mass moment L k
  by_cases dir : sign
  · have nonpos (i) : g i*h i ≤ 0 := by
      rcases lt_trichotomy (g i) 0 with u|u|u
      · have v := (position i).mpr (inN i u)
        exact mul_nonpos_of_nonpos_of_nonneg u.le (v.mpr dir).le
      · simp [u]
      · have v : ¬0<h i := fun pos => block i u ((position i).mp (iff_of_true pos dir))
        exact mul_nonpos_of_nonneg_of_nonpos u.le (le_of_not_gt v)
    have lt : g a*h a<0 := mul_neg_of_pos_of_neg positive
      (lt_of_le_of_ne (le_of_not_gt fun pos => block a positive ((position a).mp (iff_of_true pos dir))) (nz a))
    exact (Finset.sum_neg' (fun i _ => nonpos i) ⟨a,Finset.mem_univ _,lt⟩).ne eq
  · have outside (i) (hi : 0<g i) : 0<h i := by
      by_contra hn
      exact block i hi ((position i).mp (iff_of_false hn dir))
    have nonneg (i) : 0 ≤ g i*h i := by
      rcases lt_trichotomy (g i) 0 with u|u|u
      · exact mul_nonneg_of_nonpos_of_nonpos u.le (le_of_not_gt (mt ((position i).mpr (inN i u)).mp dir))
      · simp [u]
      · exact mul_nonneg u.le (outside i u).le
    exact (Finset.sum_pos' (fun i _ => nonneg i) ⟨a,Finset.mem_univ _,mul_pos positive (outside a positive)⟩).ne' eq

theorem StrictConvexRim.alternating_coefficients {q : ZMod n → Plane} (strict : StrictConvexRim q)
    (size : 3 ≤ n) {g : ZMod n → ℝ} (mass : ∑ i, g i=0) (moment : ∑ i, g i • q i=0)
    (nonzero : ∃ i, g i ≠ 0) : AlternatingCoefficients g := by
  classical
  let S := Finset.univ.filter fun i => g i ≠ 0
  have mem (i) : i∈S ↔ g i ≠ 0 := by simp [S]
  obtain ⟨v,hv⟩ := nonzero
  obtain ⟨a,ha,first⟩ := S.exists_min_image ZMod.val ⟨v,(mem _).mpr hv⟩
  rcases lt_or_gt_of_ne ((mem _).mp ha) with neg|pos
  · let f (i : ZMod n) := -g i
    have alt := alternates_of_first_positive strict size (g:=f) (by simp [f,mass]) (by simp [f,neg_smul,moment])
      (neg_pos.mpr neg : 0<f a) (by
        intro j hj
        have hp : 0<g j := neg_neg_iff_pos.mp hj
        exact lt_of_le_of_ne (first j ((mem j).mpr hp.ne')) fun e => neg.asymm ((ZMod.val_injective n e).symm ▸ hp))
    obtain ⟨i,j,k,l,ij,jk,kl,h⟩ := alt
    refine ⟨i,j,k,l,ij,jk,kl,?_⟩
    simpa only [f,neg_pos,neg_neg_iff_pos,or_comm] using h
  · apply alternates_of_first_positive strict size mass moment pos
    intro j hj
    exact lt_of_le_of_ne (first j ((mem j).mpr hj.ne)) fun e => hj.asymm (ZMod.val_injective n e ▸ pos)

end
end PlanarWL.Tutte
