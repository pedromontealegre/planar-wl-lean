import PlanarWL.TutteEmbedding

/-! La recta que une puntos medios de dos lados distintos de un polígono
estrictamente convexo corta su contorno exactamente en esos dos puntos. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open Fary.Wood (orient orient_mix)
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {q : ZMod n → Plane}

def rimMid (q : ZMod n → Plane) (i : ZMod n) : Plane :=
  (1/2:ℝ) • q i + (1/2:ℝ) • q (i+1)

omit [NeZero n] in
private theorem exposed_mid (strict : StrictConvexRim q) (size : 3 ≤ n) (i : ZMod n) :
    ∃ L : Plane →ₗ[ℝ] ℝ, L (q i)=L (q (i+1)) ∧ L (rimMid q i)=L (q i) ∧
      (∀ j, L (q j) ≤ L (q i)) ∧ ∀ j, j ≠ i → L (rimMid q j) < L (q i) := by
  obtain ⟨L,h,lower⟩ := strict i
  have bound (j) : L (q j) ≤ L (q i) := by
    by_cases e : j=i
    · exact e ▸ le_rfl
    by_cases f : j=i+1
    · exact f ▸ h.symm.le
    exact (lower j e f).le
  have mid (j) : L (rimMid q j) = (L (q j)+L (q (j+1)))/2 := by
    simp only [rimMid,map_add,map_smul,smul_eq_mul]; ring
  refine ⟨L,h,by rw [mid,←h]; ring,bound,?_⟩
  intro j ne
  rw [mid]
  by_cases succ : j=i+1
  · have k : j+1≠i := by
      intro eq
      have rev : j=i-1 := eq_sub_of_add_eq eq
      exact Article.prev_ne_next size i (rev.symm.trans succ)
    have different : j+1≠i+1 := fun e => ne (add_right_cancel e)
    linarith [lower (j+1) k different,bound j]
  · linarith [lower j ne succ,bound (j+1)]

private theorem param_of_orient_zero {a b z : Plane} (ne : a ≠ b)
    (flat : orient a b z=0) : ∃ t : ℝ, z = (1-t) • a+t • b := by
  change (b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)=0 at flat
  by_cases eq : b.1=a.1
  · have nz : b.2-a.2 ≠ 0 := sub_ne_zero.mpr fun h => ne (Prod.ext eq h).symm
    refine ⟨(z.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩ <;> dsimp
    · rw [eq] at flat ⊢
      have h : z.1=a.1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith only [flat] :
        (b.2-a.2)*(z.1-a.1)=0)).resolve_left nz)
      rw [h]; ring
    · field_simp; ring
  · have nz := sub_ne_zero.mpr eq
    refine ⟨(z.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩ <;> dsimp <;> field_simp
    · ring
    · linarith only [flat]

omit [NeZero n] in
private theorem mid_on (i : ZMod n) : rimMid q i ∈ openSegment ℝ (q i) (q (i+1)) :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

omit [NeZero n] in
private theorem chord_intersection (strict : StrictConvexRim q) (size : 3 ≤ n)
    {a b : ZMod n} (ab : a ≠ b) (i : ZMod n) {z : Plane}
    (hz : z ∈ segment ℝ (q i) (q (i+1))) (flat : orient (rimMid q a) (rimMid q b) z = 0) :
    z = rimMid q a ∨ z = rimMid q b := by
  obtain ⟨A,_,ma,upperA,lessA⟩ := exposed_mid strict size a
  obtain ⟨B,_,mb,upperB,lessB⟩ := exposed_mid strict size b
  have ltA := (lessA b ab.symm).trans_eq ma.symm
  have ltB := (lessB a ab).trans_eq mb.symm
  obtain ⟨t,ht⟩ := param_of_orient_zero (fun e => ltA.ne (congrArg A e.symm)) flat
  have linear (L : Plane →ₗ[ℝ] ℝ) :
      L z = (1-t)*L (rimMid q a)+t*L (rimMid q b) := by rw [ht,map_add,map_smul,map_smul]; rfl
  have bound (L : Plane →ₗ[ℝ] ℝ) (k : ℝ) (u : ∀ j, L (q j) ≤ k) : L z ≤ k := by
    obtain ⟨l,r,hl,hr,mass,place⟩ := hz
    rw [←place,map_add,map_smul,map_smul]
    change l*L (q i)+r*L (q (i+1)) ≤ k
    linarith only [mul_le_mul_of_nonneg_left (u i) hl,mul_le_mul_of_nonneg_left (u (i+1)) hr,
      show l*k+r*k=k by rw [←add_mul,mass,one_mul]]
  have left : 0 ≤ t := by
    by_contra! neg
    linarith only [linear A,(bound A _ upperA).trans_eq ma.symm,mul_pos_of_neg_of_neg neg (sub_neg.mpr ltA)]
  have right : t ≤ 1 := by
    by_contra! big
    linarith only [linear B,(bound B _ upperB).trans_eq mb.symm,mul_pos_of_neg_of_neg (sub_neg.mpr big) (sub_neg.mpr ltB)]
  rcases left.eq_or_lt with zero|pos
  · exact Or.inl (by simpa [←zero] using ht)
  rcases right.eq_or_lt with one|small
  · exact Or.inr (by simpa [one] using ht)
  obtain ⟨L,side,mid,_,others⟩ := exposed_mid strict size i
  have level : L z=L (q i) := by
    obtain ⟨l,r,_,_,mass,place⟩ := hz
    rw [←place,map_add,map_smul,map_smul,←side]
    change l*L (q i)+r*L (q i)=_
    rw [←add_mul,mass,one_mul]
  have weak (j) : L (rimMid q j) ≤ L (q i) := by
    by_cases e : j=i
    · exact e ▸ mid.le
    · exact (others j e).le
  have forced (u v w : ℝ) (hu : u ≤ w) (hv : v ≤ w) (e : (1-t)*u+t*v=w) : u=w ∧ v=w := by
    have eq : (1-t)*(w-u)+t*(w-v)=0 := by linarith only [e]
    have zeros := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr hu))
      (mul_nonneg left (sub_nonneg.mpr hv))).mp eq
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp zeros.1).resolve_left (sub_ne_zero.mpr small.ne'))).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp zeros.2).resolve_left pos.ne')).symm⟩
  have pair := forced _ _ _ (weak a) (weak b) ((linear L).symm.trans level)
  have ai : a=i := Classical.byContradiction fun ne => (others a ne).ne pair.1
  have bi : b=i := Classical.byContradiction fun ne => (others b ne).ne pair.2
  exact (ab (ai.trans bi.symm)).elim

omit [NeZero n] in
/-- La proyección afín cambia de signo exactamente en los dos lados elegidos. -/
theorem StrictConvexRim.chord_signs (strict : StrictConvexRim q) (size : 3 ≤ n)
    {a b : ZMod n} (ab : a ≠ b) :
    ∃ (L : Plane →ₗ[ℝ] ℝ) (k : ℝ), let h := fun i => L (q i)-k
      (∀ i, h i ≠ 0) ∧ ∀ i, (0 < h i ↔ 0 < h (i+1)) ↔ i ≠ a ∧ i ≠ b := by
  let r := rimMid q a
  let t := rimMid q b
  let L : Plane →ₗ[ℝ] ℝ :=
    (t.1-r.1) • LinearMap.snd ℝ ℝ ℝ - (t.2-r.2) • LinearMap.fst ℝ ℝ ℝ
  let H (z : Plane) := L z-L r
  have formula (z : Plane) : H z = orient r t z := by dsimp [H,L,orient]; ring
  have mid (i) : H (rimMid q i) = (H (q i)+H (q (i+1)))/2 := by
    simp only [H,rimMid,map_add,map_smul,smul_eq_mul]; ring
  have hr : H r=0 := sub_self _
  have ht : H t=0 := by rw [formula]; unfold orient; ring
  have draw := strict.drawing size
  have nz (i) : H (q i) ≠ 0 := by
    intro zero
    have ends := chord_intersection strict size ab i (left_mem_segment ℝ _ _) ((formula _).symm.trans zero)
    rcases ends with e|e
    · exact no_vertex_in_edge draw (PolygonSeparation.step_adj size a) i (e ▸ mid_on a)
    · exact no_vertex_in_edge draw (PolygonSeparation.step_adj size b) i (e ▸ mid_on b)
  refine ⟨L,L r,nz,?_⟩
  intro i
  change (0 < H (q i) ↔ 0 < H (q (i+1))) ↔ _
  have changes (z : H (rimMid q i)=0) : ¬ (0 < H (q i) ↔ 0 < H (q (i+1))) := by
    rw [mid] at z
    intro eq
    rcases lt_or_gt_of_ne (nz i) with s|s
    · have u := not_iff_not.mpr eq |>.mp (not_lt_of_ge s.le)
      exact (div_neg_of_neg_of_pos (add_neg_of_neg_of_nonpos s (le_of_not_gt u)) (by norm_num : (0:ℝ)<2)).ne z
    · exact (div_pos (add_pos s (eq.mp s)) (by norm_num : (0:ℝ)<2)).ne' z
  constructor
  · intro same
    exact ⟨fun e => changes (e ▸ hr) same,fun e => changes (e ▸ ht) same⟩
  · rintro ⟨ia,ib⟩
    have nozero (z : Plane) (on : z ∈ segment ℝ (q i) (q (i+1))) : H z ≠ 0 := by
      intro z0
      obtain ⟨L',side,_,_,less⟩ := exposed_mid strict size i
      have level : L' z=L' (q i) := by
        obtain ⟨s,v,_,_,m,eq⟩ := on
        rw [←eq,map_add,map_smul,map_smul,←side]
        change s*L' (q i)+v*L' (q i)=_
        rw [←add_mul,m,one_mul]
      rcases chord_intersection strict size ab i on ((formula _).symm.trans z0) with e|e
      · exact (less a ia.symm).ne (e ▸ level)
      · exact (less b ib.symm).ne (e ▸ level)
    have forward {x y : Plane} (safe : ∀ z ∈ segment ℝ x y, H z ≠ 0)
        (pos : 0 < H x) (non : H y ≠ 0) : 0 < H y := by
      apply lt_of_not_ge
      intro bad
      have neg := lt_of_le_of_ne bad non
      let d := H x-H y
      have hd : 0<d := sub_pos.mpr (neg.trans pos)
      let s := -H y/d
      let v := H x/d
      have mass : s+v=1 := by dsimp only [s,v]; rw [←add_div]; apply (div_eq_iff hd.ne').mpr; dsimp only [d]; ring
      apply safe (s • x+v • y) ⟨s,v,div_nonneg (neg_nonneg.mpr neg.le) hd.le,div_nonneg pos.le hd.le,mass,rfl⟩
      have mix : H (s • x+v • y) = s*H x+v*H y := by
        simp only [H,map_add,map_smul,smul_eq_mul]
        linear_combination L r * mass
      rw [mix]
      dsimp only [s,v]; ring
    exact ⟨fun pos => forward nozero pos (nz _),fun pos => forward (x:=q (i+1)) (y:=q i) (fun z hz => nozero z ((segment_symm ℝ (q (i+1)) (q i)) ▸ hz)) pos (nz _)⟩

end
end PlanarWL.Tutte
