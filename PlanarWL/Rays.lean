import PlanarWL.Geometry
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Reconstrucción de una sección circular etiquetada a partir de dos
histogramas de proyecciones. La prueba usa el punto discrepante de máxima
primera coordenada y funciona para cualquier ángulo entre los dos ejes. -/

namespace PlanarWL

@[ext] structure UnitRay where
  x : ℝ
  y : ℝ
  unit : x*x + y*y = 1

namespace UnitRay

def dot (a b : UnitRay) : ℝ := a.x*b.x + a.y*b.y
private def det (a b : UnitRay) : ℝ := a.x*b.y - a.y*b.x

def horizontal : UnitRay := ⟨1, 0, by norm_num⟩
def flip (a : UnitRay) : UnitRay := ⟨a.x, -a.y, by simpa using a.unit⟩

@[simp] theorem flip_flip (a : UnitRay) : a.flip.flip = a := by ext <;> simp [flip]

def reflect (a v : UnitRay) : UnitRay where
  x := a.x * dot a v - a.y * (-det a v)
  y := a.y * dot a v + a.x * (-det a v)
  unit := by
    unfold dot det
    calc
      _ = (a.x*a.x+a.y*a.y)^2 * (v.x*v.x+v.y*v.y) := by ring
      _ = 1 := by rw [a.unit,v.unit]; norm_num

private theorem resolve_x (a v : UnitRay) : a.x * dot a v - a.y * det a v = v.x := by
  unfold dot det
  linear_combination v.x * a.unit

private theorem resolve_y (a v : UnitRay) : a.y * dot a v + a.x * det a v = v.y := by
  unfold dot det
  linear_combination v.y * a.unit

private theorem circle (a v : UnitRay) : dot a v ^ 2 + det a v ^ 2 = 1 := by
  unfold dot det
  calc
    _ = (a.x*a.x+a.y*a.y) * (v.x*v.x+v.y*v.y) := by ring
    _ = _ := by rw [a.unit,v.unit,one_mul]

theorem projection {a v w : UnitRay} (eq : dot a w = dot a v) : w = v ∨ w = a.reflect v := by
  have sq : det a w ^ 2 = det a v ^ 2 := by linarith [circle a w,circle a v, congrArg (· ^ 2) eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with same | opposite
  · left
    ext
    · rw [← resolve_x a w, ← resolve_x a v, eq, same]
    · rw [← resolve_y a w, ← resolve_y a v, eq, same]
  · right
    ext
    · rw [← resolve_x a w, eq, opposite]; rfl
    · rw [← resolve_y a w, eq, opposite]; rfl

theorem same_x {u v : UnitRay} (h : u.x = v.x) : u = v ∨ u = v.flip := by
  have sq : u.y^2 = v.y^2 := by nlinarith [u.unit,v.unit,congrArg (· ^ 2) h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hy | hy
  · exact Or.inl (UnitRay.ext h hy)
  · exact Or.inr (UnitRay.ext h hy)

def orient (reverse : Bool) (u : UnitRay) : UnitRay := if reverse then u.flip else u

@[simp] theorem orient_x (s : Bool) (u : UnitRay) : (orient s u).x = u.x := by
  cases s <;> rfl

@[simp] theorem orient_twice (s : Bool) (u : UnitRay) : orient s (orient s u) = u := by
  cases s <;> simp [orient]

theorem dot_orient (s : Bool) (u v : UnitRay) :
    (orient s u).dot (orient s v) = u.dot v := by
  cases s <;> simp [orient,flip,dot]

theorem orient_axis (s : Bool) {u : UnitRay} (h : u.y = 0) : orient s u = u := by
  cases s
  · rfl
  · apply UnitRay.ext (by rfl)
    change -u.y = u.y
    rw [h,neg_zero]

noncomputable def radius (u v : ℝ) : ℝ := Real.sqrt (u^2 + v^2)

theorem radius_sq (u v : ℝ) : radius u v ^ 2 = u^2 + v^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem coords_zero {u v : ℝ} (h : radius u v = 0) : u = 0 ∧ v = 0 := by
  have e := radius_sq u v
  rw [h] at e
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

noncomputable def direction (u v : ℝ) : UnitRay :=
  if h : radius u v = 0 then horizontal else
    ⟨u / radius u v, v / radius u v, by
      field_simp [h]
      nlinarith [radius_sq u v]⟩

theorem direction_x (u v : ℝ) : radius u v * (direction u v).x = u := by
  by_cases h : radius u v = 0
  · rw [h,zero_mul,(coords_zero h).1]
  · field_simp [direction,h]

theorem direction_y (u v : ℝ) : radius u v * (direction u v).y = v := by
  by_cases h : radius u v = 0
  · rw [h,zero_mul,(coords_zero h).2]
  · field_simp [direction,h]

theorem direction_axis (u : ℝ) : (direction u 0).y = 0 := by
  by_cases h : radius u 0 = 0 <;> simp [direction,h,horizontal]

theorem direction_dot (u v x y : ℝ) :
    radius u v * radius x y * (direction u v).dot (direction x y) = u*x + v*y := by
  calc
    _ = (radius u v * (direction u v).x) * (radius x y * (direction x y).x) +
        (radius u v * (direction u v).y) * (radius x y * (direction x y).y) := by unfold dot; ring
    _ = _ := by rw [direction_x,direction_x,direction_y,direction_y]

theorem reflect_involutive (a : UnitRay) : Function.Involutive a.reflect := by
  have d (v) : dot a (a.reflect v) = dot a v := by
    change a.x * (a.x * dot a v - a.y * (-det a v)) + a.y * (a.y * dot a v + a.x * (-det a v)) = _
    linear_combination (dot a v) * a.unit
  have t (v) : det a (a.reflect v) = -det a v := by
    change a.x * (a.y * dot a v + a.x * (-det a v)) - a.y * (a.x * dot a v - a.y * (-det a v)) = _
    linear_combination (-det a v) * a.unit
  intro v
  apply UnitRay.ext
  · change a.x * dot a (a.reflect v) - a.y * (-det a (a.reflect v)) = _
    rw [d,t,neg_neg,resolve_x]
  · change a.y * dot a (a.reflect v) + a.x * (-det a (a.reflect v)) = _
    rw [d,t,neg_neg,resolve_y]

theorem reflect_self (a : UnitRay) : a.reflect a = a := by
  ext <;> simp [reflect,dot,det,a.unit,mul_comm a.x a.y]

private theorem grow {a v : UnitRay} (hx : v.x < a.x) (side : 0 < a.y * v.y) :
    v.x < (a.reflect v).x := by
  have den : 0 < a.y * (v.y+a.y) := by nlinarith [mul_self_nonneg a.y]
  have dotpos : 0 < 1 + dot a v := by
    have hy : v.y + a.y ≠ 0 := (mul_ne_zero_iff.mp den.ne').2
    unfold dot
    nlinarith [a.unit,v.unit,sq_nonneg (a.x+v.x),sq_pos_of_ne_zero hy]
  have id : det a v * (v.y+a.y) = (a.x-v.x) * (1+dot a v) := by
    unfold dot det
    linear_combination a.x * v.unit - v.x * a.unit
  have sign : 0 < a.y * det a v := by
    apply pos_of_mul_pos_left (b := a.y*(v.y+a.y)) _ den.le
    calc
      0 < (a.y*a.y) * ((a.x-v.x)*(1+dot a v)) :=
        mul_pos (mul_self_pos.mpr (mul_ne_zero_iff.mp den.ne').1) (mul_pos (sub_pos.mpr hx) dotpos)
      _ = _ := by rw [← id]; ring
  change v.x < a.x * dot a v - a.y * (-det a v)
  linarith [resolve_x a v]

end UnitRay

private def rayMap {K : Type*} (f : UnitRay → UnitRay) (x : K × UnitRay) := (x.1,f x.2)

private def discrepancy {I J K : Type*} (p : I → K) (q : J → K) : Set K :=
  (Set.range p \ Set.range q) ∪ (Set.range q \ Set.range p)

private theorem missing_reflection {I J K : Type*} {p : I → K} {q : J → K} (iq : Function.Injective q)
    (e : I ≃ J) {f : K → K} (inv : Function.Involutive f) (match' : ∀ i, q (e i) = p i ∨ q (e i) = f (p i))
    {k : K} (bad : k ∈ Set.range p \ Set.range q) : f k ∈ Set.range q \ Set.range p := by
  obtain ⟨⟨i,rfl⟩,absent⟩ := bad
  have hi : q (e i) = f (p i) := (match' i).resolve_left (fun h => absent ⟨e i,h⟩)
  refine ⟨⟨e i,hi⟩,?_⟩
  rintro ⟨j,hj⟩
  rcases match' j with same | reflected
  · obtain rfl := e.injective (iq (hi.trans (hj.symm.trans same.symm)))
    exact absent ⟨e i,hi.trans hj.symm⟩
  · exact absent ⟨e j,by rw [reflected,hj,inv]⟩

private theorem discrepancy_reflects {I J K : Type*} {p : I → K} {q : J → K} (ip : Function.Injective p)
    (iq : Function.Injective q) (e : I ≃ J) {f : K → K} (inv : Function.Involutive f)
    (paired : ∀ i, q (e i) = p i ∨ q (e i) = f (p i)) (k : K) (bad : k ∈ discrepancy p q) :
    f k ∈ discrepancy p q ∧ f k ≠ k := by
  rcases bad with h | h
  · have h' := missing_reflection iq e inv paired h
    exact ⟨Or.inr h',fun eq => h.2 (eq ▸ h'.1)⟩
  · have back (j) : p (e.symm j) = q j ∨ p (e.symm j) = f (q j) := by
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [e.symm_apply_apply]
      exact (paired i).imp Eq.symm fun he => by rw [he,inv]
    have h' := missing_reflection ip e.symm inv back h
    exact ⟨Or.inl h',fun eq => h.2 (eq ▸ h'.1)⟩

private theorem equal_ray_ranges {I J K : Type*} [Fintype I] [Fintype J]
    {p : I → K × UnitRay} {q : J → K × UnitRay} (ip : Function.Injective p) (iq : Function.Injective q)
    {d : UnitRay} (dy : d.y ≠ 0) (upper : ∀ i, (p i).2.y ≠ 0 → (p i).2.x ≤ d.x)
    (f g : I ≃ J) (hf : ∀ i, (p i).1 = (q (f i)).1 ∧ (p i).2.x = (q (f i)).2.x)
    (hg : ∀ i, (p i).1 = (q (g i)).1 ∧ d.dot (p i).2 = d.dot (q (g i)).2) :
    Set.range p = Set.range q := by
  classical
  let B := discrepancy p q
  have flip (k) (h : k ∈ B) := discrepancy_reflects ip iq f (f := rayMap UnitRay.flip)
    (fun x => Prod.ext rfl (UnitRay.flip_flip x.2))
    (fun i => (UnitRay.same_x (hf i).2.symm).imp (Prod.ext (hf i).1.symm) (Prod.ext (hf i).1.symm)) k h
  have reflect (k) (h : k ∈ B) := discrepancy_reflects ip iq g (f := rayMap d.reflect)
    (fun x => Prod.ext rfl (d.reflect_involutive x.2))
    (fun i => (UnitRay.projection (hg i).2.symm).imp (Prod.ext (hg i).1.symm) (Prod.ext (hg i).1.symm)) k h
  have bound (k : K × UnitRay) (h : k ∈ B) (hy : k.2.y ≠ 0) : k.2.x ≤ d.x := by
    rcases h with ⟨⟨i,rfl⟩,_⟩ | ⟨⟨j,rfl⟩,_⟩
    · exact upper i hy
    · obtain ⟨i,rfl⟩ := f.surjective j
      rw [← (hf i).2]
      apply upper i
      rcases UnitRay.same_x (hf i).2.symm with same | same <;> simpa [same,UnitRay.flip] using hy
  have empty : ¬ B.Nonempty := by
    intro hb
    have finite : B.Finite := (Set.finite_range p).diff.union (Set.finite_range q).diff
    obtain ⟨k,hk,hmax⟩ := Set.exists_max_image B (fun t => t.2.x) finite hb
    have ky : k.2.y ≠ 0 := fun zero => (flip k hk).2 (Prod.ext rfl
      (UnitRay.ext rfl (by change -k.2.y = k.2.y; rw [zero,neg_zero])))
    obtain ⟨v,hv,hx,side⟩ : ∃ v ∈ B, v.2.x = k.2.x ∧ 0 < d.y*v.2.y := by
      rcases lt_or_gt_of_ne (mul_ne_zero dy ky) with neg | pos
      · exact ⟨rayMap UnitRay.flip k,(flip k hk).1,rfl,by simpa [rayMap,UnitRay.flip] using neg⟩
      · exact ⟨k,hk,rfl,pos⟩
    have vy := (mul_ne_zero_iff.mp side.ne').2
    rcases (bound v hv vy).lt_or_eq with lt | eq
    · have better := UnitRay.grow lt side
      exact (not_lt_of_ge ((hmax _ (reflect v hv).1).trans_eq hx.symm)) better
    · rcases UnitRay.same_x eq with same | same
      · exact (reflect v hv).2 (Prod.ext rfl
          (by change d.reflect v.2 = v.2; rw [same,d.reflect_self]))
      · rw [same] at side
        change 0 < d.y * -d.y at side
        nlinarith [mul_self_nonneg d.y]
  ext k
  exact ⟨fun hp => by_contra fun hq => empty ⟨k,Or.inl ⟨hp,hq⟩⟩,
    fun hq => by_contra fun hp => empty ⟨k,Or.inr ⟨hq,hp⟩⟩⟩

/-- Dos histogramas conjuntos determinan una nube circular inyectiva y
etiquetada hasta una única elección global de orientación. El primer
emparejamiento escoge la imagen del segundo eje. -/
theorem align_ray_clouds {I J K : Type*} [Fintype I] [Fintype J]
    (p : I → K × UnitRay) (q : J → K × UnitRay) (ip : Function.Injective p)
    (iq : Function.Injective q) (f : I ≃ J)
    (hf : ∀ i, (p i).1 = (q (f i)).1 ∧ (p i).2.x = (q (f i)).2.x)
    (second : ∀ d, (p d).2.y ≠ 0 → ∃ g : I ≃ J, ∀ i,
      (p i).1 = (q (g i)).1 ∧ (p d).2.dot (p i).2 = (q (f d)).2.dot (q (g i)).2) :
    ∃ (s : Bool) (e : I ≃ J), ∀ i,
      (p i).1 = (q (e i)).1 ∧ (p i).2 = UnitRay.orient s (q (e i)).2 := by
  classical
  let S : Set I := {i | (p i).2.y ≠ 0}
  by_cases off : S.Nonempty
  · obtain ⟨d,hd,maximal⟩ := Set.exists_max_image S (fun i => (p i).2.x) S.toFinite off
    obtain ⟨g,hg⟩ := second d hd
    obtain ⟨s,hs⟩ : ∃ s, (p d).2 = UnitRay.orient s (q (f d)).2 := by
      rcases UnitRay.same_x (hf d).2 with same | flipped
      · exact ⟨false,same⟩
      · exact ⟨true,flipped⟩
    let q' (j : J) := rayMap (UnitRay.orient s) (q j)
    have iq' : Function.Injective q' := by
      intro i j eq
      apply iq
      refine Prod.ext (show (q' i).1 = (q' j).1 from congrArg Prod.fst eq) ?_
      simpa [q',rayMap] using congrArg (fun t : K × UnitRay => UnitRay.orient s t.2) eq
    have ranges : Set.range p = Set.range q' := by
      apply equal_ray_ranges ip iq' hd maximal f g
      · intro i
        exact ⟨(hf i).1,by simpa [q',rayMap] using (hf i).2⟩
      · intro i
        refine ⟨(hg i).1,?_⟩
        change _ = (p d).2.dot (UnitRay.orient s (q (g i)).2)
        rw [hg i |>.2, hs, UnitRay.dot_orient]
    have exists_match (i : I) : ∃ j, q' j = p i := by
      change p i ∈ Set.range q'
      rw [← ranges]
      exact Set.mem_range_self i
    choose k hk using exists_match
    have bij : Function.Bijective k := by
      constructor
      · intro i j eq
        exact ip ((hk i).symm.trans ((congrArg q' eq).trans (hk j)))
      · intro j
        have mem : q' j ∈ Set.range p := ranges.symm ▸ Set.mem_range_self j
        obtain ⟨i,hi⟩ := mem
        exact ⟨i,iq' ((hk i).trans hi)⟩
    refine ⟨s,Equiv.ofBijective k bij,fun i => ?_⟩
    change (p i).1 = (q' (k i)).1 ∧ (p i).2 = (q' (k i)).2
    exact ⟨congrArg Prod.fst (hk i).symm,congrArg Prod.snd (hk i).symm⟩
  · refine ⟨false,f,fun i => ⟨(hf i).1,?_⟩⟩
    have py : (p i).2.y = 0 := by_contra fun h => off ⟨i,h⟩
    change (p i).2 = (q (f i)).2
    rcases UnitRay.same_x (hf i).2.symm with same | flipped
    · exact same.symm
    · rw [flipped]
      exact (UnitRay.orient_axis true py).symm

end PlanarWL
