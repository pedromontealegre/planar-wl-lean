import PlanarWL.EquatorOrder

/-! Longitudes faciales y conteo de Euler para el anillo de la sección 5. -/

namespace PlanarWL.Article

open scoped Classical
variable {n : ℕ} [NeZero n]

/-- Un contorno facial simple después de suprimir los intermedios. Cada
posición registra el haz y el camino utilizado para llegar a la rama siguiente. -/
structure RingBoundary (n : ℕ) [NeZero n] where
  length : ℕ
  two : 2 ≤ length
  corners : ZMod length ↪ ZMod n
  lanes : ZMod length ↪ ZMod n × Bool
  step : ∀ i, ((lanes i).1 = corners i ∧ corners (i+1) = corners i + 1) ∨
    ((lanes i).1 = corners (i+1) ∧ corners i = corners (i+1) + 1)

namespace RingBoundary

instance (f : RingBoundary n) : NeZero f.length := ⟨by have := f.two; omega⟩

def Uses (f : RingBoundary n) (a : ZMod n × Bool) : Prop := a ∈ Set.range f.lanes

private theorem ordered (f : RingBoundary n) (long : 3 ≤ f.length) :
    (∀ i, (f.lanes i).1 = f.corners i ∧ f.corners (i+1) = f.corners i+1) ∨
    (∀ i, (f.lanes i).1 = f.corners (i+1) ∧ f.corners i = f.corners (i+1)+1) := by
  have ne (i : ZMod f.length) : f.corners i ≠ f.corners (i+1+1) := by
    intro h
    apply prev_ne_next long (i+1)
    simpa only [add_sub_cancel_right] using f.corners.injective h
  rcases f.step 0 with pos | neg
  · left
    have walk (k : ℕ) : (f.lanes (k : ZMod f.length)).1 = f.corners k ∧ f.corners ((k : ZMod f.length)+1) = f.corners k+1 := by
      induction k with
      | zero => simpa using pos
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (f.step (k+1)).resolve_right fun wrong => ne k (add_right_cancel (ih.2.symm.trans wrong.2))
    intro i; simpa only [ZMod.natCast_zmod_val] using walk i.val
  · right
    have walk (k : ℕ) : (f.lanes (k : ZMod f.length)).1 = f.corners ((k : ZMod f.length)+1) ∧
        f.corners k = f.corners ((k : ZMod f.length)+1)+1 := by
      induction k with
      | zero => simpa using neg
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (f.step (k+1)).resolve_left fun wrong => ne k (ih.2.trans wrong.2.symm)
    intro i; simpa only [ZMod.natCast_zmod_val] using walk i.val

private theorem covers_corners (f : RingBoundary n)
    (step : (∀ i, f.corners (i+1) = f.corners i+1) ∨ (∀ i, f.corners i = f.corners (i+1)+1)) :
    Function.Surjective f.corners := by
  have cover (k : ℕ) : ∃ i, f.corners i = f.corners 0+(k : ZMod n) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨i,h⟩ := ih
      rw [Nat.cast_succ,← add_assoc,← h]
      rcases step with plus | minus
      · exact ⟨i+1,plus i⟩
      · exact ⟨i-1,by simpa only [sub_add_cancel] using minus (i-1)⟩
  intro j
  obtain ⟨i,eq⟩ := cover (j-f.corners 0).val
  rw [ZMod.natCast_zmod_val,add_sub_cancel] at eq
  exact ⟨i,eq⟩

/-- Un contorno grande contiene exactamente un intermedio de cada haz. -/
theorem global (f : RingBoundary n) (long : 3 ≤ f.length) :
    f.length = n ∧ ∀ i, ∃! s : Bool, f.Uses (i,s) := by
  obtain plus | minus := f.ordered long
  all_goals
    have bij : Function.Bijective (fun j => (f.lanes j).1) := by
      first
      | have eq : (fun j => (f.lanes j).1) = f.corners := funext fun j => (plus j).1
        rw [eq]; exact ⟨f.corners.injective,f.covers_corners (Or.inl fun j => (plus j).2)⟩
      | have eq : (fun j => (f.lanes j).1) = f.corners ∘ (·+1) := funext fun j => (minus j).1
        rw [eq]
        have bi : Function.Bijective f.corners := ⟨f.corners.injective,f.covers_corners (Or.inr fun j => (minus j).2)⟩
        exact bi.comp (Equiv.addRight (1 : ZMod f.length)).bijective
    refine ⟨by simpa using Fintype.card_congr (Equiv.ofBijective _ bij),fun i => ?_⟩
    obtain ⟨j,hj⟩ := bij.2 i
    refine ⟨(f.lanes j).2,⟨j,Prod.ext hj rfl⟩,?_⟩
    rintro s ⟨k,h⟩
    have same : k=j := bij.1 ((congrArg Prod.fst h).trans hj.symm)
    exact (congrArg Prod.snd h).symm.trans (congrArg (fun l => (f.lanes l).2) same)

private theorem short_uses (f : RingBoundary n) (size : 3 ≤ n) (short : f.length=2) :
    ∃ i, ∀ a : ZMod n × Bool, f.Uses a ↔ a.1=i := by
  let x : ZMod f.length := 0
  let y : ZMod f.length := 1
  have neq : x ≠ y := by
    intro eq
    have one := ZMod.val_natCast_of_lt (show 1 < f.length by omega)
    rw [Nat.cast_one] at one
    change (0:ZMod f.length)=1 at eq
    simp [← eq] at one
  have back : y+1=x := by
    change (1:ZMod f.length)+1=0
    rw [← Nat.cast_one (R := ZMod f.length),← Nat.cast_add,show (1+1:ℕ)=f.length from short.symm,ZMod.natCast_self]
  have first := f.step x
  have last := f.step y
  rw [show x+1=y by simp [x,y]] at first
  rw [back] at last
  have same : (f.lanes y).1 = (f.lanes x).1 := by
    rcases first with pos | neg <;> rcases last with p | q
    · exact False.elim (prev_ne_next size (f.corners x) (by linear_combination pos.2+p.2))
    · exact q.1.trans pos.1.symm
    · exact p.1.trans neg.1.symm
    · exact False.elim (prev_ne_next size (f.corners x) (by linear_combination neg.2+q.2))
  have diff : (f.lanes x).2 ≠ (f.lanes y).2 := fun h => neq (f.lanes.injective (Prod.ext same.symm h))
  have either (k : ZMod f.length) : k=x ∨ k=y := by
    have lt := ZMod.val_lt k
    have bound : k.val=0 ∨ k.val=1 := by omega
    rcases bound with e | e
    · exact Or.inl ((ZMod.val_eq_zero k).mp e)
    · exact Or.inr (ZMod.val_injective _ (e.trans (by
        change 1 = (1:ZMod f.length).val
        simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (show 1 < f.length by omega)).symm)))
  refine ⟨(f.lanes x).1,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨k,rfl⟩
    rcases either k with h | h <;> subst k <;> first | rfl | exact same
  · intro h
    have options : a.2 = (f.lanes x).2 ∨ a.2 = (f.lanes y).2 := by
      cases a.2 <;> cases h₁ : (f.lanes x).2 <;> cases h₂ : (f.lanes y).2 <;> simp_all
    exact options.elim (fun c => ⟨x,Prod.ext h.symm c.symm⟩) (fun c => ⟨y,Prod.ext (same.trans h.symm) c.symm⟩)

/-- Un contorno corto es la lente delimitada por los dos caminos de un haz. -/
theorem lens_or_global (f : RingBoundary n) (size : 3 ≤ n) :
    (f.length=2 ∧ ∃ i, ∀ a, f.Uses a ↔ a.1=i) ∨
      (f.length=n ∧ ∀ i, ∃! s : Bool, f.Uses (i,s)) := by
  by_cases eq : f.length=2
  · exact Or.inl ⟨eq,f.short_uses size eq⟩
  · exact Or.inr (f.global (by have := f.two; omega))

theorem corner_of_lens (f : RingBoundary n) {i j : ZMod n} (all : ∀ a, f.Uses a ↔ a.1=i)
    (on : j ∈ Set.range f.corners) : j=i ∨ j=i+1 := by
  obtain ⟨k,rfl⟩ := on
  have lane := (all _).mp (show f.Uses (f.lanes k) from ⟨k,rfl⟩)
  rcases f.step k with ⟨left,_⟩|⟨right,next⟩
  · exact Or.inl (left.symm.trans lane)
  · exact Or.inr (next.trans (congrArg (· + 1) (right.symm.trans lane)))

end RingBoundary

/-- La incidencia de caras e intermedios en el encaje esférico del esqueleto. -/
structure RingBoundaryMap (n : ℕ) [NeZero n] where
  face : Fin (n+2) → RingBoundary n
  twice : ∀ a, (Finset.univ.filter fun f => (face f).Uses a).card = 2

theorem RingBoundaryMap.two_large_faces (d : RingBoundaryMap n) (size : 3 ≤ n) :
    (Finset.univ.filter fun f => 3 ≤ (d.face f).length).card = 2 := by
  classical
  let T : Fin (n+2) → ZMod n × Bool → ℕ := fun f a => if (d.face f).Uses a then 1 else 0
  have by_lane (a) : ∑ f, T f a = 2 := by simpa [T,Finset.sum_boole] using d.twice a
  have by_face (f) : ∑ a, T f a = (d.face f).length := by
    let rim := d.face f
    have h : (Finset.univ.filter fun a => rim.Uses a) = Finset.univ.map rim.lanes := by ext a; simp [RingBoundary.Uses]
    simp only [T,Finset.sum_boole]
    change (Finset.univ.filter fun a => rim.Uses a).card = rim.length
    rw [h,Finset.card_map,Finset.card_univ,ZMod.card]
  have doubleCount : ∑ f, (d.face f).length = 4*n := by
    simp_rw [← by_face]
    rw [Finset.sum_comm]
    simp [by_lane]
    omega
  have split (f) : (d.face f).length = 2 + (if 3 ≤ (d.face f).length then n-2 else 0) := by
    split_ifs with long
    · have := ((d.face f).global long).1; omega
    · have := (d.face f).two; omega
  let count := (Finset.univ.filter fun f => 3 ≤ (d.face f).length).card
  have eq : (n+2)*2 + count*(n-2) = 4*n := by
    calc
      _ = ∑ f, (2 + if 3 ≤ (d.face f).length then n-2 else 0) := by
        simp [Finset.sum_add_distrib,Finset.sum_ite,count,Finset.sum_const,smul_eq_mul]
      _ = ∑ f, (d.face f).length := Finset.sum_congr rfl fun f _ => (split f).symm
      _ = _ := doubleCount
  have prod : (count:ℤ) * ((n:ℤ)-2) = 2 * ((n:ℤ)-2) := by
    zify [show 2 ≤ n by omega] at eq
    linarith
  exact_mod_cast (mul_right_cancel₀ (show (n:ℤ)-2 ≠ 0 by omega) prod)

/-- Los dos contornos largos toman caminos distintos en cada haz. En
particular sus numeraciones abarcan cada intermedio exactamente una vez. -/
theorem RingBoundaryMap.number_sides (d : RingBoundaryMap n) (size : 3 ≤ n) :
    ∃ (face : Bool ↪ Fin (n+2)) (mid : Bool × ZMod n ≃ ZMod n × Bool),
      (∀ s, 3 ≤ (d.face (face s)).length) ∧ (∀ z, 3 ≤ (d.face z).length → ∃ s, face s=z) ∧
        (∀ s i, (mid (s,i)).1=i) ∧
        ∀ s a, (d.face (face s)).Uses a ↔ ∃ i, mid (s,i)=a := by
  classical
  let large := Finset.univ.filter fun f => 3 ≤ (d.face f).length
  obtain ⟨a,b,ab,allLarge⟩ := Finset.card_eq_two.mp (d.two_large_faces size)
  change large = {a,b} at allLarge
  have iffLarge (f : Fin (n+2)) : 3 ≤ (d.face f).length ↔ f=a ∨ f=b := by
    have h := Finset.ext_iff.mp allLarge f
    simpa [large] using h
  let f (s : Bool) := if s then b else a
  have inject : Function.Injective f := by rintro (_|_) (_|_) h <;> simp_all [f]
  have long (s : Bool) : 3 ≤ (d.face (f s)).length := (iffLarge _).mpr (by cases s <;> simp [f])
  have lane (s : Bool) (i : ZMod n) := ((d.face (f s)).global (long s)).2 i
  let pick (s : Bool) (i : ZMod n) := (lane s i).exists.choose
  have uses (s i) : (d.face (f s)).Uses (i,pick s i) := (lane s i).exists.choose_spec
  have unique (s i b) (h : (d.face (f s)).Uses (i,b)) : b=pick s i := (lane s i).unique h (uses s i)
  have opposite (i) : pick false i ≠ pick true i := by
    intro same
    let u := pick false i
    let other := !u
    have ne : other ≠ u := by dsimp [other]; cases u <;> decide
    have stop (s : Bool) : ¬ (d.face (f s)).Uses (i,other) := by
      intro h
      have eq := unique s i other h
      cases s with
      | false => exact ne eq
      | true => exact ne (eq.trans same.symm)
    let otherFaces := Finset.univ.filter (fun z => (d.face z).Uses (i,other))
    have count : otherFaces.card = 2 := d.twice (i,other)
    have pos : 0 < otherFaces.card := by omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
    have belongs := (Finset.mem_filter.mp hz).2
    have za : z ≠ a := by rintro rfl; exact stop false belongs
    have zb : z ≠ b := by rintro rfl; exact stop true belongs
    have short : (d.face z).length = 2 := by
      have small := mt (iffLarge z).mp (not_or.mpr ⟨za,zb⟩)
      have := (d.face z).two
      omega
    obtain ⟨index,lens⟩ := (d.face z).short_uses size short
    have extra := (lens (i,u)).mpr ((lens (i,other)).mp belongs)
    let P := Finset.univ.filter fun z => (d.face z).Uses (i,u)
    have left : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,uses false i⟩
    have right : b ∈ P := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (d.face (f true)).Uses (i,pick false i)
      rw [same]
      exact uses true i
    have only : ({a,b} : Finset _) = P := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset left (Finset.singleton_subset_iff.mpr right)) (by rw [Finset.card_pair ab]; exact (d.twice (i,u)).le)
    have hz' : z ∈ ({a,b} : Finset _) := only ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,extra⟩
    simp [za,zb] at hz'
  let label (z : Bool × ZMod n) := (z.2,pick z.1 z.2)
  have bij : Function.Bijective label := by
    constructor
    · rintro ⟨s,i⟩ ⟨t,j⟩ h
      obtain ⟨rfl,eq⟩ := Prod.mk.inj h
      cases s <;> cases t <;> first | rfl | exact (opposite _ eq).elim | exact (opposite _ eq.symm).elim
    · rintro ⟨i,s⟩
      have choices : s=pick false i ∨ s=pick true i := by
        have ne := opposite i
        cases s <;> cases h : pick false i <;> cases k : pick true i <;> simp_all
      exact choices.elim (fun eq => ⟨(false,i),Prod.ext rfl eq.symm⟩) (fun eq => ⟨(true,i),Prod.ext rfl eq.symm⟩)
  have exhaustive (z : Fin (n+2)) (h : 3 ≤ (d.face z).length) : ∃ s, f s=z := by
    rcases (iffLarge z).mp h with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩
  refine ⟨⟨f,inject⟩,Equiv.ofBijective label bij,long,exhaustive,fun _ _ => rfl,?_⟩
  rintro s ⟨i,b⟩
  constructor
  · intro h
    exact ⟨i,Prod.ext rfl (unique s i b h).symm⟩
  · rintro ⟨j,h⟩
    exact h ▸ uses s j

end PlanarWL.Article
