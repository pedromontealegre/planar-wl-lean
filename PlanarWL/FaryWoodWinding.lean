import PlanarWL.FaryWoodFacePlacement

/-! Número de vueltas de un triángulo alrededor de un punto que evita
sus lados. Los cruces firmados de un rayo horizontal se cancelan en
cada arista de un mapa triangular cerrado. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)
noncomputable section
open scoped Classical

/-- Interior a la izquierda de los tres lados dirigidos. -/
def Inside (a b c z : Plane) : Prop := 0 < orient a b z ∧ 0 < orient b c z ∧ 0 < orient c a z

def crossRay (h k x : ℝ) : ℤ :=
  if h<0 ∧ 0<k ∧ 0<x then 1 else if k<0 ∧ 0<h ∧ x<0 then -1 else 0

private theorem signs {x : ℝ} (h : x≠0) : (0<x ∧ ¬x<0) ∨ (x<0 ∧ ¬0<x) := by
  rcases lt_or_gt_of_ne h with neg|pos
  · exact Or.inr ⟨neg,not_lt_of_gt neg⟩
  · exact Or.inl ⟨pos,not_lt_of_gt pos⟩

private theorem count_three {a b c x y z : ℝ} (eq : x*c+y*a+z*b=0)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    crossRay a b x+crossRay b c y+crossRay c a z =
      (if 0<x ∧ 0<y ∧ 0<z then 1 else 0) - (if x<0 ∧ y<0 ∧ z<0 then 1 else 0) := by
  have pos : ¬ (0<x*c ∧ 0<y*a ∧ 0<z*b) := fun ⟨p,q,r⟩ => (add_pos (add_pos p q) r).ne' eq
  have neg : ¬ (x*c<0 ∧ y*a<0 ∧ z*b<0) := fun ⟨p,q,r⟩ => (add_neg (add_neg p q) r).ne eq
  simp only [mul_pos_iff,mul_neg_iff] at pos neg
  rcases signs ha with ⟨a1,a2⟩|⟨a1,a2⟩ <;> rcases signs hb with ⟨b1,b2⟩|⟨b1,b2⟩ <;>
    rcases signs hc with ⟨c1,c2⟩|⟨c1,c2⟩ <;> rcases signs hx with ⟨x1,x2⟩|⟨x1,x2⟩ <;>
    rcases signs hy with ⟨y1,y2⟩|⟨y1,y2⟩ <;> rcases signs hz with ⟨z1,z2⟩|⟨z1,z2⟩ <;>
    simp [crossRay,a1,a2,b1,b2,c1,c2,x1,x2,y1,y2,z1,z2] at pos neg ⊢

def crossing (z a b : Plane) : ℤ := crossRay (a.2-z.2) (b.2-z.2) (orient a b z)

theorem crossing_swap (z a b : Plane) : crossing z a b = -crossing z b a := by
  unfold crossing crossRay
  rw [orient_swap b a z]
  simp only [neg_pos,neg_lt_zero]
  split_ifs <;> first | rfl | omega | exfalso; linarith [‹_ ∧ _ ∧ _›.1,‹_ ∧ _ ∧ _›.2.1]

theorem wind_count {a b c z : Plane} (ha : a.2≠z.2) (hb : b.2≠z.2) (hc : c.2≠z.2)
    (hx : orient a b z≠0) (hy : orient b c z≠0) (hz : orient c a z≠0) :
    crossing z a b + crossing z b c + crossing z c a =
      (if Inside a b c z then 1 else 0) - (if Inside b a c z then 1 else 0) := by
  have eq : orient a b z*(c.2-z.2)+orient b c z*(a.2-z.2)+orient c a z*(b.2-z.2)=0 := by unfold orient; ring
  have reverse : Inside b a c z ↔ orient a b z<0 ∧ orient b c z<0 ∧ orient c a z<0 := by
    unfold Inside; rw [orient_swap a b z,orient_swap c a z,orient_swap b c z]
    simp only [neg_pos]; tauto
  simp only [reverse]
  have count := count_three eq (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc) hx hy hz
  by_cases pos : Inside a b c z
  · rw [if_pos pos]; rw [if_pos (show 0 < orient a b z ∧ _ ∧ _ from pos)] at count; exact count
  · rw [if_neg pos]; rw [if_neg (show ¬(0 < orient a b z ∧ _ ∧ _) from pos)] at count; exact count

namespace TriangleFaces

abbrev Triple (V : Type*) := V × V × V

def rot {V : Type*} : Equiv.Perm (Triple V) where
  toFun t := (t.2.1,t.2.2,t.1)
  invFun t := (t.2.2,t.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def perimeter (w : V → V → ℤ) (t : Triple V) : ℤ := w t.1 t.2.1 + w t.2.1 t.2.2 + w t.2.2 t.1

/-- En el mapa cerrado, la suma de los bordes orientados se anula. Cada
cara se cuenta en sus tres rotaciones. -/
theorem sum_face_perimeters (T : TriangleFaces G) (w : V → V → ℤ) (skew : ∀ a b, w a b = -w b a) :
    ∑ t : Triple V, (if T.Face t.1 t.2.1 t.2.2 then perimeter w t else 0)=0 := by
  classical
  let h (t : Triple V) := if T.Face t.1 t.2.1 t.2.2 then w t.1 t.2.1 else 0
  have cyc {a b c} : T.Face a b c ↔ T.Face b c a := ⟨T.cycle,fun f => T.cycle (T.cycle f)⟩
  have parts (t : Triple V) : (if T.Face t.1 t.2.1 t.2.2 then perimeter w t else 0)=h t + h (rot t) + h (rot (rot t)) := by
    rcases t with ⟨a,b,c⟩
    by_cases face : T.Face a b c
    · simp [perimeter,h,rot,face,T.cycle face,T.cycle (T.cycle face)]
    · simp [perimeter,h,rot,face,mt cyc.mpr face,mt cyc.mp face]
  have first (a b : V) : (∑ c, h (a,b,c)) = if G.Adj a b then w a b else 0 := by
    by_cases ab : G.Adj a b
    · obtain ⟨k,f,unique⟩ := T.incident ab
      have iff (i : V) : T.Face a b i ↔ i=k := ⟨unique _,fun eq => eq ▸ f⟩
      simp [h,iff,ab]
    · have no (k : V) : ¬T.Face a b k := fun f => ab (T.side f)
      simp [h,ab,no]
  let edge (a b : V) := if G.Adj a b then w a b else 0
  have swap (a b : V) : edge b a = -edge a b := by
    by_cases ab : G.Adj a b
    · simpa [edge,ab,ab.symm] using skew b a
    · have ba : ¬G.Adj b a := fun e => ab e.symm
      simp [edge,ab,ba]
  have reversed : (∑ a, ∑ b, edge a b) = -(∑ a, ∑ b, edge a b) := calc
    _ = ∑ a, ∑ b, edge b a := Finset.sum_comm
    _ = ∑ a, ∑ b, -edge a b := Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => swap a b))
    _ = _ := by simp only [Finset.sum_neg_distrib]
  have total : (∑ t, h t)=0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,first]
    change (∑ a, ∑ b, edge a b)=0; omega
  have shift (g : Triple V → ℤ) : (∑ t, g (rot t)) = ∑ t, g t := Fintype.sum_equiv rot _ _ (fun _ => rfl)
  have twice := shift (fun t => h (rot t))
  simp only [parts,Finset.sum_add_distrib,twice,shift,total,add_zero]

private def faceWeight (T : TriangleFaces G) (p : V → Plane) (z : Plane) (t : Triple V) : ℤ :=
  if T.Face t.1 t.2.1 t.2.2 then
    crossing z (p t.1) (p t.2.1) + crossing z (p t.2.1) (p t.2.2) + crossing z (p t.2.2) (p t.1) else 0

private theorem sum_weights (T : TriangleFaces G) (p : V → Plane) (z : Plane) : ∑ t, faceWeight T p z t=0 :=
  T.sum_face_perimeters (fun i j => crossing z (p i) (p j)) (fun _ _ => crossing_swap ..)

def cycled (t u : Triple V) : Prop := u=t ∨ u=rot t ∨ u=rot (rot t)

def indicator (t u : Triple V) : ℤ := if cycled t u then 1 else 0

theorem sum_indicator {a b c : V} (ab : a≠b) (bc : b≠c) (ca : c≠a) :
    ∑ t, indicator (a,b,c) t=3 := by
  classical
  let x : Triple V := (a,b,c)
  have different : x ≠ rot x := fun eq => ab (congrArg Prod.fst eq)
  have different' : rot x ≠ rot (rot x) := fun eq => bc (congrArg Prod.fst eq)
  have different'' : rot (rot x) ≠ x := fun eq => ca (congrArg Prod.fst eq)
  have parts (u : Triple V) : indicator x u =
      (if u=x then 1 else 0)+(if u=rot x then 1 else 0)+(if u=rot (rot x) then 1 else 0) := by
    by_cases ux : u=x
    · subst u; simp [indicator,cycled,different,different''.symm]
    by_cases ur : u=rot x
    · subst u; simp [indicator,cycled,ux,different']
    simp [indicator,cycled,ux,ur]
  change (∑ t, indicator x t)=3
  simp only [parts,Finset.sum_add_distrib]
  simp

def onMap (T : TriangleFaces G) (t : Triple V) := T.Face t.1 t.2.1 t.2.2

def contains (p : V → Plane) (z : Plane) (t : Triple V) := Inside (p t.1) (p t.2.1) (p t.2.2) z

private def backwards (t : Triple V) : Triple V := (t.2.1,t.1,t.2.2)

theorem inside_area {a b c z : Plane} (h : Inside a b c z) : 0 < orient a b c := by
  obtain ⟨x,y,t⟩ := h
  have eq : orient a b c=orient a b z+orient b c z+orient c a z := by unfold orient; ring
  rw [eq]; exact add_pos (add_pos x y) t

omit [Fintype V] in
private theorem cycle_contains {p : V → Plane} {z : Plane} {t u : Triple V}
    (h : contains p z t) (mem : cycled t u) : contains p z u := by
  rcases h with ⟨x,y,w⟩
  rcases mem with rfl|rfl|rfl
  · exact ⟨x,y,w⟩
  · exact ⟨y,w,x⟩
  · exact ⟨w,x,y⟩

omit [Fintype V] in
private theorem cycle_face (T : TriangleFaces G) {t u : Triple V} (f : onMap T t) (mem : cycled t u) : onMap T u := by
  rcases mem with rfl|rfl|rfl
  · exact f
  · exact T.cycle f
  · exact T.cycle (T.cycle f)

omit [Fintype V] in
private theorem different_orbits {t u v : Triple V} (h : ¬cycled t u) (t' : cycled t v) : ¬cycled u v := by
  rintro (e|e|e) <;> rcases t' with e'|e'|e'
  all_goals apply h
  all_goals first | exact Or.inl (e.symm.trans e') | exact Or.inr (Or.inl (e.symm.trans e')) |
    exact Or.inr (Or.inr (e.symm.trans e')) | exact Or.inl (congrArg rot.symm (e.symm.trans e')) |
    exact Or.inr (Or.inl (congrArg rot.symm (e.symm.trans e'))) |
    exact Or.inr (Or.inr (congrArg rot.symm (e.symm.trans e'))) |
    exact Or.inl (congrArg rot (e.symm.trans e')) |
    exact Or.inr (Or.inl (congrArg rot (e.symm.trans e'))) |
    exact Or.inr (Or.inr (congrArg rot (e.symm.trans e')))

omit [Fintype V] in
theorem outer_orbit (T : TriangleFaces G) {a b c : V} (outer : T.Face b a c) {t : Triple V}
    (face : onMap T t) : OuterDart a b t.1 t.2.1 t.2.2 ↔ cycled (b,a,c) t := by
  rcases t with ⟨i,j,k⟩
  change T.Face i j k at face
  change ((i=b ∧ j=a) ∨ (j=b ∧ k=a) ∨ (k=b ∧ i=a)) ↔ _
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (by rw [T.unique face outer])
    · exact Or.inr (Or.inr (by rw [T.unique (T.cycle face) outer]; rfl))
    · exact Or.inr (Or.inl (by rw [T.unique (T.cycle (T.cycle face)) outer]; rfl))
  · rintro (eq|eq|eq)
    · exact Or.inl ⟨congrArg Prod.fst eq,congrArg (fun u => u.2.1) eq⟩
    · exact Or.inr (Or.inr ⟨congrArg (fun u => u.2.2) eq,congrArg Prod.fst eq⟩)
    · exact Or.inr (Or.inl ⟨congrArg (fun u => u.2.1) eq,congrArg (fun u => u.2.2) eq⟩)

/-- Punto de prueba fuera de las rectas de los lados y de las
horizontales por los vértices. -/
def Generic (p : V → Plane) (z : Plane) : Prop :=
  (∀ i, (p i).2 ≠ z.2) ∧ ∀ i j, i≠j → orient (p i) (p j) z≠0

omit [Fintype V] in
private theorem weight_at (T : TriangleFaces G) {p : V → Plane} {z : Plane} (gen : Generic p z)
    {t : Triple V} (f : onMap T t) :
    faceWeight T p z t = (if contains p z t then 1 else 0) - (if contains p z (backwards t) then 1 else 0) := by
  rcases t with ⟨a,b,c⟩
  change T.Face a b c at f
  obtain ⟨ab,bc,ca⟩ := T.distinct f
  change (if T.Face a b c then _ else _) = _
  rw [if_pos f]
  exact wind_count (gen.1 _) (gen.1 _) (gen.1 _) (gen.2 _ _ ab) (gen.2 _ _ bc) (gen.2 _ _ ca)

omit [Fintype V] in
private theorem nonnegative_weight (T : TriangleFaces G) {a b : V} {p : V → Plane}
    (marked : T.Oriented a b p) {z : Plane} (gen : Generic p z) {t : Triple V} (f : onMap T t)
    (inner : ¬OuterDart a b t.1 t.2.1 t.2.2) :
    faceWeight T p z t = if contains p z t then 1 else 0 := by
  have no (h : contains p z (backwards t)) : False := by
    have opposite := inside_area h
    change 0 < orient (p t.2.1) (p t.1) (p t.2.2) at opposite
    rw [orient_swap] at opposite
    linarith [(marked _ _ _ f).2 inner]
  rw [weight_at T gen f,if_neg no,sub_zero]

/-- Dos caras positivas distintas, contando las rotaciones como la misma
cara, no pueden contener el mismo punto genérico. -/
theorem no_overlap_at (T : TriangleFaces G) {a b : V} (ab : G.Adj a b) {p : V → Plane}
    (marked : T.Oriented a b p) {z : Plane} (gen : Generic p z)
    {t u : Triple V} (ft : onMap T t) (fu : onMap T u) (diff : ¬cycled t u)
    (ht : contains p z t) (hu : contains p z u) : False := by
  classical
  obtain ⟨c,outer,_⟩ := T.incident ab.symm
  let o : Triple V := (b,a,c)
  have positive {v : Triple V} (f : onMap T v) (hv : contains p z v) : faceWeight T p z v=1 := by
    have inner : ¬OuterDart a b v.1 v.2.1 v.2.2 := fun ext => not_lt_of_gt (inside_area hv) ((marked _ _ _ f).1 ext)
    rw [nonnegative_weight T marked gen f inner,if_pos hv]
  have bound (v : Triple V) : indicator t v + indicator u v ≤ faceWeight T p z v + indicator o v := by
    have ok : 0 ≤ indicator o v := by unfold indicator; split <;> decide
    by_cases tv : cycled t v
    · have w := positive (cycle_face T ft tv) (cycle_contains ht tv)
      simp only [indicator,if_pos tv,if_neg (different_orbits diff tv)] at ⊢
      change 1+0 ≤ faceWeight T p z v+indicator o v; omega
    by_cases uv : cycled u v
    · have w := positive (cycle_face T fu uv) (cycle_contains hu uv)
      change (if cycled t v then 1 else 0)+(if cycled u v then 1 else 0) ≤ _
      rw [if_neg tv,if_pos uv]; omega
    change (if cycled t v then 1 else 0)+(if cycled u v then 1 else 0) ≤ _
    rw [if_neg tv,if_neg uv]
    by_cases fv : onMap T v
    · by_cases ov : cycled o v
      · change 0+0≤faceWeight T p z v+(if cycled o v then 1 else 0)
        rw [weight_at T gen fv,if_pos ov]; split_ifs <;> decide
      · have ne := mt (outer_orbit T outer fv).mp ov
        rw [nonnegative_weight T marked gen fv ne]; split_ifs <;> omega
    · have zero : faceWeight T p z v=0 := if_neg fv
      omega
  have sumCycle {v : Triple V} (f : onMap T v) : ∑ x, indicator v x=3 := by
    obtain ⟨ab,bc,ca⟩ := T.distinct f
    exact sum_indicator ab bc ca
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => bound v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumCycle ft,sumCycle fu,sum_weights,sumCycle (v:=o) outer] at all
  omega

/-- Todo punto genérico de una cara positiva está también dentro del
triángulo geométrico que bordea la cara exterior. -/
theorem inside_outer_at (T : TriangleFaces G) {a b c : V} (outer : T.Face b a c) {p : V → Plane}
    (marked : T.Oriented a b p) {z : Plane} (gen : Generic p z)
    {t : Triple V} (ft : onMap T t) (ht : contains p z t) : Inside (p a) (p b) (p c) z := by
  classical
  by_contra no
  let o : Triple V := (b,a,c)
  have bound (v : Triple V) : 0 ≤ faceWeight T p z v := by
    by_cases fv : onMap T v
    · by_cases ov : cycled o v
      · have neg : ¬contains p z (backwards v) := by
          rcases ov with h|h|h <;> subst v
          · exact no
          · exact fun ⟨x,y,w⟩ => no ⟨y,w,x⟩
          · exact fun ⟨x,y,w⟩ => no ⟨w,x,y⟩
        rw [weight_at T gen fv,if_neg neg]; split_ifs <;> decide
      · rw [nonnegative_weight T marked gen fv (mt (outer_orbit T outer fv).mp ov)]
        split_ifs <;> decide
    · have zero : faceWeight T p z v=0 := if_neg fv
      rw [zero]
  have inner : ¬OuterDart a b t.1 t.2.1 t.2.2 := fun ext => not_lt_of_gt (inside_area ht) ((marked _ _ _ ft).1 ext)
  have one := nonnegative_weight T marked gen ft inner
  rw [if_pos ht] at one
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=faceWeight T p z) (fun v _ => bound v) (Finset.mem_univ t)
  rw [sum_weights,one] at le; omega

end TriangleFaces
end
end PlanarWL.Tutte.Fary.Wood
