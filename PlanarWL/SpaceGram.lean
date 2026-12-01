import PlanarWL.Rays
import PlanarWL.Spectrum

/-! Alineación de una fila etiquetada de 2-WL en una nube tridimensional.
El producto escalar y los histogramas de parejas determinan los datos
cilíndricos alrededor de la raíz. -/

namespace PlanarWL
namespace RowFrame

def minor (a b : Point3) := dot3 a a * dot3 b b - (dot3 a b)^2
private def cross (a b : Point3) : Point3 :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)
private def det (a b x : Point3) := dot3 (cross a b) x
def transX (a b x : Point3) := dot3 a a * dot3 b x - dot3 a b * dot3 a x
noncomputable def transY (a b x : Point3) := Real.sqrt (dot3 a a) * det a b x

private theorem self_nonneg (a : Point3) : 0 ≤ dot3 a a :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem zero_of_self {a : Point3} (h : dot3 a a = 0) : a = 0 := by
  obtain ⟨hxy,hz⟩ := (add_eq_zero_iff_of_nonneg
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)).mp h
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hxy
  exact Prod.ext (mul_self_eq_zero.mp hx) (Prod.ext (mul_self_eq_zero.mp hy) (mul_self_eq_zero.mp hz))

theorem self_pos {a : Point3} (h : a ≠ 0) : 0 < dot3 a a :=
  lt_of_le_of_ne (self_nonneg a) (fun eq => h (zero_of_self eq.symm))

private theorem lagrange (a x y : Point3) :
    dot3 a a * dot3 x y - dot3 a x * dot3 a y = dot3 (cross a x) (cross a y) := by
  unfold dot3 cross
  dsimp
  ring

private theorem minor_eq (a b : Point3) : minor a b = dot3 (cross a b) (cross a b) := by
  simpa [minor,pow_two] using lagrange a b b

theorem minor_nonneg (a b : Point3) : 0 ≤ minor a b := by rw [minor_eq]; apply self_nonneg

theorem dot_on_axis {a x : Point3} (axis : minor a x = 0) (y : Point3) :
    dot3 a a * dot3 x y = dot3 a x * dot3 a y := by
  rw [minor_eq] at axis
  exact sub_eq_zero.mp (by simpa [zero_of_self axis,dot3] using lagrange a x y)

theorem normal_on_axis {a x : Point3} (axis : minor a x = 0) (b : Point3) : transY a b x = 0 := by
  rw [minor_eq] at axis
  have swap : det a b x = -dot3 (cross a x) b := by unfold det dot3 cross; dsimp; ring
  simp [transY,swap,zero_of_self axis,dot3]

theorem normal_self (a b : Point3) : transY a b b = 0 := by
  unfold transY det dot3 cross
  dsimp
  ring

private theorem expansion_poly (a b x y : Point3) :
    (dot3 a a * minor a b) * dot3 x y =
    minor a b * dot3 a x * dot3 a y + transX a b x * transX a b y +
    dot3 a a * det a b x * det a b y := by
  unfold minor transX det dot3 cross
  dsimp
  ring

theorem expansion (a b x y : Point3) :
    (dot3 a a * minor a b) * dot3 x y =
    minor a b * dot3 a x * dot3 a y + transX a b x * transX a b y + transY a b x * transY a b y := by
  rw [expansion_poly]
  unfold transY
  linear_combination -(det a b x * det a b y) * (Real.sq_sqrt (self_nonneg a))

noncomputable abbrev radius (a b x : Point3) := UnitRay.radius (transX a b x) (transY a b x)
noncomputable abbrev ray (a b x : Point3) := UnitRay.direction (transX a b x) (transY a b x)

theorem radius_eq (a b x : Point3) : radius a b x = Real.sqrt (minor a b * minor a x) := by
  unfold radius UnitRay.radius
  apply congrArg Real.sqrt
  have ex := expansion a b x x
  unfold minor at ex ⊢
  linear_combination -ex

theorem ray_expansion (a b x y : Point3) :
    (dot3 a a * minor a b) * dot3 x y = minor a b * dot3 a x * dot3 a y +
      radius a b x * radius a b y * (ray a b x).dot (ray a b y) := by
  rw [expansion,UnitRay.direction_dot]
  ring

theorem coordinates_inj {a b x y : Point3} (pos : 0 < dot3 a a * minor a b)
    (height : dot3 a x = dot3 a y) (r : radius a b x = radius a b y)
    (direction : ray a b x = ray a b y) : x = y := by
  have test (t : Point3) : dot3 x t = dot3 y t := by
    apply mul_left_cancel₀ pos.ne'
    rw [ray_expansion,ray_expansion,height,r,direction]
  exact Prod.ext (by simpa [dot3] using test (1,0,0))
    (Prod.ext (by simpa [dot3] using test (0,1,0)) (by simpa [dot3] using test (0,0,1)))

end RowFrame

open RowFrame

private noncomputable def cylindricalSample {V : Type*} [Fintype V]
    (G : Graph V) (p : V → Point3) (a b x : V) : (StableColor × ℝ × ℝ) × UnitRay :=
  ((profile G a x,dot3 (p a) (p x),radius (p a) (p b) (p x)),ray (p a) (p b) (p x))

private theorem sample_injective {V : Type*} [Fintype V] {G : Graph V} {p : V → Point3}
    (inj : Function.Injective p) {a b : V} (pos : 0 < dot3 (p a) (p a) * minor (p a) (p b)) :
    Function.Injective (cylindricalSample G p a b) := by
  intro i j eq
  apply inj
  exact coordinates_inj pos (congrArg (fun v => v.1.2.1) eq)
    (congrArg (fun v => v.1.2.2) eq) (congrArg Prod.snd eq)

private theorem zero_ray {a b x : Point3} (h : radius a b x = 0) :
    ray a b x = UnitRay.horizontal := by simp [ray,UnitRay.direction,h]

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
variable {p : V → Point3} {q : W → Point3}

private theorem align_in_frame
    (ip : Function.Injective p) (iq : Function.Injective q)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {a b z : V} {c d w : W} (ha : p a ≠ 0) (hb : 0 < minor (p a) (p b))
    (pair : profile G a b = profile H c d) (f : V ≃ W) (fz : f z = w)
    (hf : ∀ x, profile G a x = profile H c (f x) ∧ profile G x b = profile H (f x) d)
    (z_axis : transY (p a) (p b) (p z) = 0) :
    ∃ e : V ≃ W, e a = c ∧ e z = w ∧ Column G H e a ∧
      ∀ i j, dot3 (p i) (p j) = dot3 (q (e i)) (q (e j)) := by
  classical
  let P := cylindricalSample G p a b
  let Q := cylindricalSample H q c d
  have aa : dot3 (p a) (p a) = dot3 (q c) (q c) := coh (profile_right_endpoint (profile_reverse pair))
  have ab : dot3 (p a) (p b) = dot3 (q c) (q d) := coh pair
  have bb : dot3 (p b) (p b) = dot3 (q d) (q d) := coh (profile_right_endpoint pair)
  have md : minor (p a) (p b) = minor (q c) (q d) := by simp only [minor,aa,ab,bb]
  have pos := mul_pos (self_pos ha) hb
  have iP : Function.Injective P := sample_injective ip pos
  have iQ : Function.Injective Q := sample_injective iq (aa ▸ md ▸ pos)
  have tag {i j} (r : profile G a i = profile H c j) : (P i).1 = (Q j).1 := by
    have ax : dot3 (p a) (p i) = dot3 (q c) (q j) := coh r
    have xx : dot3 (p i) (p i) = dot3 (q j) (q j) := coh (profile_right_endpoint r)
    exact Prod.ext r (Prod.ext ax (by simp only [P,Q,cylindricalSample,radius_eq,minor,aa,ab,bb,ax,xx]))
  have first (i) : (P i).1 = (Q (f i)).1 ∧ (P i).2.x = (Q (f i)).2.x := by
    have label := tag (hf i).1
    refine ⟨label,?_⟩
    have rr : radius (p a) (p b) (p i) = radius (q c) (q d) (q (f i)) := congrArg (fun t => t.2.2) label
    have xx : transX (p a) (p b) (p i) = transX (q c) (q d) (q (f i)) := by
      simp only [transX,aa,ab,coh (profile_reverse (hf i).2),coh (hf i).1]
    change (ray _ _ _).x = (ray _ _ _).x
    by_cases zero : radius (p a) (p b) (p i) = 0
    · rw [zero_ray zero,zero_ray (rr ▸ zero)]
    · apply mul_left_cancel₀ zero
      calc
        _ = transX (p a) (p b) (p i) := UnitRay.direction_x _ _
        _ = _ := xx
        _ = _ := by rw [rr]; exact (UnitRay.direction_x _ _).symm
  have second (t) (off : (P t).2.y ≠ 0) : ∃ g : V ≃ W, ∀ i, (P i).1 = (Q (g i)).1 ∧
      (P t).2.dot (P i).2 = (Q (f t)).2.dot (Q (g i)).2 := by
    obtain ⟨g,hg⟩ := match_witnesses (hf t).1
    refine ⟨g,fun i => ⟨tag (hg i).1,?_⟩⟩
    have rt : radius (p a) (p b) (p t) = radius (q c) (q d) (q (f t)) :=
      congrArg (fun k => k.2.2) (first t).1
    have ri : radius (p a) (p b) (p i) = radius (q c) (q d) (q (g i)) :=
      congrArg (fun k => k.2.2) (tag (hg i).1)
    change (ray _ _ _).dot (ray _ _ _) = (ray _ _ _).dot (ray _ _ _)
    by_cases zero : radius (p a) (p b) (p i) = 0
    · rw [zero_ray zero,zero_ray (ri.symm.trans zero)]
      simpa [UnitRay.dot,UnitRay.horizontal] using (first t).2
    · have nz : radius (p a) (p b) (p t) ≠ 0 := fun h => off (congrArg UnitRay.y (zero_ray h))
      apply mul_left_cancel₀ (mul_ne_zero nz zero)
      have source := ray_expansion (p a) (p b) (p t) (p i)
      have target := ray_expansion (q c) (q d) (q (f t)) (q (g i))
      have ti : dot3 (p t) (p i) = dot3 (q (f t)) (q (g i)) := coh (profile_reverse (hg i).2)
      have at' : dot3 (p a) (p t) = dot3 (q c) (q (f t)) := coh (hf t).1
      have ai : dot3 (p a) (p i) = dot3 (q c) (q (g i)) := coh (hg i).1
      rw [aa,md,ti,at',ai] at source
      rw [rt,ri]
      rw [rt,ri] at source
      linarith only [source,target]
  obtain ⟨s,e,he⟩ := align_ray_clouds P Q iP iQ f first second
  have row (i) : profile G a i = profile H c (e i) := congrArg Prod.fst (he i).1
  have root : e a = c := ((profile_diagonal (row a)).mp rfl).symm
  have zy : (P z).2.y = 0 := by
    change (UnitRay.direction _ _).y = 0
    rw [z_axis,UnitRay.direction_axis]
  have zray : (Q (f z)).2 = (P z).2 := by
    rcases UnitRay.same_x (first z).2.symm with eq | eq
    · exact eq
    · exact eq.trans (UnitRay.orient_axis true zy)
  have ez : e z = f z := by
    apply iQ
    apply Prod.ext ((he z).1.symm.trans (first z).1)
    rw [zray,← UnitRay.orient_axis s zy,(he z).2,UnitRay.orient_twice]
  refine ⟨e,root,ez.trans fz,fun x => root ▸ profile_reverse (row x),fun i j => ?_⟩
  apply mul_left_cancel₀ pos.ne'
  have hi : dot3 (p a) (p i) = dot3 (q c) (q (e i)) := coh (row i)
  have hj : dot3 (p a) (p j) = dot3 (q c) (q (e j)) := coh (row j)
  have ri : radius (p a) (p b) (p i) = radius (q c) (q d) (q (e i)) := congrArg (fun t => t.2.2) (he i).1
  have rj : radius (p a) (p b) (p j) = radius (q c) (q d) (q (e j)) := congrArg (fun t => t.2.2) (he j).1
  have dot : (P i).2.dot (P j).2 = (Q (e i)).2.dot (Q (e j)).2 := by
    rw [(he i).2,(he j).2,UnitRay.dot_orient]
  rw [ray_expansion,aa,md,ray_expansion,hi,hj,ri,rj]
  change _ + _ * (P i).2.dot (P j).2 = _ + _ * (Q (e i)).2.dot (Q (e j)).2
  rw [dot]

/-- Lema de alineación de una fila del manuscrito. Una pareja de igual color
estable, con raíz no nula, admite una misma biyección que respeta ambas
marcas, todos los colores de la fila y todo el Gram. -/
theorem row_gram_alignment (ip : Function.Injective p) (iq : Function.Injective q)
    (coh : Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)))
    {a z : V} {c w : W} (ha : p a ≠ 0) (pair : profile G a z = profile H c w) :
    ∃ e : V ≃ W, e a = c ∧ e z = w ∧ Column G H e a ∧
      ∀ i j, dot3 (p i) (p j) = dot3 (q (e i)) (q (e j)) := by
  classical
  obtain ⟨f,fz,hf⟩ := match_witnesses_at pair pair (profile_right_endpoint pair)
  by_cases hz : 0 < minor (p a) (p z)
  · exact align_in_frame ip iq coh ha hz pair f fz hf (normal_self _ _)
  have zaxis := (minor_nonneg (p a) (p z)).antisymm' (le_of_not_gt hz)
  by_cases extra : ∃ b, 0 < minor (p a) (p b)
  · obtain ⟨b,hb⟩ := extra
    obtain ⟨g,gz,hg⟩ := match_witnesses_at (hf b).1 pair (profile_reverse (hf b).2)
    exact align_in_frame ip iq coh ha hb (hf b).1 g gz hg (normal_on_axis zaxis _)
  have axes (i) : minor (p a) (p i) = 0 :=
    (minor_nonneg _ _).antisymm' (le_of_not_gt fun h => extra ⟨i,h⟩)
  have aa : dot3 (p a) (p a) = dot3 (q c) (q c) := coh (profile_right_endpoint (profile_reverse pair))
  have height (i) : dot3 (p a) (p i) = dot3 (q c) (q (f i)) := coh (hf i).1
  have norm (i) : dot3 (p i) (p i) = dot3 (q (f i)) (q (f i)) := coh (profile_right_endpoint (hf i).1)
  have other (i) : minor (q c) (q (f i)) = 0 := by
    simpa only [minor,aa,height,norm] using axes i
  have root : f a = c := ((profile_diagonal (hf a).1).mp rfl).symm
  refine ⟨f,root,fz,fun i => root ▸ profile_reverse (hf i).1,fun i j => ?_⟩
  apply mul_left_cancel₀ (self_pos ha).ne'
  rw [dot_on_axis (axes i),aa,dot_on_axis (other i),height,height]

private def coords3 (x : Point3) : Fin 3 → ℝ := ![x.1,x.2.1,x.2.2]
private def point3 (x : Fin 3 → ℝ) : Point3 := (x 0,x 1,x 2)

private theorem gram_point3 {I : Type*} (v : I → Fin 3 → ℝ) :
    gram v = fun i j => dot3 (point3 (v i)) (point3 (v j)) := by
  funext i j
  simp only [gram,Fin.sum_univ_three,point3,dot3]

theorem transport_space_cloud (p : V → Point3) (ip : Function.Injective p)
    (coh : Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)))
    (eqv : TwoEquivalent G H) : ∃ q : W → Point3, Function.Injective q ∧
      Agrees G H (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (q i) (q j)) := by
  have back (x : Point3) : point3 (coords3 x) = x := rfl
  have back' (x : Fin 3 → ℝ) : coords3 (point3 x) = x := by funext i; fin_cases i <;> rfl
  have ipc : Function.Injective (fun i => coords3 (p i)) :=
    (Function.LeftInverse.injective back).comp ip
  have gr : gram (fun i => coords3 (p i)) = fun i j => dot3 (p i) (p j) := gram_point3 _
  obtain ⟨v,iv,match'⟩ := transport_cloud _ ipc (gr ▸ coh) eqv
  rw [gr,gram_point3] at match'
  exact ⟨fun j => point3 (v j),(Function.LeftInverse.injective back').comp iv,match'⟩

/-- Criterio intrínseco de la buena raíz especular. Todos los supuestos sobre
la realización y sus fibras se comprueban solamente en el grafo de origen. -/
def HasMirrorRoot (G : Graph V) : Prop :=
  ∃ (a : V) (p : V → Point3), p a ≠ 0 ∧ Function.Injective p ∧
    Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)) ∧
    ∀ x y, profile G x a = profile G y a → p x = p y ∨ p x = mirror (p y)

theorem orbits_of_mirror_root (good : HasMirrorRoot G) : LiftsOrbits G H := by
  obtain ⟨a,p,ha,ip,source,fibers⟩ := good
  intro z w diag
  obtain ⟨q,iq,coh⟩ := transport_space_cloud p ip source (twoEquivalent_of_diagonal diag)
  obtain ⟨k,hk⟩ := match_witnesses diag
  obtain ⟨e,_,ez,row,aligned⟩ := row_gram_alignment ip iq coh ha (hk a).2
  obtain ⟨f,hf⟩ := iso_of_mirror_fibers ip fibers row coh aligned
  exact ⟨f,hf ▸ ez⟩

end PlanarWL
