import PlanarWL.FaryWoodSplit

/-! Elección del eje de expansión a partir de los dos rayos que separan
los bloques de vecinos. Las coordenadas auxiliares se deshacen al final:
los vértices ajenos a la contracción conservan sus posiciones iniciales. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology Classical
open PolygonSeparation (Plane)
noncomputable section

private def cross (p q : Plane) := p.1*q.2-p.2*q.1

/-- Combinación lineal de los dos vectores columna. -/
private def columns (p q : Plane) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight p + (LinearMap.snd ℝ ℝ ℝ).smulRight q

private theorem columns_injective {p q : Plane} (indep : cross p q ≠ 0) :
    Function.Injective (columns p q) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change i.1*p.1+i.2*q.1=j.1*p.1+j.2*q.1 at hx
  change i.1*p.2+i.2*q.2=j.1*p.2+j.2*q.2 at hy
  have first : cross p q*(i.1-j.1)=0 := by unfold cross; linear_combination q.2*hx-q.1*hy
  have second : cross p q*(i.2-j.2)=0 := by unfold cross; linear_combination p.1*hy-p.2*hx
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left indep))
    (sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left indep))

private def basis (p q : Plane) (indep : cross p q ≠ 0) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofBijective (columns p q)
    ⟨columns_injective indep,LinearMap.injective_iff_surjective.mp (columns_injective indep)⟩

private theorem basis_apply (p q z : Plane) (indep : cross p q ≠ 0) :
    basis p q indep z = z.1 • p + z.2 • q := rfl

private theorem cross_linear (L : Plane →ₗ[ℝ] Plane) (p q : Plane) :
    cross (L p) (L q) = cross (L (1,0)) (L (0,1)) * cross p q := by
  have span (v : Plane) : L v = v.1 • L (1,0) + v.2 • L (0,1) := by
    rw [←map_smul,←map_smul,←map_add]; exact congrArg L (by ext <;> simp)
  conv_lhs => rw [span p,span q]
  simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem orient_affine (e : Plane ≃ᵃ[ℝ] Plane) (a b c : Plane) :
    orient (e a) (e b) (e c) = cross (e.linear (1,0)) (e.linear (0,1)) * orient a b c := by
  change cross (e b-e a) (e c-e a) = _
  have diff (u v : Plane) : e u-e v = e.linear.toLinearMap (u-v) := (e.toAffineMap.linearMap_vsub u v).symm
  rw [diff,diff,cross_linear]; rfl

theorem gp_affine {V : Type*} {p : V → Plane} (h : GeneralPosition p) (e : Plane ≃ᵃ[ℝ] Plane) :
    GeneralPosition (e ∘ p) := by
  intro i j k ij ik jk bad
  have old := orient_affine e.symm ((e ∘ p) i) ((e ∘ p) j) ((e ∘ p) k)
  rw [bad,mul_zero] at old
  exact h i j k ij ik jk (by simpa only [Function.comp_apply,AffineEquiv.symm_apply_apply] using old)

theorem draw_affine {V : Type*} {G : SimpleGraph V} {p : V → Plane} (h : Drawing G p) (e : Plane ≃ᵃ[ℝ] Plane) :
    Drawing G (e ∘ p) :=
  drawing_of_edge_images h e.injective.injOn (fun _ _ _ => image_segment ℝ e.toAffineMap _ _)

private theorem opposite_of_affine (e : Plane ≃ᵃ[ℝ] Plane) {a b u c d v : Plane}
    (h : orient (e a) (e b) (e u) * orient (e c) (e d) (e v) < 0) :
    orient a b u * orient c d v < 0 := by
  rw [orient_affine,orient_affine] at h
  let D := cross (e.linear (1,0)) (e.linear (0,1))
  have prod : D^2 * (orient a b u * orient c d v) < 0 := by
    convert h using 1; dsimp [D]; ring
  exact lt_of_not_ge (fun nonneg => (not_lt_of_ge (mul_nonneg (sq_nonneg D) nonneg)) prod)

/-- Sector abierto menor que media vuelta entre dos rayos no colineales. -/
def InOpenSector (s a b x : Plane) : Prop :=
  ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ x-s = r • (a-s) + t • (b-s)

theorem inOpenSector_iff_turns {s a b x : Plane} (det : orient s a b ≠ 0) :
    InOpenSector s a b x ↔ 0 < orient s a x * orient s a b ∧ 0 < orient s x b * orient s a b := by
  let E := basis (a-s) (b-s) det
  let z := E.symm (x-s)
  have rep : x-s = z.1 • (a-s) + z.2 • (b-s) := (E.apply_symm_apply _).symm
  have coeff : InOpenSector s a b x ↔ 0 < z.1 ∧ 0 < z.2 := by
    constructor
    · rintro ⟨r,t,hr,ht,eq⟩
      have c : z=(r,t) := E.symm_apply_eq.mpr eq
      rw [c]; exact ⟨hr,ht⟩
    · exact fun h => ⟨_,_,h.1,h.2,rep⟩
  have hx := congrArg Prod.fst rep
  have hy := congrArg Prod.snd rep
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx hy
  have first : orient s a x = z.2 * orient s a b := by unfold orient; rw [hx,hy]; ring
  have second : orient s x b = z.1 * orient s a b := by unfold orient; rw [hx,hy]; ring
  rw [coeff,first,second,mul_assoc,mul_assoc]
  have positive := mul_self_pos.mpr det
  simp only [mul_pos_iff_of_pos_right positive,and_comm]

theorem sector_chart {s a b : Plane} (det : orient s a b ≠ 0) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e s = 0 ∧ e a = (1,0) ∧ e b = (0,1) ∧
      ∀ x, InOpenSector s a b x ↔ 0 < (e x).1 ∧ 0 < (e x).2 := by
  let E := basis (a-s) (b-s) det
  let e := (AffineEquiv.constVAdd ℝ Plane (-s)).trans E.symm.toAffineEquiv
  have atPoint (x : Plane) : e x = E.symm (x-s) := by
    change E.symm (-s+x) = _; rw [sub_eq_neg_add]
  have coords (x : Plane) (r t : ℝ) : e x = (r,t) ↔ x-s = r • (a-s) + t • (b-s) := by
    rw [atPoint]; exact E.symm_apply_eq
  refine ⟨e,by rw [atPoint,sub_self,map_zero],(coords _ _ _).2 (by simp),(coords _ _ _).2 (by simp),?_⟩
  intro x
  constructor
  · rintro ⟨r,t,hr,ht,eq⟩
    rw [(coords _ _ _).2 eq]
    exact ⟨hr,ht⟩
  · exact fun ⟨hr,ht⟩ => ⟨_,_,hr,ht,(coords _ _ _).1 rfl⟩

/-- Un cambio afín que lleva una terna positiva a otra positiva conserva
el signo de todas las áreas orientadas. -/
theorem chart_sign (e : Plane ≃ᵃ[ℝ] Plane) {s a b : Plane} (p : 0<orient s a b)
    (q : 0<orient (e s) (e a) (e b)) (x y z : Plane) :
    0<orient (e x) (e y) (e z) ↔ 0<orient x y z := by
  rw [orient_affine] at q ⊢
  exact mul_pos_iff_of_pos_left ((mul_pos_iff_of_pos_right p).mp q)

/-- El bloque de la derecha está en el cono cerrado. Los dos rayos
extremos pueden pertenecer también al bloque izquierdo. -/
def ConeBlocks {X : Type*} (G : SimpleGraph (X ⊕ Bool)) (p : Option X → Plane) (u v : X) : Prop :=
  let a := p (some u)-p none
  let b := p (some v)-p none
  (∀ i, G.Adj (.inr false) (.inl i) → ¬ InOpenSector (p none) (p (some u)) (p (some v)) (p (some i))) ∧
  (∀ i, G.Adj (.inr true) (.inl i) → ∃ r s : ℝ, 0≤r ∧ 0≤s ∧ p (some i)-p none = r • a+s • b)

private theorem choose_scale {X : Type*} [Finite X] (p : X → Plane) (nonzero : ∀ i, p i ≠ 0) :
    ∃ c : ℝ, 0<c ∧ ∀ i, (p i).1-c*(p i).2 ≠ 0 := by
  let bad (i : X) := (p i).1/(p i).2
  obtain ⟨c,above⟩ := (finite_range bad).bddAbove
  let k := max c 0+1
  have pos : 0<k := by dsimp [k]; linarith [le_max_right c 0]
  refine ⟨k,pos,?_⟩
  intro i eq
  by_cases zero : (p i).2=0
  · exact nonzero i (Prod.ext (by simpa [zero] using eq) zero)
  · have e : bad i=k := (div_eq_iff zero).mpr (by linarith)
    have h := above (mem_range_self i); dsimp [k] at e; linarith [le_max_left c 0]

/-- Expansión de Wood en las coordenadas del dibujo. Para cualquier
entorno del vértice contraído existe un dibujo rectilíneo con ambos
nuevos vértices dentro de ese entorno. Se mantienen los signos de las
ternas antiguas y los dos vecinos extremos quedan a lados opuestos. -/
theorem expand_in_cones {X : Type*} [Finite X] {G : SimpleGraph (X ⊕ Bool)} (p : Option X → Plane)
    (old : Drawing (contractGraph G) p) (gp : GeneralPosition p) {u v : X} (uv : u ≠ v)
    (blocks : ConeBlocks G p u v) {U : Set Plane} (near : U ∈ 𝓝 (p none)) :
    ∃ q : X ⊕ Bool → Plane, Drawing G q ∧ GeneralPosition q ∧
      (∀ i, q (.inl i)=p (some i)) ∧ q (.inr false)∈U ∧ q (.inr true)∈U ∧ PreservesTurns p q ∧
      orient (q (.inr false)) (q (.inr true)) (q (.inl u)) *
        orient (q (.inr false)) (q (.inr true)) (q (.inl v)) < 0 ∧
      orient (q (.inr false)) (q (.inr true)) (q (.inl u)) *
        orient (p none) (p (some u)) (p (some v)) < 0 := by
  let a := p (some u)-p none
  let b := p (some v)-p none
  have det : cross a b ≠ 0 := gp none (some u) (some v) (by simp) (by simp) (by simpa using uv)
  let E := basis a b det
  let coord (i : X) := E.symm (p (some i)-p none)
  have toCoord (i : X) (r s : ℝ) (eq : p (some i)-p none = r • a+s • b) : coord i=(r,s) :=
    E.symm_apply_eq.mpr eq
  have back (i : X) : p (some i)-p none = (coord i).1 • a+(coord i).2 • b := (E.apply_symm_apply _).symm
  have zero (i : X) : coord i ≠ 0 := by
    intro eq
    have h : p (some i)-p none = 0 := by simpa only [eq,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using back i
    exact Option.some_ne_none i (old.1 (sub_eq_zero.mp h))
  obtain ⟨k,pos,avoid⟩ := choose_scale coord zero
  have det' : cross (1,1) (k,-k) ≠ 0 := by dsimp [cross]; linarith
  let C := basis (1,1) (k,-k) det'
  let chart := ((AffineEquiv.constVAdd ℝ Plane (-p none)).trans E.symm.toAffineEquiv).trans C.toAffineEquiv
  let f (i : X) := chart (p (some i))
  have cs : chart (p none) = 0 := by change C (E.symm (-p none + p none))=0; simp
  have cf (i : X) : f i = ((coord i).1 + k*(coord i).2, (coord i).1 - k*(coord i).2) := by
    change C (E.symm (-p none+p (some i))) = _
    rw [show -p none+p (some i)=p (some i)-p none by abel]
    change C (coord i) = _
    rw [basis_apply]; ext <;> dsimp <;> ring
  have model : oldPosition f = chart ∘ p := by
    funext i; cases i with
    | none => exact cs.symm
    | some i => rfl
  have old' : Drawing (contractGraph G) (oldPosition f) := model ▸ draw_affine old chart
  have gp' : GeneralPosition (oldPosition f) := model ▸ gp_affine gp chart
  have off (i : X) : (f i).2 ≠ 0 := by rw [cf]; exact avoid i
  have order : OrderedBlocks G f := by
    intro i j left right _
    have small : (f i).1 ≤ |(f i).2| := by
      rw [cf]; dsimp
      by_cases h : 0 < (coord i).1
      · have nonpos : (coord i).2 ≤ 0 := le_of_not_gt (fun s => blocks.1 i left ⟨_,_,h,s,back i⟩)
        linarith [le_abs_self ((coord i).1-k*(coord i).2),mul_nonpos_of_nonneg_of_nonpos pos.le nonpos]
      · linarith [neg_le_abs ((coord i).1-k*(coord i).2)]
    have big : |(f j).2| ≤ (f j).1 := by
      obtain ⟨r,s,hr,hs,eq⟩ := blocks.2 j right
      rw [cf,toCoord _ _ _ eq,abs_le]; dsimp; constructor <;> linarith [mul_nonneg pos.le hs]
    exact ((div_le_one (abs_pos.mpr (off i))).mpr small).trans ((one_le_div (abs_pos.mpr (off j))).mpr big)
  have leftNear : ∀ᶠ t in 𝓝[>] (0:ℝ), chart.symm (leftPoint t) ∈ U := by
    have cont : Continuous (fun t => chart.symm (leftPoint t)) :=
      chart.symm.continuous_of_finiteDimensional.comp (by unfold leftPoint; fun_prop)
    have at0 : chart.symm (leftPoint 0) = p none := chart.symm_apply_eq.mpr (by simpa [leftPoint] using cs.symm)
    exact mem_nhdsWithin_of_mem_nhds ((cont.tendsto 0) (at0.symm ▸ near))
  have rightNear : ∀ᶠ t in 𝓝[>] (0:ℝ), chart.symm (rightPoint t) ∈ U := by
    have cont : Continuous (fun t => chart.symm (rightPoint t)) :=
      chart.symm.continuous_of_finiteDimensional.comp (by unfold rightPoint; fun_prop)
    have at0 : chart.symm (rightPoint 0) = p none := chart.symm_apply_eq.mpr (by simpa [rightPoint] using cs.symm)
    exact mem_nhdsWithin_of_mem_nhds ((cont.tendsto 0) (at0.symm ▸ near))
  let q (t : ℝ) := chart.symm ∘ splitPosition f t
  have cont (i) : Continuous (fun t => q t i) :=
    chart.symm.continuous_of_finiteDimensional.comp (continuous_split f i)
  have start (i) : q 0 i = p (collapse i) := by
    change chart.symm (splitPosition f 0 i) = _
    rw [at_zero,model]; exact chart.symm_apply_apply _
  have good := (expand_drawing old' gp' off order).and
    (leftNear.and (rightNear.and ((eventually_preservesTurns gp q cont start).and self_mem_nhdsWithin)))
  obtain ⟨t,⟨draw,gen⟩,hl,hr,turns,positive⟩ := good.exists
  have hu := toCoord u 1 0 (by simp [a])
  have hv := toCoord v 0 1 (by simp [b])
  have ht : 0 < t := positive
  refine ⟨q t,draw_affine draw chart.symm,gp_affine gen chart.symm,fun i => chart.symm_apply_apply _,
    hl,hr,turns,opposite_of_affine chart ?_,opposite_of_affine chart ?_⟩
  · simp only [q,Function.comp_apply,AffineEquiv.apply_symm_apply,splitPosition,cf,hu,hv]
    dsimp [orient,leftPoint,rightPoint]; ring_nf
    nlinarith [mul_pos (sq_pos_of_pos ht) pos]
  · change _ * orient (chart (p none)) (f u) (f v) < 0
    simp only [q,Function.comp_apply,AffineEquiv.apply_symm_apply,splitPosition,cs,cf,hu,hv]
    dsimp [orient,leftPoint,rightPoint]; ring_nf
    nlinarith [mul_pos ht pos]

end
end PlanarWL.Tutte.Fary.Wood
