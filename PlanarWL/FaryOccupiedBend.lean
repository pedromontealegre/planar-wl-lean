import PlanarWL.FaryEmptyBend

/-! Se separan los quiebres colineales y los que tienen el triángulo
vacío. La hipótesis geométrica residual solo trata un quiebre cuyo
triángulo encuentra alguna otra arista fuera de los dos extremos. -/

namespace PlanarWL.Tutte.Fary

open Set
open PolygonSeparation (Plane)
noncomputable section

private theorem normalize_bend (a x b : Plane) (ab : a ≠ b) :
    (∃ t : ℝ, AffineMap.lineMap a b t = x) ∨
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e a = (-1,0) ∧ e x = (0,1) ∧ e b = (1,0) := by
  let u : Plane := ((b.1-a.1)/2,(b.2-a.2)/2)
  let m : Plane := ((b.1+a.1)/2,(b.2+a.2)/2)
  let v := x-m
  let det := u.1*v.2-u.2*v.1
  by_cases zero : det = 0
  · left
    have col : (b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1) = 0 := by
      dsimp [det,u,v,m] at zero; linear_combination 2*zero
    by_cases hd : b.1-a.1=0
    · have nz : b.2-a.2 ≠ 0 := fun h => ab (Prod.ext (sub_eq_zero.mp hd).symm (sub_eq_zero.mp h).symm)
      have eqx : x.1=a.1 := by
        rw [hd,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at col
        exact sub_eq_zero.mp (col.resolve_left nz)
      refine ⟨(x.2-a.2)/(b.2-a.2),?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext
      · change (x.2-a.2)/(b.2-a.2)*(b.1-a.1)+a.1 = x.1
        simp [hd,eqx]
      · change (x.2-a.2)/(b.2-a.2)*(b.2-a.2)+a.2 = x.2
        field_simp
    · refine ⟨(x.1-a.1)/(b.1-a.1),?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext
      · change (x.1-a.1)/(b.1-a.1)*(b.1-a.1)+a.1 = x.1
        field_simp
      · change (x.1-a.1)/(b.1-a.1)*(b.2-a.2)+a.2 = x.2
        field_simp; linear_combination -col
  · right
    let L : Plane →ₗ[ℝ] Plane := (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
    have inject : Function.Injective L := by
      intro i j eq
      have ex := congrArg Prod.fst eq
      have ey := congrArg Prod.snd eq
      change i.1*u.1 + i.2*v.1 = j.1*u.1 + j.2*v.1 at ex
      change i.1*u.2 + i.2*v.2 = j.1*u.2 + j.2*v.2 at ey
      have hx : det*(i.1-j.1)=0 := by dsimp [det]; linear_combination v.2*ex-v.1*ey
      have hy : det*(i.2-j.2)=0 := by dsimp [det]; linear_combination u.1*ey-u.2*ex
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left zero))
        (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left zero))
    let M := LinearEquiv.ofBijective L ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩
    let E := M.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane m)
    have ev (z : Plane) : E.toEquiv z = m + (z.1 • u + z.2 • v) := rfl
    refine ⟨E.symm,E.symm_apply_eq.mpr ?_,E.symm_apply_eq.mpr ?_,E.symm_apply_eq.mpr ?_⟩ <;>
      rw [ev] <;> ext <;> dsimp [u,v,m] <;> ring

private theorem flat_bend {V : Type*} {G : SimpleGraph V} {q : V → Plane} (draw : Drawing G q)
    {x a b : V} (xa : G.Adj x a) (xb : G.Adj x b) {t : ℝ}
    (loc : AffineMap.lineMap (q a) (q b) t = q x) :
    segment ℝ (q a) (q x) ∪ segment ℝ (q x) (q b) = segment ℝ (q a) (q b) := by
  let line := AffineMap.lineMap (k := ℝ) (q a) (q b)
  have low : 0 ≤ t := le_of_not_gt (fun neg => by
    apply no_vertex_in_edge draw xb a
    have hx : q a ∈ line '' Ioo t 1 := ⟨0,⟨neg,zero_lt_one⟩,AffineMap.lineMap_apply_zero _ _⟩
    rw [←openSegment_eq_Ioo (neg.trans zero_lt_one),image_openSegment] at hx
    simpa only [line,loc,AffineMap.lineMap_apply_one] using hx)
  have high : t ≤ 1 := le_of_not_gt (fun big => by
    apply no_vertex_in_edge draw xa.symm b
    have hx : q b ∈ line '' Ioo 0 t := ⟨1,⟨zero_lt_one,big⟩,AffineMap.lineMap_apply_one _ _⟩
    rw [←openSegment_eq_Ioo (zero_lt_one.trans big),image_openSegment] at hx
    simpa only [line,loc,AffineMap.lineMap_apply_zero] using hx)
  have image := congrArg (fun s : Set ℝ => line '' s) (Icc_union_Icc_eq_Icc low high)
  simp only [image_union,←segment_eq_Icc low,←segment_eq_Icc high,
    ←segment_eq_Icc (zero_le_one : (0:ℝ)≤1),image_segment,line,loc,
    AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at image
  exact image

/-- Un quiebre cuyo triángulo cerrado está libre de otras aristas,
salvo por sus extremos, se endereza fijando punto por punto las demás.
La condición geométrica está en las coordenadas del dibujo original. -/
theorem straighten_bend_of_empty_hull {V : Type} [Fintype V] (G : SimpleGraph V) (q : V → Plane)
    (draw : Drawing G q) (x a b : V) (xa : G.Adj x a) (xb : G.Adj x b) (ab : a ≠ b)
    (empty : ∀ u v, G.Adj u v → u ≠ x → v ≠ x → segment ℝ (q u) (q v) ∩
      convexHull ℝ ({q a,q x,q b} : Set Plane) ⊆ {q a,q b}) :
    ∃ h : Plane ≃ₜ Plane, StraightensBend G q x a b h ∧
      ∀ u v, G.Adj u v → u ≠ x → v ≠ x → EqOn h id (segment ℝ (q u) (q v)) := by
  rcases normalize_bend (q a) (q x) (q b) (draw.1.ne ab) with ⟨t,loc⟩|⟨chart,left,peak,right⟩
  · refine ⟨Homeomorph.refl Plane,⟨?_,fun _ _ _ _ _ => image_id _⟩,fun _ _ _ _ _ _ _ => rfl⟩
    rw [show (Homeomorph.refl Plane : Plane → Plane) = id from rfl,image_id]
    exact flat_bend draw xa xb loc
  · apply straighten_empty_triangle G q x a b chart left peak right
    intro u v uv ux vx z hz
    have mapped : chart '' convexHull ℝ ({q a,q x,q b} : Set Plane) = bendTriangle := by
      rw [bendTriangle_eq_convexHull,show chart '' convexHull ℝ ({q a,q x,q b} : Set Plane) =
        convexHull ℝ (chart '' ({q a,q x,q b} : Set Plane)) from chart.toAffineMap.image_convexHull _]
      simp only [image_insert_eq,image_singleton,left,peak,right]
    have edge := image_segment ℝ chart.toAffineMap (q u) (q v)
    obtain ⟨w,hw,rfl⟩ := (show chart '' segment ℝ (q u) (q v) = _ from edge).symm ▸ hz.1
    obtain ⟨y,hy,eq⟩ := mapped.symm ▸ hz.2
    have inside := empty u v uv ux vx ⟨hw,chart.injective eq ▸ hy⟩
    rcases inside with h|h
    · exact Or.inl (h ▸ left)
    · exact Or.inr (mem_singleton_iff.mp h ▸ right)

/-- Otra arista encuentra el triángulo cerrado del quiebre fuera de los
dos extremos. La arista puede atravesar la cuerda propuesta. -/
def StraightenOccupiedBend : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (q : V → Plane),
  Drawing G q → ∀ x a b : V, a ≠ b → ¬ G.Adj a b → (∀ y, G.Adj x y ↔ y=a ∨ y=b) →
    (∃ u v, G.Adj u v ∧ u ≠ x ∧ v ≠ x ∧ ∃ z ∈ segment ℝ (q u) (q v),
      z ∈ convexHull ℝ ({q a,q x,q b} : Set Plane) ∧ z ≠ q a ∧ z ≠ q b) →
    ∃ h : Plane ≃ₜ Plane, StraightensBend G q x a b h

theorem straightenOneBend_of_occupied (occupied : StraightenOccupiedBend) : StraightenOneBend := by
  intro V _ G q draw x a b ab nonedge neighbors
  classical
  by_cases hit : ∃ u v, G.Adj u v ∧ u ≠ x ∧ v ≠ x ∧ ∃ z ∈ segment ℝ (q u) (q v),
      z ∈ convexHull ℝ ({q a,q x,q b} : Set Plane) ∧ z ≠ q a ∧ z ≠ q b
  · exact occupied G q draw x a b ab nonedge neighbors hit
  · obtain ⟨h,flat,_⟩ := straighten_bend_of_empty_hull G q draw x a b
      ((neighbors a).mpr (Or.inl rfl)) ((neighbors b).mpr (Or.inr rfl)) ab (by
        intro u v edge ux vx z hz
        by_contra out
        exact hit ⟨u,v,edge,ux,vx,z,hz.1,hz.2,fun eq => out (Or.inl eq),fun eq => out (Or.inr eq)⟩)
    exact ⟨h,flat⟩

/-- El cambio de cara, las subdivisiones, la inducción en el número de
cortes y los quiebres de triángulo vacío ya están demostrados. -/
theorem faryWithChosenFace_of_occupied (occupied : StraightenOccupiedBend) : FaryWithChosenFace :=
  faryWithChosenFace_of_straightenOneBend (straightenOneBend_of_occupied occupied)

end
end PlanarWL.Tutte.Fary
