import PlanarWL.FaryPole
import Mathlib.Topology.Order.Compact

/-! Las imágenes de las aristas por el cambio de polo son poligonales.
En cada sector la coordenada radial es una forma lineal y la transformación
envía cada segmento completo a la cuerda entre sus extremos. -/

namespace PlanarWL.Tutte.Fary

open Set Metric
open PolygonSeparation (Plane)

noncomputable section

private def form (k : Fin 4) : Plane →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, -(ContinuousLinearMap.fst ℝ ℝ ℝ),
    ContinuousLinearMap.snd ℝ ℝ ℝ, -(ContinuousLinearMap.snd ℝ ℝ ℝ)] k

private def sector (a : Plane) (k : Fin 4) : Set Plane :=
  {x | ∀ j, form j (x-a) ≤ form k (x-a)}

private theorem closed_sector (a : Plane) (k : Fin 4) : IsClosed (sector a k) := by
  change IsClosed {x : Plane | ∀ j, form j (x-a) ≤ form k (x-a)}
  simp only [setOf_forall]
  exact isClosed_iInter (fun j => isClosed_le ((form j).continuous.comp (continuous_id.sub continuous_const))
    ((form k).continuous.comp (continuous_id.sub continuous_const)))

private theorem mix_sub (a x y : Plane) {u v : ℝ} (sum : u+v=1) :
    u • x + v • y - a = u • (x-a) + v • (y-a) := by
  rw [smul_sub,smul_sub]
  have h : u • a + v • a = a := by rw [←add_smul,sum,one_smul]
  calc
    u • x + v • y - a = u • x + v • y - (u • a + v • a) := by rw [h]
    _ = _ := by abel

private theorem convex_sector (a : Plane) (k : Fin 4) : Convex ℝ (sector a k) := by
  intro x hx y hy u v hu hv sum j
  simp only [mix_sub a x y sum,map_add,map_smul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx j) hu) (mul_le_mul_of_nonneg_left (hy j) hv)

private theorem sector_cover (a x : Plane) : ∃ k, x ∈ sector a k := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => form j (x-a)) Finset.univ_nonempty
  exact ⟨k,fun j => hk j (Finset.mem_univ _)⟩

private theorem dist_of_sector {a x : Plane} {k : Fin 4} (hx : x ∈ sector a k) :
    dist x a = form k (x-a) := by
  rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_antisymm
  · exact max_le (abs_le.mpr ⟨by linarith only [show -(x-a).1 ≤ form k (x-a) from hx 1],hx 0⟩)
      (abs_le.mpr ⟨by linarith only [show -(x-a).2 ≤ form k (x-a) from hx 3],hx 2⟩)
  · fin_cases k <;> dsimp [form]
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact (neg_le_abs _).trans (le_max_left _ _)
    · exact (le_abs_self _).trans (le_max_right _ _)
    · exact (neg_le_abs _).trans (le_max_right _ _)

private theorem pole_same_sector {a x : Plane} {r : ℝ} (rp : 0 < r) (far : r < dist x a)
    {k : Fin 4} (hx : x ∈ sector a k) : poleMap a r x ∈ sector a k := by
  intro j
  simp only [poleMap,add_sub_cancel_left,map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (div_pos rp (sub_pos.mpr far)).le

private theorem mix_dist {a x y : Plane} {k : Fin 4} (hx : x ∈ sector a k) (hy : y ∈ sector a k)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1) :
    dist (u • x + v • y) a = u * dist x a + v * dist y a := by
  rw [dist_of_sector (convex_sector a k hx hy hu hv sum),mix_sub a x y sum,map_add,map_smul,map_smul,
    dist_of_sector hx,dist_of_sector hy]
  rfl

private theorem pole_segment_mapsTo {a x y : Plane} {r : ℝ} {k : Fin 4}
    (sx : x ∈ sector a k) (sy : y ∈ sector a k) (hx : r < dist x a) (hy : r < dist y a) :
    MapsTo (poleMap a r) (segment ℝ x y) (segment ℝ (poleMap a r x) (poleMap a r y)) ∧
      segment ℝ x y ⊆ (closedBall a r)ᶜ := by
  have each (z : Plane) (hz : z ∈ segment ℝ x y) :
      poleMap a r z ∈ segment ℝ (poleMap a r x) (poleMap a r y) ∧ r < dist z a := by
    obtain ⟨u,v,hu,hv,sum,rfl⟩ := hz
    let z := u • x + v • y
    let d := dist z a-r
    let dx := dist x a-r
    let dy := dist y a-r
    have mix : d = u*dx+v*dy := by
      dsimp [d,dx,dy,z]
      rw [mix_dist sx sy hu hv sum]
      linear_combination r*sum
    have xp : 0 < dx := sub_pos.mpr hx
    have yp : 0 < dy := sub_pos.mpr hy
    have dp : 0 < d := by
      rw [mix]
      rcases hu.eq_or_lt with h|h
      · simp [←h] at sum
        simpa [←h,sum] using yp
      · exact add_pos_of_pos_of_nonneg (mul_pos h xp) (mul_nonneg hv yp.le)
    let U := u*dx/d
    let V := v*dy/d
    have weights : U+V=1 := by dsimp [U,V]; rw [←add_div,←mix,div_self dp.ne']
    have wu : U * (r/dx) = (r/d)*u := by dsimp [U]; field_simp; ring
    have wv : V * (r/dy) = (r/d)*v := by dsimp [V]; field_simp; ring
    refine ⟨⟨U,V,div_nonneg (mul_nonneg hu xp.le) dp.le,div_nonneg (mul_nonneg hv yp.le) dp.le,weights,?_⟩,sub_pos.mp dp⟩
    change U • (a + (r/dx) • (x-a)) + V • (a + (r/dy) • (y-a)) = a + (r/d) • (z-a)
    simp only [z,mix_sub a x y sum,smul_add,smul_smul,wu,wv]
    have wa : U • a + V • a = a := by rw [←add_smul,weights,one_smul]
    conv_rhs => lhs; rw [←wa]
    abel
  exact ⟨fun z h => (each z h).1,fun _ h => not_le.mpr (each _ h).2⟩

private theorem pole_image_segment {a x y : Plane} {r : ℝ} (rp : 0 < r) {k : Fin 4}
    (sx : x ∈ sector a k) (sy : y ∈ sector a k) (hx : r < dist x a) (hy : r < dist y a) :
    poleMap a r '' segment ℝ x y = segment ℝ (poleMap a r x) (poleMap a r y) := by
  apply Subset.antisymm (pole_segment_mapsTo sx sy hx hy).1.image_subset
  intro z hz
  obtain ⟨back,far⟩ := pole_segment_mapsTo (pole_same_sector rp hx sx) (pole_same_sector rp hy sy)
    (pole_outside rp hx) (pole_outside rp hy)
  have orig := back hz
  rw [pole_involution rp hx,pole_involution rp hy] at orig
  exact ⟨_,orig,pole_involution rp (lt_of_not_ge (far hz))⟩

theorem convex_clip {K : Set Plane} (closed : IsClosed K) (conv : Convex ℝ K) (p q : Plane) :
    let S := segment ℝ p q ∩ K
    S = ∅ ∨ ∃ x ∈ S, ∃ y ∈ S, S = segment ℝ x y := by
  let line : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let D : Set ℝ := Icc 0 1 ∩ line ⁻¹' K
  have cont : Continuous line := by
    change Continuous (fun t : ℝ => AffineMap.lineMap p q t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have compact : IsCompact D := isCompact_Icc.inter_right (closed.preimage cont)
  have convex : Convex ℝ D := (convex_Icc ..).inter (Convex.affine_preimage line conv)
  have image : line '' D = segment ℝ p q ∩ K := by
    rw [segment_eq_image_lineMap]
    exact image_inter_preimage _ _ _
  rcases D.eq_empty_or_nonempty with empty|nonempty
  · exact Or.inl (by rw [←image,empty,image_empty])
  · have interval := eq_Icc_of_connected_compact ⟨nonempty,convex.isPreconnected⟩ compact
    have lo := compact.sInf_mem nonempty
    have hi := compact.sSup_mem nonempty
    refine Or.inr ⟨line (sInf D),image ▸ mem_image_of_mem _ lo,line (sSup D),image ▸ mem_image_of_mem _ hi,?_⟩
    rw [←image]
    calc
      line '' D = line '' Icc (sInf D) (sSup D) := congrArg (fun t => line '' t) interval
      _ = _ := by rw [←segment_eq_Icc (csInf_le compact.bddBelow hi)]; exact image_segment ℝ line _ _

/-- Al cortar por los cuatro sectores, la imagen de una arista es unión de
a lo sumo cuatro segmentos cerrados; un sector vacío aporta el vacío. -/
theorem pole_image_polygonal {a x y : Plane} {r : ℝ} (rp : 0 < r)
    (far : segment ℝ x y ⊆ (closedBall a r)ᶜ) :
    ∃ pieces : Fin 4 → Set Plane, poleMap a r '' segment ℝ x y = ⋃ k, pieces k ∧
      ∀ k, pieces k = ∅ ∨ ∃ u v, pieces k = segment ℝ u v := by
  let pieces (k : Fin 4) := poleMap a r '' (segment ℝ x y ∩ sector a k)
  refine ⟨pieces,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨k,hk⟩ := sector_cover a w
      exact mem_iUnion.mpr ⟨k,w,⟨hw,hk⟩,rfl⟩
    · intro h
      obtain ⟨k,w,hw,rfl⟩ := mem_iUnion.mp h
      exact ⟨w,hw.1,rfl⟩
  · intro k
    rcases convex_clip (closed_sector a k) (convex_sector a k) x y with empty|⟨u,hu,v,hv,eq⟩
    · exact Or.inl (by simp [pieces,empty])
    · exact Or.inr ⟨_,_,by
        change poleMap a r '' (segment ℝ x y ∩ sector a k) = _
        rw [eq]
        exact pole_image_segment rp hu.2 hv.2 (lt_of_not_ge (far hu.1)) (lt_of_not_ge (far hv.1))⟩

end
end PlanarWL.Tutte.Fary
