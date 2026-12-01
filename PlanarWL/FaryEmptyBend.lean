import PlanarWL.FaryBend

/-! Eliminación explícita de un vértice de grado dos cuando hay espacio
libre alrededor del triángulo formado por los dos tramos y su cuerda. -/

namespace PlanarWL.Tutte.Fary

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)
noncomputable section

private def height (s : ℝ) := max 0 (1-|s|)

private def down (c w y : ℝ) := min y (max (c*(y-w)) ((y-w)/c))
private def up (c w y : ℝ) := max y (min (y/c+w) (c*y+w))

private theorem down_le_iff (w x y : ℝ) {c : ℝ} (hc : 0<c) :
    down c w x ≤ y ↔ x ≤ up c w y := by
  simp only [down,up,min_le_iff,max_le_iff,le_max_iff,le_min_iff,div_le_iff₀ hc,le_div_iff₀ hc]
  rw [mul_comm c (x-w),←le_div_iff₀ hc]
  constructor <;> rintro (h|⟨h,k⟩)
  · exact Or.inl h
  · exact Or.inr ⟨by linarith,by linarith [mul_comm c y]⟩
  · exact Or.inl h
  · exact Or.inr ⟨by linarith,by linarith [mul_comm c y]⟩

private theorem down_lt_iff (w x y : ℝ) {c : ℝ} (hc : 0<c) :
    down c w x < y ↔ x < up c w y := by
  simp only [down,up,min_lt_iff,max_lt_iff,lt_max_iff,lt_min_iff,div_lt_iff₀ hc,lt_div_iff₀ hc]
  rw [mul_comm c (x-w),←lt_div_iff₀ hc]
  constructor <;> rintro (h|⟨h,k⟩)
  · exact Or.inl h
  · exact Or.inr ⟨by linarith,by linarith [mul_comm c y]⟩
  · exact Or.inl h
  · exact Or.inr ⟨by linarith,by linarith [mul_comm c y]⟩

/-- En coordenadas normalizadas los extremos son (-1,0) y (1,0), y el
vértice intermedio es (0,1). Este abierto es el lugar en que se mueven
los puntos; se puede estrechar tomando un parámetro positivo pequeño. -/
def bendNeighborhood (c : ℝ) : Set Plane :=
  {z | c*(z.2-height z.1) < z.2 ∧ (z.2-height z.1)/c < z.2}

private def flatten (c : ℝ) (hc : 0<c) : Plane ≃ₜ Plane where
  toFun z := (z.1,down c (height z.1) z.2)
  invFun z := (z.1,up c (height z.1) z.2)
  left_inv z := by
    refine Prod.ext (by rfl) ?_
    exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _ ((down_lt_iff _ _ _ hc).mpr h))))
      ((down_le_iff _ _ _ hc).mp le_rfl)
  right_inv z := by
    refine Prod.ext (by rfl) ?_
    exact le_antisymm ((down_le_iff _ _ _ hc).mpr le_rfl)
      (le_of_not_gt (fun h => lt_irrefl _ ((down_lt_iff _ _ _ hc).mp h)))
  continuous_toFun := by dsimp [height,down]; fun_prop
  continuous_invFun := by dsimp [height,up]; fun_prop

private theorem fixed {c : ℝ} (hc : 0<c) {z : Plane} (h : z ∉ bendNeighborhood c) :
    flatten c hc z = z := by
  refine Prod.ext (by rfl) ?_
  change min _ _ = _
  apply min_eq_left
  exact le_of_not_gt (fun small => h (max_lt_iff.mp small))

private theorem flattens_top {c : ℝ} (hc : 0<c) (s : ℝ) :
    flatten c hc (s,height s) = (s,0) := by
  change (s,down c (height s) (height s)) = _
  simp [down,height]

private abbrev A : Plane := (-1,0)
private abbrev B : Plane := (1,0)
private abbrev P : Plane := (0,1)

private theorem roof_eq : segment ℝ A P ∪ segment ℝ P B =
    (fun s : ℝ => (s,height s)) '' Icc (-1) 1 := by
  ext z
  constructor
  · rintro (⟨a,b,ha,hb,sum,rfl⟩|⟨a,b,ha,hb,sum,rfl⟩)
    · refine ⟨-a,⟨by linarith,by linarith⟩,?_⟩
      ext <;> simp [height,abs_of_nonpos (neg_nonpos.mpr ha),max_eq_right (by linarith : 0 ≤ 1-a)]; linarith
    · refine ⟨b,⟨by linarith,by linarith⟩,?_⟩
      ext <;> simp [height,abs_of_nonneg hb,max_eq_right (by linarith : 0 ≤ 1-b)]; linarith
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    rcases le_total s 0 with h|h
    · left
      refine ⟨-s,1+s,by linarith,by linarith,by ring,?_⟩
      ext <;> simp [height,abs_of_nonpos h,max_eq_right (by linarith : 0 ≤ 1+s)]
    · right
      refine ⟨1-s,s,by linarith,h,by ring,?_⟩
      ext <;> simp [height,abs_of_nonneg h,max_eq_right (by linarith : 0 ≤ 1-s)]

private theorem base_eq : segment ℝ A B = (fun s : ℝ => (s,0)) '' Icc (-1) 1 := by
  ext z
  constructor
  · rintro ⟨a,b,ha,hb,sum,rfl⟩
    exact ⟨-a+b,⟨by linarith,by linarith⟩,by ext <;> simp⟩
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    refine ⟨(1-s)/2,(1+s)/2,by linarith,by linarith,by ring,?_⟩
    ext <;> simp; ring

private theorem flatten_roof {c : ℝ} (hc : 0<c) :
    flatten c hc '' (segment ℝ A P ∪ segment ℝ P B) = segment ℝ A B := by
  rw [roof_eq,base_eq,image_image]
  exact image_congr (fun s _ => flattens_top hc s)

/-- Enderezamiento con todas las otras aristas fijas. El abierto se
especifica en cualquier carta afín que lleve los tres vértices a las
posiciones indicadas. -/
theorem straighten_in_clear_neighborhood {V : Type*} (G : SimpleGraph V) (q : V → Plane)
    (x a b : V) (chart : Plane ≃ᵃ[ℝ] Plane)
    (left : chart (q a) = (-1,0)) (peak : chart (q x) = (0,1)) (right : chart (q b) = (1,0))
    {c : ℝ} (hc : 0<c) (clear : ∀ u v, G.Adj u v → u ≠ x → v ≠ x →
      Disjoint (segment ℝ (chart (q u)) (chart (q v))) (bendNeighborhood c)) :
    ∃ h : Plane ≃ₜ Plane, StraightensBend G q x a b h ∧
      ∀ u v, G.Adj u v → u ≠ x → v ≠ x → EqOn h id (segment ℝ (q u) (q v)) := by
  let e := chart.toHomeomorphOfFiniteDimensional
  let H := (e.trans (flatten c hc)).trans e.symm
  have chartH (z : Plane) : chart (H z) = flatten c hc (chart z) := e.apply_symm_apply _
  have mapped (s t : Plane) : chart '' segment ℝ s t = segment ℝ (chart s) (chart t) :=
    image_segment ℝ chart.toAffineMap _ _
  have Afix : flatten c hc A = A := by simpa [height,A] using flattens_top hc (-1)
  have Bfix : flatten c hc B = B := by simpa [height,B] using flattens_top hc 1
  have atPoint (u v : V) (edge : G.Adj u v) (ux : u ≠ x) (vx : v ≠ x) :
      EqOn H id (segment ℝ (q u) (q v)) := by
    intro z hz
    apply chart.injective
    rw [chartH]; apply fixed
    exact disjoint_left.mp (clear u v edge ux vx) (mapped _ _ ▸ mem_image_of_mem chart hz)
  refine ⟨H,⟨?_,?_⟩,atPoint⟩
  · apply Set.image_injective.mpr chart.injective
    calc
      chart '' (H '' (segment ℝ (q a) (q x) ∪ segment ℝ (q x) (q b))) =
          flatten c hc '' (chart '' (segment ℝ (q a) (q x) ∪ segment ℝ (q x) (q b))) := by
            rw [image_image,image_image]; exact image_congr (fun z _ => chartH z)
      _ = segment ℝ A B := by rw [image_union,mapped,mapped,left,peak,right]; exact flatten_roof hc
      _ = chart '' segment ℝ (H (q a)) (H (q b)) := by rw [mapped,chartH,chartH,left,right,Afix,Bfix]
  · intro u v edge ux vx
    have eq := atPoint u v edge ux vx
    rw [eq (left_mem_segment ℝ _ _),eq (right_mem_segment ℝ _ _)]
    exact (image_congr eq).trans (image_id _)


private def halfPlane (a b k : ℝ) : Set Plane := {z | a*z.1+b*z.2 ≤ k}

private theorem half_closed (a b k : ℝ) : IsClosed (halfPlane a b k) :=
  isClosed_le (by fun_prop) continuous_const

private theorem half_convex (a b k : ℝ) : Convex ℝ (halfPlane a b k) := by
  intro x hx y hy u v hu hv sum
  change a*x.1+b*x.2 ≤ k at hx
  change a*y.1+b*y.2 ≤ k at hy
  change a*(u*x.1+v*y.1)+b*(u*x.2+v*y.2) ≤ k
  calc
    _ = u*(a*x.1+b*x.2)+v*(a*y.1+b*y.2) := by ring
    _ ≤ u*k+v*k := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = k := by rw [←add_mul,sum,one_mul]

private def cell (s : ℝ) (upper : Bool) : Set Plane :=
  (halfPlane (-s) 0 1 ∩ halfPlane s 0 0) ∩
    (if upper then halfPlane s (-2) (-1) else halfPlane (-s) 2 1)

private def safe (s : ℝ) (upper : Bool) (c : ℝ) : Set Plane :=
  if upper then halfPlane s (c-1) (-1) else halfPlane (c*s) (1-c) (-c)

/-- Interior y lados del triángulo de extremos (-1,0), (1,0) y (0,1). -/
def bendTriangle : Set Plane :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ 1+z.1 ∧ z.2 ≤ 1-z.1}

theorem bendTriangle_eq_convexHull :
    bendTriangle = convexHull ℝ ({(-1,0),(0,1),(1,0)} : Set Plane) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨zero,left,right⟩ := hz
    apply mem_convexHull_of_exists_fintype
      (![(1-z.2-z.1)/2,z.2,(1-z.2+z.1)/2] : Fin 3 → ℝ) (![A,P,B] : Fin 3 → Plane)
    · intro i; fin_cases i <;> dsimp <;> linarith
    · rw [Fin.sum_univ_three]; dsimp; ring
    · intro i; fin_cases i <;> simp [A,P,B]
    · rw [Fin.sum_univ_three]; ext <;> dsimp [A,P,B] <;> ring
  · apply convexHull_min
    · intro z h
      rcases h with rfl|rfl|h
      · norm_num [bendTriangle]
      · norm_num [bendTriangle]
      · obtain rfl := mem_singleton_iff.mp h
        norm_num [bendTriangle]
    · have eq : bendTriangle = halfPlane 0 (-1) 0 ∩ (halfPlane (-1) 1 1 ∩ halfPlane 1 1 1) := by
        ext z
        change (0 ≤ z.2 ∧ z.2 ≤ 1+z.1 ∧ z.2 ≤ 1-z.1) ↔
          (0*z.1+ -1*z.2 ≤ 0 ∧ -1*z.1+1*z.2 ≤ 1 ∧ 1*z.1+1*z.2 ≤ 1)
        constructor <;> rintro ⟨h,i,j⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
      rw [eq]; exact (half_convex ..).inter ((half_convex ..).inter (half_convex ..))

private theorem safe_near (s : ℝ) (sgn : s=1 ∨ s= -1) (upper : Bool) {z : Plane}
    (hz : z ∈ cell s upper) (avoids : z ∈ bendTriangle → z=A ∨ z=B) :
    ∀ᶠ c : ℝ in 𝓝 0, z ∈ safe s upper c := by
  have slab : -1 ≤ s*z.1 ∧ s*z.1 ≤ 0 := by
    have lo := hz.1.1; have hi := hz.1.2
    change -s*z.1+0*z.2 ≤ 1 at lo
    change s*z.1+0*z.2 ≤ 0 at hi
    constructor <;> linarith
  have inTriangle (nonneg : 0 ≤ z.2) (bound : z.2 ≤ 1+s*z.1) : z ∈ bendTriangle := by
    rcases sgn with rfl|rfl <;> refine ⟨nonneg,?_,?_⟩ <;> linarith [slab.2]
  by_cases inClosed : z ∈ bendTriangle
  · have atEnd := avoids inClosed
    filter_upwards with c
    rcases atEnd with rfl|rfl <;> rcases sgn with rfl|rfl <;> cases upper <;>
      norm_num [cell,halfPlane,safe,A,B] at hz ⊢
  · cases upper with
    | false =>
      have lower := hz.2
      change -s*z.1+2*z.2 ≤ 1 at lower
      have neg : z.2 < 0 := lt_of_not_ge (fun ge => inClosed (inTriangle ge (by linarith [slab.1])))
      let F (c : ℝ) := c*s*z.1+(1-c)*z.2+c
      have cl : Continuous F := by dsimp [F]; fun_prop
      have start : F 0 < 0 := by simpa [F] using neg
      filter_upwards [cl.continuousAt.eventually_lt continuousAt_const start] with c hc
      change c*s*z.1+(1-c)*z.2 ≤ -c
      dsimp [F] at hc; linarith
    | true =>
      have higher := hz.2
      change s*z.1+ -2*z.2 ≤ -1 at higher
      have pos : 1+s*z.1 < z.2 := lt_of_not_ge (fun le => inClosed (inTriangle (by linarith [slab.1]) le))
      let F (c : ℝ) := s*z.1+(c-1)*z.2
      have cl : Continuous F := by dsimp [F]; fun_prop
      have start : F 0 < -1 := by dsimp [F]; linarith
      filter_upwards [cl.continuousAt.eventually_lt continuousAt_const start] with c hc
      exact hc.le

private theorem segment_safe (s : ℝ) (sgn : s=1 ∨ s= -1) (upper : Bool) {u v : Plane}
    (avoid : ∀ z ∈ segment ℝ u v, z ∈ bendTriangle → z=A ∨ z=B) :
    ∀ᶠ c : ℝ in 𝓝 0, segment ℝ u v ∩ cell s upper ⊆ safe s upper c := by
  have closed : IsClosed (cell s upper) := by
    cases upper <;> exact ((half_closed ..).inter (half_closed ..)).inter (half_closed ..)
  have convex : Convex ℝ (cell s upper) := by
    cases upper <;> exact ((half_convex ..).inter (half_convex ..)).inter (half_convex ..)
  rcases convex_clip closed convex u v with empty|⟨a,ha,b,hb,eq⟩
  · simp [empty]
  · filter_upwards [safe_near s sgn upper ha.2 (avoid a ha.1),safe_near s sgn upper hb.2 (avoid b hb.1)] with c ca cb
    rw [eq]
    have cover : Convex ℝ (safe s upper c) := by cases upper <;> exact half_convex ..
    exact cover.segment_subset ca cb

private theorem slab_safe {s c : ℝ} (sgn : s=1 ∨ s= -1) (hc : 0<c) (z : Plane)
    (slab : -1 ≤ s*z.1 ∧ s*z.1 ≤ 0) (cover : ∀ upper : Bool, z ∈ cell s upper → z ∈ safe s upper c) :
    z ∉ bendNeighborhood c := by
  have val : height z.1 = 1+s*z.1 := by
    have nonneg : 0 ≤ 1+s*z.1 := by linarith [slab.1]
    rcases sgn with rfl|rfl
    · simp only [one_mul] at *
      simp [height,abs_of_nonpos slab.2,nonneg]
    · have pos : 0 ≤ z.1 := by linarith [slab.2]
      simpa [height,abs_of_nonneg pos,sub_eq_add_neg] using max_eq_right nonneg
  have inSlab : z ∈ halfPlane (-s) 0 1 ∩ halfPlane s 0 0 := by
    constructor <;> dsimp [halfPlane] <;> linarith [slab.1,slab.2]
  intro moved
  obtain ⟨downLt,upLt⟩ := moved
  rw [val] at downLt upLt
  by_cases low : 2*z.2 ≤ 1+s*z.1
  · have h := cover false ⟨inSlab,by change -s*z.1+2*z.2 ≤ 1; linarith⟩
    change c*s*z.1+(1-c)*z.2 ≤ -c at h
    nlinarith only [h,downLt]
  · have h := cover true ⟨inSlab,by change s*z.1+ -2*z.2 ≤ -1; linarith⟩
    change s*z.1+(c-1)*z.2 ≤ -1 at h
    nlinarith only [h,(div_lt_iff₀ hc).mp upLt]

private theorem segment_clear {u v : Plane}
    (avoid : ∀ z ∈ segment ℝ u v, z ∈ bendTriangle → z=A ∨ z=B) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, Disjoint (segment ℝ u v) (bendNeighborhood c) := by
  have work (s : ℝ) (sgn : s=1 ∨ s= -1) :
      ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ up : Bool, segment ℝ u v ∩ cell s up ⊆ safe s up c :=
    (eventually_all.mpr (fun up => segment_safe s sgn up avoid)).filter_mono nhdsWithin_le_nhds
  filter_upwards [work 1 (Or.inl rfl),work (-1) (Or.inr rfl),self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with c pos neg hc small
  rw [disjoint_left]
  intro z hz
  have cp : 0<c := hc
  by_cases band : |z.1| ≤ 1
  · obtain ⟨lo,hi⟩ := abs_le.mp band
    rcases le_total z.1 0 with left|right
    · exact slab_safe (Or.inl rfl) cp z (by simpa using And.intro lo left) (fun b h => pos b ⟨hz,h⟩)
    · exact slab_safe (Or.inr rfl) cp z (by constructor <;> linarith) (fun b h => neg b ⟨hz,h⟩)
  · have zero : height z.1 = 0 := max_eq_left (by linarith [lt_of_not_ge band])
    rintro ⟨h,k⟩
    rw [zero,sub_zero] at h k
    rcases le_total z.2 0 with nonpos|nonneg
    · exact (not_lt_of_ge (by nlinarith [mul_nonneg (sub_nonneg.mpr small.le) (neg_nonneg.mpr nonpos)] : z.2 ≤ c*z.2)) h
    · have crossed := (div_lt_iff₀ cp).mp k
      nlinarith [mul_nonneg nonneg (sub_nonneg.mpr small.le)]

/-- Si el triángulo cerrado de la arista quebrada solo encuentra a las
demás aristas en los extremos, existe un enderezamiento que las deja
punto por punto fijas. Se obtiene simultáneamente el margen necesario
para todas las aristas del grafo finito. -/
theorem straighten_empty_triangle {V : Type} [Fintype V] (G : SimpleGraph V) (q : V → Plane)
    (x a b : V) (chart : Plane ≃ᵃ[ℝ] Plane)
    (left : chart (q a) = (-1,0)) (peak : chart (q x) = (0,1)) (right : chart (q b) = (1,0))
    (empty : ∀ u v, G.Adj u v → u ≠ x → v ≠ x →
      segment ℝ (chart (q u)) (chart (q v)) ∩ bendTriangle ⊆ {(-1,0),(1,0)}) :
    ∃ h : Plane ≃ₜ Plane, StraightensBend G q x a b h ∧
      ∀ u v, G.Adj u v → u ≠ x → v ≠ x → EqOn h id (segment ℝ (q u) (q v)) := by
  have each (e : {d : V × V // G.Adj d.1 d.2 ∧ d.1 ≠ x ∧ d.2 ≠ x}) :=
    segment_clear (u := chart (q e.val.1)) (v := chart (q e.val.2))
      (fun z hz h => empty _ _ e.property.1 e.property.2.1 e.property.2.2 ⟨hz,h⟩)
  obtain ⟨c,all,pos⟩ := ((eventually_all.mpr each).and self_mem_nhdsWithin).exists
  exact straighten_in_clear_neighborhood G q x a b chart left peak right pos
    (fun u v edge ux vx => all ⟨(u,v),edge,ux,vx⟩)

end
end PlanarWL.Tutte.Fary
