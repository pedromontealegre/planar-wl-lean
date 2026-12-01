import PlanarWL.PolyhedralFacets
import PlanarWL.DoublePositions

/-! Paso de las esquinas de una cara del núcleo a todos sus contactos
seleccionados, incluidos los intermedios de otras aristas. -/

namespace PlanarWL.Article

open Core PolyhedralPins Filter Matrix
open scoped Classical Topology
variable {s : Solid} {V : Type} [Fintype V] {G : Graph V}
local notation "K" => subdivision s.graph 2
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

private theorem midpoint_row (o : Occurrence G K) (u : s.graph.edgeSet × Fin 2)
    {i j : Fin s.order} (ends : u.1.val=s(i,j)) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.midVertex u) =
      (1/2 : ℝ) • (X (o.corners i)+X (o.corners j)) := by
  funext v
  have pin := o.cloud_incidence_midpoint 0 u ends
  fin_cases v <;> simp [coordinateMatrix,pin,s.cornerPoint_at,mul_add]

/-- Si una forma se anula en el haz y es positiva en las otras esquinas
de la cara, también es positiva en cada intermedio exterior de esa cara.
Este paso solo usa la posición inicial del punto medio. -/
theorem positive_on_face_pins (o : Occurrence G K) (f : Tutte.SubdivisionBoundary K)
    (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b)) (L : Lens.Vec →ₗ[ℝ] ℝ)
    (zero : ∀ i ∈ e.val, L (coordinateMatrix (s.cornerPoint o.corners) (o.corners i))=0)
    (strict : ∀ i, f.OnRim (.inl i) → i ∉ e.val → 0 < L (coordinateMatrix (s.cornerPoint o.corners) (o.corners i))) :
    ∀ x : Node, f.OnRim x → x ∉ Set.range (lensRim e ends) →
      0 < L (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.vertex x)) := by
  let X := coordinateMatrix (s.cornerPoint o.corners)
  have nn (i) (on : f.OnRim (.inl i)) : 0 ≤ L (X (o.corners i)) := by
    by_cases h : i ∈ e.val
    · exact (zero i h).ge
    · exact (strict i on h).le
  rintro (i|⟨u,k⟩) hit away
  · have eq : coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.corners i)=X (o.corners i) := by
      funext j
      fin_cases j <;> simp [X,coordinateMatrix,o.cloud_corner,s.cornerPoint_at]
    change 0 < L (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.corners i))
    rw [eq]
    exact strict i hit (mt (lens_corner e ends).mpr away)
  · obtain ⟨j,hj⟩ := hit
    have uv : u.val=s(f.corner j,f.corner (j+1)) := by simpa only [hj] using double_boundary_ends f j
    let i := f.corner j
    let l := f.corner (j+1)
    have onI : f.OnRim (.inl i) := ⟨j,rfl⟩
    have onL : f.OnRim (.inl l) := ⟨j+1,rfl⟩
    have different : u≠e := mt (lens_middle e ends u k).mpr away
    have someOff : i ∉ e.val ∨ l ∉ e.val := by
      by_contra! atBoth
      have ne : i≠l := (show s.graph.Adj i l from (show s(i,l) ∈ s.graph.edgeSet from uv ▸ u.property)).ne
      apply different
      apply Subtype.ext
      obtain ⟨hi,hl⟩ := atBoth
      rw [ends,Sym2.mem_iff] at hi hl
      rw [uv,ends,Sym2.eq_iff]
      change (i=a ∧ l=b) ∨ (i=b ∧ l=a)
      rcases hi with h|h <;> rcases hl with g|g <;> first | exact Or.inl ⟨h,g⟩ | exact Or.inr ⟨h,g⟩ | exact (ne (h.trans g.symm)).elim
    have coord := midpoint_row o (u,k) uv
    change 0 < L (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.midVertex (u,k)))
    rw [coord,map_smul,map_add,smul_eq_mul]
    apply mul_pos (by norm_num)
    rcases someOff with off|off
    · exact add_pos_of_pos_of_nonneg (strict i onI off) (nn l onL)
    · exact add_pos_of_nonneg_of_pos (nn i onI) (strict l onL off)

private theorem radial_endpoints (A B : Lens.Vec) : radialForm A B A=0 ∧ radialForm A B B=0 := by
  constructor <;> simp [radialForm,Lens.middle,Lens.volume,Matrix.det_fin_three] <;> ring

/-- En el determinante de la lente basta comprobar los semiespacios de
las esquinas originales en sus dos caras. Se deducen los signos de todos
los clavos, del promedio real y de la perturbación. -/
theorem double_lens_of_face_corners (o : Occurrence G K) (three : ThreeConnected G.graph)
    (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b)) (f : Fin 2 → Tutte.SubdivisionBoundary K)
    (contacts : ∀ k x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x →
        ∃ z, o.vertex z=x ∧ (f k).OnRim z ∧ z ∉ Set.range (lensRim e ends)) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    let A := X (o.corners a)
    let B := X (o.corners b)
    let L := radialForm A B
    (∀ i, (f 0).OnRim (.inl i) → i ∉ e.val → 0 < L (X (o.corners i))) →
    (∀ i, (f 1).OnRim (.inl i) → i ∉ e.val → L (X (o.corners i)) < 0) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
      AffineIndependent ℝ ![A,B,P (o.midVertex (e,0)),P (o.midVertex (e,1))] := by
  intro X A B L plus minus
  have zero (i) (hit : i ∈ e.val) : L (X (o.corners i))=0 := by
    rw [ends,Sym2.mem_iff] at hit
    rcases hit with rfl|rfl
    · exact (radial_endpoints _ _).1
    · exact (radial_endpoints _ _).2
  apply o.double_lens three (e,0) (e,1) ends ends
  · intro x h
    obtain ⟨z,rfl,on,away⟩ := contacts 0 x h
    exact positive_on_face_pins o (f 0) e ends L zero plus z on away
  · intro x h
    obtain ⟨z,rfl,on,away⟩ := contacts 1 x h
    have pos := positive_on_face_pins o (f 1) e ends (-L) (fun i hi => by change -L (X (o.corners i)) = 0; rw [zero i hi,neg_zero])
      (fun i on off => neg_pos.mpr (minus i on off)) z on away
    exact neg_pos.mp pos

theorem ends_on_rim {l : ℕ} (f : Tutte.SubdivisionBoundary (subdivision s.graph l)) (e : s.graph.edgeSet) {k : Fin l}
    (on : f.OnRim (.inr (e,k))) : ∀ i ∈ e.val, f.OnRim (.inl i) := by
  obtain ⟨j,hj⟩ := on
  have pair := (subdivision_boundary_ends f j).symm.trans (congrArg (fun u : s.graph.edgeSet × Fin l => u.1.val) hj)
  change s(f.corner j,f.corner (j+1))=e.val at pair
  intro i hi
  rw [←pair,Sym2.mem_iff] at hi
  rcases hi with rfl|rfl <;> exact ⟨_,rfl⟩

theorem long_of_outside (o : Occurrence G K) (f : Tutte.SubdivisionBoundary K)
    (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b)) {k : Fin 2}
    (on : f.OnRim (.inr (e,k))) {z : Node} (hit : f.OnRim z) (away : z ∉ Set.range (lensRim e ends)) :
    3 ≤ f.length := by
  have other : ∃ c, f.OnRim (.inl c) ∧ c ∉ e.val := by
    by_contra! all
    have bad := positive_on_face_pins o f e ends 0 (by simp) (fun i h off => (off (all i h)).elim) z hit away
    simp at bad
  obtain ⟨c,hc,off⟩ := other
  let C := Finset.univ.image f.corner
  have member (v) : v ∈ C ↔ f.OnRim (.inl v) := by simp [C,Tutte.SubdivisionBoundary.OnRim,Set.mem_range]
  have ab : a≠b := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)).ne
  have ac : a≠c := fun h => off (h ▸ ends ▸ Sym2.mem_mk_left ..)
  have bc : b≠c := fun h => off (h ▸ ends ▸ Sym2.mem_mk_right ..)
  have subset : {a,b,c} ⊆ C := Finset.insert_subset_iff.mpr
    ⟨(member a).mpr (ends_on_rim f e on a (ends ▸ Sym2.mem_mk_left ..)),Finset.insert_subset_iff.mpr
      ⟨(member b).mpr (ends_on_rim f e on b (ends ▸ Sym2.mem_mk_right ..)),Finset.singleton_subset_iff.mpr ((member _).mpr hc)⟩⟩
  simpa [C,Finset.card_image_of_injective _ f.corner.injective,ab,ac,bc,ZMod.card] using Finset.card_le_card subset

private def heightForm (w : Lens.Vec) : Lens.Vec →ₗ[ℝ] ℝ where
  toFun v := dotProduct v w
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' r v := smul_dotProduct r v w

/-- Sin elegir orientación para la cara, sus contactos quedan todos a
un mismo lado estricto del plano de las dos esquinas y el origen.
Se resta el soporte de la arista al soporte normalizado de la faceta. -/
theorem face_pin_transverse (o : Occurrence G K) (f : Tutte.SubdivisionBoundary K) (e : s.graph.edgeSet)
    {a b : Fin s.order} (ends : e.val=s(a,b)) {k : Fin 2} (on : f.OnRim (.inr (e,k)))
    (facet : ExposedCorners s.vertexMatrix (Set.range f.corner)) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    ∃ L : Lens.Vec →ₗ[ℝ] ℝ, L (X (o.corners a))=0 ∧ L (X (o.corners b))=0 ∧
      ∀ z : Node, f.OnRim z → z ∉ Set.range (lensRim e ends) →
        0 < L (coordinateMatrix (s.cloud G o.corners o.marks false 0) (o.vertex z)) := by
  intro X
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
  obtain ⟨u,eq,lt⟩ := (s.polytopeModel.edges a b edge.ne).mp edge
  obtain ⟨w,level,_⟩ := facet
  let h := (s.vertexMatrix *ᵥ u) a
  let L := h • heightForm w-heightForm u
  have coord (i) : X (o.corners i)=s.vertexMatrix i := by
    funext j
    fin_cases j <;> simp [X,coordinateMatrix,Solid.vertexMatrix,s.cornerPoint_at]
  have height (i) (rim : f.OnRim (.inl i)) : L (X (o.corners i))=h-(s.vertexMatrix *ᵥ u) i := by
    rw [coord]
    change h*((s.vertexMatrix *ᵥ w) i)-(s.vertexMatrix *ᵥ u) i=_
    rw [level i rim,mul_one]
  have zero (i) (hi : i ∈ e.val) : L (X (o.corners i))=0 := by
    rw [height i (ends_on_rim f e on i hi)]
    rw [ends,Sym2.mem_iff] at hi
    rcases hi with rfl|rfl
    · exact sub_self _
    · exact sub_eq_zero.mpr eq
  refine ⟨L,zero a (ends ▸ Sym2.mem_mk_left ..),zero b (ends ▸ Sym2.mem_mk_right ..),
    positive_on_face_pins o f e ends L zero ?_⟩
  intro i rim outside
  rw [height i rim,sub_pos]
  rw [ends,Sym2.mem_iff,not_or] at outside
  exact lt i outside.1 outside.2

/-- Todo intermedio de una aparición doble sale de cualquier familia finita
prescrita de ejes. Las hipótesis geométricas son los teoremas planos y la
unicidad de Whitney. La distribución de los contactos se deduce del grafo. -/
theorem double_pins_avoid_axes {I : Type*} [Finite I] (axes : I → Lens.Vec) (o : Occurrence G K)
    (faces : Tutte.PlaneSubdivisionFaces) (jordan : Tutte.PolygonJordan) (whitney : WhitneyPolyhedralFaces)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (w : s.graph.edgeSet × Fin 2) (i : I),
      coordinateMatrix (s.cloud G o.corners o.marks true t) (o.midVertex w) ∉ Submodule.span ℝ {axes i} := by
  obtain ⟨p,draw⟩ := planar
  have sub : Drawing K (p ∘ o.vertex) := Tutte.restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  obtain ⟨m,map,choose⟩ := double_contact_faces o faces jordan draw three
  apply eventually_all.mpr
  rintro ⟨e,k⟩
  obtain ⟨a,b,ends⟩ : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  obtain ⟨_,side,_,inc,contacts⟩ := choose e a b ends
  let f := map.face (side k)
  have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
  have row := o.outsideBundle_positive (polyhedral_marks s 2 o) size three (e,k)
  obtain ⟨x,hx⟩ : ∃ x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x := by
    by_contra! none
    exact (not_le_of_gt row) (Finset.sum_nonpos fun x _ => none x)
  obtain ⟨z,_,hit,away⟩ := contacts k x hx
  have long := long_of_outside o f e ends (inc k).2 hit away
  obtain ⟨L,la,lb,strict⟩ := face_pin_transverse o f e ends (inc k).2 (double_face_exposed whitney sub map _ long)
  let X := coordinateMatrix (s.cornerPoint o.corners)
  let A := X (o.corners a)
  let B := X (o.corners b)
  have positive := o.average_strict three (e,k) L (fun x hx => by
    obtain ⟨z,rfl,on,off⟩ := contacts k x hx
    exact strict z on off)
  have lm : L (Lens.middle A B)=0 := by simp [Lens.middle,A,B,X,la,lb]
  have nz : Lens.middle A B≠0 := by
    obtain ⟨u,level,_⟩ := double_face_exposed whitney sub map (side k) long
    have norm (v) (hv : v ∈ e.val) : heightForm u (X (o.corners v))=1 := by
      have h := level v (ends_on_rim f e (inc k).2 v hv)
      simpa [heightForm,X,coordinateMatrix,Solid.vertexMatrix,s.cornerPoint_at,Matrix.mulVec] using h
    have one : heightForm u (Lens.middle A B)=1 := by
      rw [Lens.middle,map_smul,map_add,norm a (ends ▸ Sym2.mem_mk_left ..),norm b (ends ▸ Sym2.mem_mk_right ..)]
      norm_num
    intro h
    simp [h] at one
  filter_upwards [shifted_pin_off_axes axes L nz lm positive] with t off i
  rw [o.cloud_double_pin (e,k) ends]
  exact off i

/-- Dos facetas que solo comparten las esquinas de la arista dan signos
opuestos para una misma forma, la diferencia de sus soportes normalizados.
El determinante cúbico se deduce de esa forma por la regla de Cramer. -/
theorem double_lens_of_common_edge (o : Occurrence G K) (three : ThreeConnected G.graph)
    (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b)) (f : Fin 2 → Tutte.SubdivisionBoundary K)
    (on : ∀ k, (f k).OnRim (.inr (e,k)))
    (contacts : ∀ k x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x →
      ∃ z, o.vertex z=x ∧ (f k).OnRim z ∧ z ∉ Set.range (lensRim e ends))
    (facets : ∀ k, ExposedCorners s.vertexMatrix (Set.range (f k).corner))
    (intersection : ∀ i, (f 0).OnRim (.inl i) → (f 1).OnRim (.inl i) → i ∈ e.val) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
      AffineIndependent ℝ ![s.vertexMatrix a,s.vertexMatrix b,P (o.midVertex (e,0)),P (o.midVertex (e,1))] := by
  let X := coordinateMatrix (s.cornerPoint o.corners)
  have coord (i) : X (o.corners i)=s.vertexMatrix i := by
    funext j
    fin_cases j <;> simp [X,coordinateMatrix,Solid.vertexMatrix,s.cornerPoint_at]
  obtain ⟨u,levelU,offU⟩ := facets 0
  obtain ⟨v,levelV,offV⟩ := facets 1
  let L := heightForm u-heightForm v
  have height (i) : L (X (o.corners i))=(s.vertexMatrix *ᵥ u) i-(s.vertexMatrix *ᵥ v) i := by rw [coord]; rfl
  have zero (i) (hi : i ∈ e.val) : L (X (o.corners i))=0 := by
    rw [height,levelU i (ends_on_rim _ e (on 0) i hi),levelV i (ends_on_rim _ e (on 1) i hi),sub_self]
  have plus := positive_on_face_pins o (f 0) e ends L zero (fun i rim outside => by
    rw [height,sub_pos,levelU i rim]
    exact offV i (fun both => outside (intersection i rim both)))
  have minus := positive_on_face_pins o (f 1) e ends (-L) (fun i hi => by change -L (X (o.corners i))=0; rw [zero i hi,neg_zero])
    (fun i rim outside => by
      change 0 < -L (X (o.corners i))
      rw [neg_pos,height,sub_neg,levelV i rim]
      exact offU i (fun both => outside (intersection i both rim)))
  let p₀ := o.contactAverage (e,0)
  let p₁ := o.contactAverage (e,1)
  have one : 0 < L p₀ := o.average_strict three _ L (fun x hx => by
    obtain ⟨z,rfl,hit,away⟩ := contacts 0 x hx
    exact plus z hit away)
  have two : L p₁ < 0 := neg_pos.mp (o.average_strict three (e,1) (-L) (fun x hx => by
    obtain ⟨z,rfl,hit,away⟩ := contacts 1 x hx
    exact minus z hit away))
  let A := s.vertexMatrix a
  let B := s.vertexMatrix b
  let d := B-A
  let m := Lens.middle A B
  have la : L A=0 := by
    change L (s.vertexMatrix a)=0
    rw [← coord a]
    exact zero a (ends ▸ Sym2.mem_mk_left ..)
  have lb : L B=0 := by
    change L (s.vertexMatrix b)=0
    rw [← coord b]
    exact zero b (ends ▸ Sym2.mem_mk_right ..)
  have ld : L d=0 := by simp [d,map_sub,la,lb]
  have lm : L m=0 := by simp [m,Lens.middle,la,lb]
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ e.property)
  obtain ⟨i,_,hi⟩ := s.edge_frame a b edge
  let C := s.vertexMatrix i
  have base : Lens.volume d m C≠0 := by
    have eq : Lens.volume d m C = -Lens.volume A B C := by simp [d,m,Lens.middle,Lens.volume,Matrix.det_fin_three]; ring
    rw [eq,neg_ne_zero]
    intro bad
    apply hi
    apply eval_injective
    exact (s.vertex_det a b i).trans (bad.trans (by simp [eval]))
  let z := p₁-p₀
  have transversal : L z≠0 := (show L z < 0 by rw [show L z=L p₁-L p₀ from map_sub L _ _,sub_neg]; exact two.trans one).ne
  have vcramer : Lens.volume d m C • z =
      Lens.volume z m C • d + Lens.volume d z C • m + Lens.volume d m z • C := by
    funext j
    fin_cases j <;> simp [Lens.volume,Matrix.det_fin_three] <;> ring
  have coefficient : Lens.volume d m z≠0 := by
    intro vanish
    have eq := congrArg L vcramer
    simp only [map_smul,map_add,ld,lm,vanish,smul_eq_mul,mul_zero,zero_mul,add_zero] at eq
    exact mul_ne_zero base transversal eq
  filter_upwards [Lens.independent_lens_of_coefficient (a:=A) (b:=B) (u:=p₀) (v:=p₁) coefficient] with t indep
  have pin (k : Fin 2) : coordinateMatrix (s.cloud G o.corners o.marks true t)
      (o.midVertex (e,k)) = Lens.pin m (o.contactAverage (e,k)) t := by
    have eq := o.cloud_double_pin (e,k) ends t
    change _ = Lens.pin (Lens.middle (X (o.corners a)) (X (o.corners b))) _ _ at eq
    rw [coord,coord] at eq
    exact eq
  dsimp only
  rw [pin,pin]
  exact indep

end PlanarWL.Article
