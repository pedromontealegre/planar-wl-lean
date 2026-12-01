import PlanarWL.FacialAverages
import PlanarWL.RowIsometry

/-! Una raíz fuera de los ejes del núcleo, sección 6.2. El subespacio
fijo de las alineaciones se describe por productos con las esquinas.
Si tiene dimensión al menos dos, toda la ambigüedad de la fila cabe en
un espejo. Los posibles subespacios dependen solo del núcleo finito. -/

namespace PlanarWL.Article

open Core Matrix Filter Module
open scoped Classical InnerProductSpace Topology
private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def pointEquiv : Point3 ≃ₗ[ℝ] E where
  toFun := euclideanPoint
  invFun v := (v 0,v 1,v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

private noncomputable def cornerSpace {B : Type} (c : B → E) (pairs : Finset (B × B)) : Submodule ℝ E where
  carrier := {w | ∀ ij ∈ pairs, ⟪w,c ij.1⟫_ℝ=⟪w,c ij.2⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy ij hit; simp only [inner_add_left,hx ij hit,hy ij hit]
  smul_mem' := by intro r x hx ij hit; simp only [real_inner_smul_left,hx ij hit]

private noncomputable def possibleAxis (W : Submodule ℝ E) : E :=
  if h : finrank ℝ W ≤ 1 then ((finrank_le_one_iff.mp h).choose : W) else 0

private theorem axis_of_small (W : Submodule ℝ E) (small : finrank ℝ W ≤ 1) {w : E} (member : w ∈ W) :
    w ∈ Submodule.span ℝ {possibleAxis W} := by
  obtain ⟨r,h⟩ := (finrank_le_one_iff.mp small).choose_spec (⟨w,member⟩ : W)
  exact Submodule.mem_span_singleton.mpr ⟨r,by simpa only [possibleAxis,dif_pos small] using congrArg Subtype.val h⟩

private theorem plane_basis (W : Submodule ℝ E) (two : 2 ≤ finrank ℝ W) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 ∈ W ∧ b 1 ∈ W := by
  let S : Set (Fin 3) := {i | i.val < 2}
  let index : S ↪ Fin (finrank ℝ W) := ⟨fun i => ⟨i.val.val,lt_of_lt_of_le i.property two⟩,
    fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun i : Fin (finrank ℝ W) => i.val) eq))⟩
  let w := stdOrthonormalBasis ℝ W
  let v (i : Fin 3) : E := if h : i ∈ S then (w (index ⟨i,h⟩)).val else 0
  have on (i : S) : v i=(w (index i)).val := dif_pos i.property
  have ortho : Orthonormal ℝ (S.restrict v) := by
    have h := (w.orthonormal.comp index index.injective).comp_linearIsometry W.subtypeₗᵢ
    convert h using 1
    funext i
    exact on i
  obtain ⟨b,agree⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have mem (i : Fin 3) (hi : i∈S) : b i∈W := by
    rw [agree i hi,on ⟨i,hi⟩]
    exact (w _).property
  exact ⟨b,mem 0 (by decide),mem 1 (by decide)⟩

private noncomputable def spatialCorner (s : Solid) (i : Fin s.order) := euclideanPoint (point (s.coords i))
private noncomputable def scale (s : Solid) := ∑ j, (point (s.coords j)).1 * (point (s.coords j)).1

private theorem tight_inner (s : Solid) (u v : E) :
    ∑ i, ⟪u,spatialCorner s i⟫_ℝ*⟪v,spatialCorner s i⟫_ℝ = scale s * ⟪u,v⟫_ℝ := by
  let M := s.vertexMatrix
  have atCorner (x : E) (i) : ⟪x,spatialCorner s i⟫_ℝ=(M *ᵥ (fun j => x j)) i := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [M,Solid.vertexMatrix,coordinateMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,spatialCorner,euclideanPoint]
  simp only [atCorner]
  change dotProduct (M *ᵥ _) (M *ᵥ _) = _
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,show Mᵀ*M=scale s • 1 from s.coordinate_tight,
    ←Matrix.dotProduct_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  congr 1
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [dotProduct,Fin.sum_univ_three,mul_comm]

private noncomputable def coreAxes (s : Solid) (S : Finset (Fin s.order × Fin s.order)) : E :=
  possibleAxis (cornerSpace (spatialCorner s) S)

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}

/-- Direcciones cuyos productos escalares son constantes en cada color de
la fila. Dos direcciones independientes dejan a lo sumo un espejo. -/
noncomputable def rowFixedSpace (G : Graph V) (p : V → Point3) (a : V) : Submodule ℝ E where
  carrier := {u | ∀ x y, profile G x a=profile G y a →
    ⟪u,euclideanPoint (p x)⟫_ℝ=⟪u,euclideanPoint (p y)⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv x y h; simp only [inner_add_left,hu x y h,hv x y h]
  smul_mem' := by intro r u hu x y h; simp only [real_inner_smul_left,hu x y h]

private theorem mirror_of_fixed_plane {p : V → Point3} (a : V) (nz : p a≠0)
    (coherent : Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)))
    (dim : 2≤finrank ℝ (rowFixedSpace G p a)) : MirrorPatch G p := by
  obtain ⟨b,b₀,b₁⟩ := plane_basis _ dim
  let f := (pointEquiv.trans b.repr.toLinearEquiv).trans pointEquiv.symm
  have repr (x) : euclideanPoint (f x)=b.repr (euclideanPoint x) := pointEquiv.apply_symm_apply _
  have orth (x y) : dot3 (f x) (f y)=dot3 x y := by
    rw [←euclideanPoint_inner,←euclideanPoint_inner,repr,repr,b.repr.inner_map_map]
  refine ⟨a,f,nz,orth,?_⟩
  intro x y color
  have one : (f (p x)).1 = (f (p y)).1 := by
    change b.repr (euclideanPoint (p x)) 0=b.repr (euclideanPoint (p y)) 0
    simpa only [b.repr_apply_apply] using b₀ x y color
  have two : (f (p x)).2.1 = (f (p y)).2.1 := by
    change b.repr (euclideanPoint (p x)) 1=b.repr (euclideanPoint (p y)) 1
    simpa only [b.repr_apply_apply] using b₁ x y color
  have norms : dot3 (f (p x)) (f (p x))=dot3 (f (p y)) (f (p y)) := by
    rw [orth,orth]
    exact coherent (profile_right_endpoint (profile_reverse color))
  unfold dot3 at norms
  rw [one,two] at norms
  have sq : (f (p x)).2.2^2=(f (p y)).2.2^2 := by linarith only [norms]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with same|neg
  · exact Or.inl (Prod.ext one (Prod.ext two same))
  · exact Or.inr (Prod.ext one (Prod.ext two neg))

/-- En ausencia de una raíz especular, toda dirección que la fila fija
es múltiplo de su raíz no nula. -/
theorem fixed_direction_on_root_axis {p : V → Point3} (a : V) (nz : p a≠0)
    (coherent : Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)))
    (noMirror : ¬MirrorPatch G p) {v : E} (fixed : v∈rowFixedSpace G p a) :
    ∃ r : ℝ, r • euclideanPoint (p a)=v := by
  let W := rowFixedSpace G p a
  have root : euclideanPoint (p a)∈W := by
    intro x y same
    simpa only [euclideanPoint_inner] using coherent (profile_reverse same)
  let u : W := ⟨euclideanPoint (p a),root⟩
  have nonzero : u≠0 := by
    intro zero
    apply nz
    exact pointEquiv.injective ((congrArg Subtype.val zero).trans pointEquiv.map_zero.symm)
  have positive : 0<finrank ℝ W := by
    letI : Nontrivial W := ⟨⟨u,0,nonzero⟩⟩
    exact finrank_pos
  have upper : ¬2≤finrank ℝ W := fun dim => noMirror (mirror_of_fixed_plane a nz coherent dim)
  have dim : finrank ℝ W=1 := by omega
  obtain ⟨r,eq⟩ := (finrank_eq_one_iff_of_nonzero' u nonzero).mp dim (⟨v,fixed⟩ : W)
  exact ⟨r,congrArg Subtype.val eq⟩

/-- En cualquier nube inyectiva con las esquinas marcadas y el Gram del
artículo, el estabilizador de una raíz fuera de las rectas excepcionales
fija dos coordenadas ortogonales. Las filas tienen fibras especulares. -/
private theorem mirror_off_core_axes {p : V → Point3} (inject : Function.Injective p)
    (coherent : Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)))
    (corners : Fin s.order ↪ V) (positions : ∀ i, p (corners i)=point (s.coords i))
    (mark : StableColor → Prop) (marked : ∀ x, mark (profile G x x) ↔ x ∈ Set.range corners)
    (a : V) (off : ∀ S, euclideanPoint (p a) ∉ Submodule.span ℝ {coreAxes s S}) : MirrorPatch G p := by
  let P (x) := euclideanPoint (p x)
  let C := spatialCorner s
  let S := Finset.univ.filter (fun ij : Fin s.order × Fin s.order => ⟪P a,C ij.1⟫_ℝ=⟪P a,C ij.2⟫_ℝ)
  let W := cornerSpace C S
  have subset (ij) : ij ∈ S ↔ ⟪P a,C ij.1⟫_ℝ=⟪P a,C ij.2⟫_ℝ := by simp [S]
  have dim : 2 ≤ finrank ℝ W := by
    by_contra! low
    exact off S (axis_of_small W (by omega) (fun ij h => (subset ij).mp h))
  have nz : p a ≠ 0 := by
    intro zero
    apply off ∅
    change pointEquiv (p a) ∈ _
    rw [zero,map_zero]
    exact Submodule.zero_mem _
  apply mirror_of_fixed_plane a nz coherent (dim.trans (Submodule.finrank_mono ?_))
  intro v hv x y color
  obtain ⟨k,ka,kx,row,gram⟩ := row_gram_alignment inject inject coherent nz (profile_reverse color)
  have interior (i j) : ⟪P i,P j⟫_ℝ=⟪P (k i),P (k j)⟫_ℝ := by simpa only [P,euclideanPoint_inner] using gram i j
  have whereCorner (i) : ∃ j, corners j=k (corners i) := by
    apply (marked _).mp
    have diagonal := profile_right_endpoint (profile_reverse (row (corners i)))
    exact diagonal ▸ (marked _).mpr ⟨i,rfl⟩
  let image (i : Fin s.order) := (whereCorner i).choose
  have atImage (i) : corners (image i)=k (corners i) := (whereCorner i).choose_spec
  have inj : Function.Injective image := fun i j h => corners.injective (k.injective
    ((atImage i).symm.trans ((congrArg corners h).trans (atImage j))))
  let e := Equiv.ofBijective image ((Finite.injective_iff_bijective).mp inj)
  have ci (i) : P (corners i)=C i := congrArg euclideanPoint (positions i)
  have moves (i) : C (e i)=P (k (corners i)) := (ci (e i)).symm.trans (congrArg P (atImage i))
  have matchCorner (i) : ⟪v,C i⟫_ℝ=⟪v,C (e i)⟫_ℝ := by
    apply hv (i,e i)
    apply (subset _).mpr
    simpa only [ka,ci,←moves] using interior a (corners i)
  apply mul_left_cancel₀ (show scale s≠0 from s.coordinate_scale_pos.ne')
  change scale s * ⟪v,P x⟫_ℝ=scale s * ⟪v,P y⟫_ℝ
  rw [←tight_inner,←tight_inner]
  exact Fintype.sum_equiv e _ _ fun i => by
    change ⟪v,C i⟫_ℝ*⟪P x,C i⟫_ℝ=⟪v,C (e i)⟫_ℝ*⟪P y,C (e i)⟫_ℝ
    rw [matchCorner]
    congr 1
    simpa only [kx,ci,←moves] using interior x (corners i)

/-- En las apariciones dobles, para todo parámetro suficientemente pequeño
que separe la nube, uno de los intermedios sirve como raíz especular. -/
theorem double_mirror_eventually (o : Occurrence G (subdivision s.graph 2)) (faces : Tutte.PlaneSubdivisionFaces)
    (jordan : Tutte.PolygonJordan) (whitney : WhitneyPolyhedralFaces) (izm : Core.IzmestievPolarVolume)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let p := s.cloud G o.corners o.marks true t
      Function.Injective p → MirrorPatch G p := by
  let axes := fun (S : Finset (Fin s.order × Fin s.order)) (j : Fin 3) => coreAxes s S j
  have near := double_pins_avoid_axes axes o faces jordan whitney planar three
  have mark := polyhedral_marks s 2 o
  obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
  obtain ⟨b,adj⟩ : (s.neighbors 0).Nonempty := by cases s <;> decide
  let w : s.graph.edgeSet × Fin 2 := (⟨s(0,b),adj⟩,0)
  filter_upwards [near] with t outside
  dsimp only
  intro inject
  apply mirror_off_core_axes inject (s.cloud_gram o.corners o.marks true t hess o.cornerEdge mark.1 (o.cornerEdge_iff mark))
    o.corners (o.cloud_corner true t) o.marks.corner mark.1 (o.midVertex w)
  intro S inside
  obtain ⟨r,place⟩ := Submodule.mem_span_singleton.mp inside
  exact outside w S (Submodule.mem_span_singleton.mpr ⟨r,funext fun j => congrArg (fun v : E => v j) place⟩)

end PlanarWL.Article
