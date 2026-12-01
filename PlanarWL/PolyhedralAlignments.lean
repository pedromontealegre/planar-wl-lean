import PlanarWL.PolyhedralRaySupport
import PlanarWL.PolyhedralMirror

/-! Las alineaciones de filas de la sección 7 actúan por isometrías del
espacio completo, permutan las esquinas marcadas y conservan el politopo
original, incluso cuando el dibujo tiene vértices interiores adicionales. -/

namespace PlanarWL.Article

open Core Matrix
open scoped Classical InnerProductSpace

abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

noncomputable def spatialVertex (s : Solid) (i : Fin s.order) : Euclidean3 := euclideanPoint (point (s.coords i))

private theorem spatial_span {V : Type} (p : V → Point3) {s : Solid} (c : Fin s.order ↪ V)
    (corner : ∀ i, p (c i)=point (s.coords i)) (v : Euclidean3) :
    v ∈ CloudSpan (euclideanPoint ∘ p) := by
  let M := s.vertexMatrix
  let α := ∑ i, (point (s.coords i)).1*(point (s.coords i)).1
  let coeff := M *ᵥ (fun j => v j)
  have result : Mᵀ *ᵥ coeff=α • (fun j => v j) := by
    rw [show coeff=M *ᵥ (fun j => v j) from rfl,Matrix.mulVec_mulVec,
      show Mᵀ*M=α • 1 from s.coordinate_tight,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  have component (i j) : euclideanPoint (p (c i)) j=M i j := by
    rw [corner]; fin_cases j <;> rfl
  have identity : ∑ i, coeff i • euclideanPoint (p (c i))=α • v := by
    apply PiLp.ext
    intro j
    have h := congrFun result j
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul] at h
    let pr : Euclidean3 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
    change pr (∑ i, coeff i • euclideanPoint (p (c i)))=pr (α • v)
    simp only [map_sum,map_smul,smul_eq_mul]
    change ∑ i, coeff i * euclideanPoint (p (c i)) j=α*v j
    simp only [component]
    simpa only [mul_comm] using h
  let W := CloudSpan (euclideanPoint ∘ p)
  have member (i) : euclideanPoint (p (c i)) ∈ W := Submodule.subset_span ⟨c i,rfl⟩
  have all : α • v ∈ W := identity ▸ W.sum_mem (fun i _ => W.smul_mem _ (member i))
  exact (Submodule.smul_mem_iff W (show α≠0 from s.coordinate_scale_pos.ne')).mp all

/-- Las esquinas marcadas determinan el politopo preservado por cualquier
isometría espacial que realice una permutación y respete las diagonales. -/
theorem polyhedral_corner_image {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
    (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ) (σ : Equiv.Perm V)
    (g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (diag : ∀ x, profile G x x=profile G (σ x) (σ x))
    (atPoint : ∀ z, g (euclideanPoint (s.cloud G o.corners o.marks double t z))=
      euclideanPoint (s.cloud G o.corners o.marks double t (σ z))) :
    g '' Set.range (spatialVertex s)=Set.range (spatialVertex s) := by
  let p := s.cloud G o.corners o.marks double t
  have mark := polyhedral_marks s k o
  have corners (z) : g (spatialVertex s z)=euclideanPoint (p (σ (o.corners z))) := by
    rw [←atPoint]
    exact congrArg g (congrArg euclideanPoint (o.cloud_corner double t z).symm)
  have stays (i) : ∃ j, o.corners j=σ (o.corners i) := by
    apply (mark.1 _).mp
    have same := diag (o.corners i)
    exact same ▸ (mark.1 _).mpr ⟨i,rfl⟩
  choose perm wherePerm using stays
  have permutes : Function.Injective perm := fun i j h => o.corners.injective (σ.injective
    ((wherePerm i).symm.trans ((congrArg o.corners h).trans (wherePerm j))))
  have effect (i) : g (spatialVertex s i)=spatialVertex s (perm i) := by
    rw [corners,←wherePerm]; exact congrArg euclideanPoint (o.cloud_corner double t _)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨perm i,(effect i).symm⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := ((Finite.injective_iff_bijective).mp permutes).2 j
    exact ⟨_,⟨i,rfl⟩,effect i⟩

/-- Toda permutación que conserva el Gram tiene una realización en las
tres dimensiones ambientales, pues las esquinas generan el espacio. -/
theorem polyhedral_isometry_of_gram {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
    (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ) (σ : Equiv.Perm V)
    (gram : let p := s.cloud G o.corners o.marks double t
      ∀ u v, dot3 (p u) (p v)=dot3 (p (σ u)) (p (σ v))) :
    let p := s.cloud G o.corners o.marks double t
    ∃ g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3, ∀ z, g (euclideanPoint (p z))=euclideanPoint (p (σ z)) := by
  intro p
  obtain ⟨f,moves⟩ := span_isometry_of_gram (euclideanPoint ∘ p) (euclideanPoint ∘ p) σ (by
    intro i j; simpa only [Function.comp_apply,euclideanPoint_inner] using gram i j)
  let W := CloudSpan (euclideanPoint ∘ p)
  let ambient : W ≃ₗᵢ[ℝ] Euclidean3 := LinearIsometryEquiv.ofSurjective W.subtypeₗᵢ
    (fun z => ⟨⟨z,spatial_span p o.corners (o.cloud_corner double t) z⟩,rfl⟩)
  let g := ambient.symm.trans (f.trans ambient)
  have toSpan (z) : ambient.symm (euclideanPoint (p z))=cloudPoint (euclideanPoint ∘ p) z :=
    ambient.injective (ambient.apply_symm_apply _)
  have atPoint (z) : g (euclideanPoint (p z))=euclideanPoint (p (σ z)) := by
    change ambient (f (ambient.symm (euclideanPoint (p z))))=_
    rw [toSpan,moves]; rfl
  exact ⟨g,atPoint⟩

/-- Una alineación de dos puntos de igual etiqueta desde la misma raíz
preserva toda la fila y el politopo. Se obtiene una isometría ortogonal
de las tres dimensiones ambientales. -/
theorem polyhedral_row_alignment {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
    (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume) (double : Bool) (t : ℝ)
    (inject : Function.Injective (s.cloud G o.corners o.marks double t)) {a x y : V}
    (nonzero : s.cloud G o.corners o.marks double t a≠0) (eq : profile G a x=profile G a y) :
    let p := s.cloud G o.corners o.marks double t
    ∃ (σ : Equiv.Perm V) (g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3), σ a=a ∧ σ x=y ∧
      (∀ z, profile G a z=profile G a (σ z)) ∧
      (∀ z, g (euclideanPoint (p z))=euclideanPoint (p (σ z))) ∧
      g '' Set.range (spatialVertex s)=Set.range (spatialVertex s) ∧
      g '' convexHull ℝ (Set.range (spatialVertex s))=convexHull ℝ (Set.range (spatialVertex s)) := by
  intro p
  have mark := polyhedral_marks s k o
  obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
  have coherent := s.cloud_gram o.corners o.marks double t hess o.cornerEdge mark.1 (o.cornerEdge_iff mark)
  obtain ⟨σ,root,pair,column,gram⟩ := row_gram_alignment inject inject coherent nonzero eq
  have row (z) : profile G a z=profile G a (σ z) := by simpa only [root] using profile_reverse (column z)
  obtain ⟨g,atPoint⟩ := polyhedral_isometry_of_gram o double t σ gram
  have range := polyhedral_corner_image o double t σ g (fun z => profile_right_endpoint (row z)) atPoint
  refine ⟨σ,g,root,pair,row,atPoint,range,?_⟩
  change g.toLinearEquiv.toLinearMap '' _=_
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) range

end PlanarWL.Article
