import PlanarWL.PolyhedralProjection

/-! Formulación de Whitney para el dibujo de un grafo de 3-politopo sin
marcas de subdivisión. Los ciclos del encaje son los bordes de las facetas
de la realización convexa. -/

namespace PlanarWL.Article

open Core Tutte Matrix
open scoped Classical

structure FacetCycle {B : Type} (J : SimpleGraph B) where
  length : ℕ
  size : 3≤length
  corner : ZMod length ↪ B
  step : ∀ i, J.Adj (corner i) (corner (i+1))

instance {B : Type} {J : SimpleGraph B} (f : FacetCycle J) : NeZero f.length := ⟨by have := f.size; omega⟩

/-- Enumeración de las regiones del dibujo y de sus ciclos de esquinas.
Las fórmulas solo comprenden el grafo del politopo y sus dos encajes. -/
structure OriginalFaceMap {B : Type} (J : SimpleGraph B) (X : Matrix B (Fin 3) ℝ) (q : B → ℝ × ℝ) (m : ℕ) where
  face : Fin m → FacetCycle J
  region : Fin m → Set (ℝ × ℝ)
  atVertex : ∀ b, ∃ i, b ∈ Set.range (face i).corner
  complete : ∀ z ∉ drawingTrace J q, ∃ i, connectedComponentIn (drawingTrace J q)ᶜ z=region i
  boundary : ∀ i b, q b ∈ frontier (region i) ↔ b ∈ Set.range (face i).corner
  side : ∀ i, ∃ z ∉ drawingTrace J q, region i=connectedComponentIn (drawingTrace J q)ᶜ z ∧
    region i=connectedComponentIn (boundaryTrace q (face i).corner)ᶜ z
  exposed : ∀ i, ExposedCorners X (Set.range (face i).corner)
  intersections : ∀ i j, i≠j → ∀ a b, a≠b →
    let C := Set.range (face i).corner ∩ Set.range (face j).corner
    a ∈ C → b ∈ C → ∀ v ∈ C, v=a ∨ v=b

/-- La unicidad del encaje de Whitney identifica todos los ciclos faciales
y su incidencia con los de la frontera de un 3-politopo. En un mapa
poliédrico dos caras distintas solo se encuentran en una cara propia común.
Véanse Diestel, teorema 4.3.2, y Erickson, *Tutte's Spring Embedding Theorem*,
apartado sobre mapas poliédricos. -/
def WhitneyOriginalFaces : Prop := ∀ {B : Type} [Fintype B] (J : SimpleGraph B) (X : Matrix B (Fin 3) ℝ),
  (0 : Fin 3 → ℝ) ∈ interior (convexHull ℝ (Set.range X)) →
  (∀ i, ∃ w, ∀ j, j≠i → (X *ᵥ w) j < (X *ᵥ w) i) →
  (∀ i j, i≠j → (J.Adj i j ↔ ∃ w, (X *ᵥ w) i = (X *ᵥ w) j ∧
    ∀ k, k≠i → k≠j → (X *ᵥ w) k < (X *ᵥ w) i)) →
  ∀ q, Drawing J q → ∃ m, Nonempty (OriginalFaceMap J X q m)

/-- El contorno sin subdividir de una faceta es estrictamente convexo
en su plano. Su recta soporte para cada lado se obtiene restringiendo
la forma tridimensional que expone la arista. -/
theorem original_projection {s : Solid} (f : FacetCycle s.graph)
    (facet : ExposedCorners s.vertexMatrix (Set.range f.corner)) :
    ∃ R : Lens.Vec →ₗ[ℝ] FacePlane, StrictConvexRim (fun j => R (s.vertexMatrix (f.corner j))) := by
  obtain ⟨w,on,_⟩ := facet
  have level (j) : dotProduct (s.vertexMatrix (f.corner j)) w=1 := on _ ⟨j,rfl⟩
  have wn : w≠0 := by
    intro h
    have eq := level 0
    simp [h] at eq
  obtain ⟨R,back,projection⟩ := orthogonal_chart w wn
  refine ⟨R,?_⟩
  intro i
  let a := f.corner i
  let b := f.corner (i+1)
  obtain ⟨u,eq,less⟩ := (s.polytopeModel.edges a b (f.step i).ne).mp (f.step i)
  let L : Lens.Vec →ₗ[ℝ] ℝ := {
    toFun x := dotProduct x u
    map_add' _ _ := add_dotProduct _ _ _
    map_smul' _ _ := smul_dotProduct _ _ _ }
  let S := L.comp back
  have value j : S (R (s.vertexMatrix (f.corner j))) =
      dotProduct (s.vertexMatrix (f.corner j)) u-(dotProduct w w)⁻¹*dotProduct w u := by
    change L (back (R _))=_
    rw [projection,level,mul_one,map_sub,map_smul,smul_eq_mul]; rfl
  refine ⟨S,?_,?_⟩
  · dsimp only; rw [value,value]; exact congrArg (·-_) eq
  · intro j one two
    dsimp only; rw [value,value]
    exact sub_lt_sub_right (less _ (f.corner.injective.ne one) (f.corner.injective.ne two)) _

end PlanarWL.Article
