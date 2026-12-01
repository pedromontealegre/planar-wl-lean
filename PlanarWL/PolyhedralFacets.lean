import PlanarWL.SubdivisionDisks
import PlanarWL.PolyhedralContactFaces

/-! Supresión de los caminos paralelos en la sección 6.2. Para cada cara
larga se conserva su propio contorno y se comprueba que sigue delimitando
una región en un dibujo de la subdivisión simple del núcleo. -/

namespace PlanarWL.Article

open Core Tutte Matrix
open scoped Classical
variable {s : Solid}
local notation "Ks" => subdivision s.graph 1
local notation "Kd" => subdivision s.graph 2
local notation "SingleNode" => Fin s.order ⊕ (s.graph.edgeSet × Fin 1)
local notation "DoubleNode" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

private theorem distinct_edges (f : SubdivisionBoundary Kd) (long : 3 ≤ f.length) :
    Function.Injective (fun i => (f.middle i).1) := by
  intro i j same
  have ends := congrArg Subtype.val same
  change (f.middle i).1.val=(f.middle j).1.val at ends
  rw [double_boundary_ends,double_boundary_ends] at ends
  rcases Sym2.eq_iff.mp ends with direct|swap
  · exact f.corner.injective direct.1
  · have step := f.corner.injective swap.2
    have back := f.corner.injective swap.1
    have twice : i+(2 : ZMod f.length)=i+0 := by
      calc
        _ = i+1+1 := by ring
        _ = j+1 := congrArg (·+1) step
        _ = _ := by rw [←back,add_zero]
    have zero : ((2 : ℕ) : ZMod f.length)=0 := add_left_cancel twice
    have val : ((2 : ℕ) : ZMod f.length).val=2 := ZMod.val_natCast_of_lt long
    rw [zero,ZMod.val_zero] at val
    omega

private noncomputable def retainedLane (f : SubdivisionBoundary Kd) (e : s.graph.edgeSet) : Fin 2 :=
  if h : ∃ i, (f.middle i).1=e then (f.middle h.choose).2 else 0

private theorem retain_rim (f : SubdivisionBoundary Kd) (long : 3 ≤ f.length) (i) :
    retainedLane f (f.middle i).1 = (f.middle i).2 := by
  have h : ∃ j, (f.middle j).1=(f.middle i).1 := ⟨i,rfl⟩
  simp only [retainedLane,dif_pos h,(distinct_edges f long) h.choose_spec]

def oneLane (pick : s.graph.edgeSet → Fin 2) : SingleNode ↪ DoubleNode where
  toFun
    | .inl i => .inl i
    | .inr (e,_) => .inr (e,pick e)
  inj' := by
    rintro (i|⟨e,k⟩) (j|⟨w,l⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact Sum.noConfusion h
    · exact Sum.noConfusion h
    · have he : e=w := congrArg (fun u : s.graph.edgeSet × Fin 2 => u.1) (Sum.inr.inj h)
      exact congrArg Sum.inr (Prod.ext he (Subsingleton.elim k l))

private theorem oneLane_edge (pick : s.graph.edgeSet → Fin 2) {x y : SingleNode} (h : (Ks).Adj x y) :
    (Kd).Adj (oneLane pick x) (oneLane pick y) := by
  cases x <;> cases y <;> first | exact h | exact False.elim ((by decide : (1:ℕ)≠0) h.1)

private def simpleContour (f : SubdivisionBoundary Kd) (long : 3 ≤ f.length) : SubdivisionBoundary Ks where
  length := f.length
  two := f.two
  corner := f.corner
  middle := ⟨fun i => ((f.middle i).1,0),fun _ _ h =>
    distinct_edges f long (congrArg (fun u : s.graph.edgeSet × Fin 1 => u.1) h)⟩
  incidences := f.incidences

private theorem same_rim (f : SubdivisionBoundary Kd) (long : 3 ≤ f.length) (j) :
    oneLane (retainedLane f) ((simpleContour f long).rim j)=f.rim j := by
  obtain ⟨⟨b,i⟩,rfl⟩ := (ringFaceSlots f.length).symm.surjective j
  cases b
  · exact (congrArg (oneLane (retainedLane f)) ((simpleContour f long).rim_corner i)).trans (f.rim_corner i).symm
  · calc
      _ = oneLane (retainedLane f) (.inr ((simpleContour f long).middle i)) :=
        congrArg (oneLane (retainedLane f)) ((simpleContour f long).rim_middle i)
      _ = .inr (f.middle i) := congrArg Sum.inr (Prod.ext rfl (retain_rim f long i))
      _ = _ := (f.rim_middle i).symm

/-- Suprimir uno de los dos caminos de cada arista preserva la región
de la cara elegida. Se usa la inclusión de las tres trazas: su contorno,
la subdivisión simple y la subdivisión doble. -/
theorem simple_face_of_double {m : ℕ} {p : DoubleNode → ℝ × ℝ} (draw : Drawing Kd p)
    (map : SubdivisionFaceMap Kd p m) (i : Fin m) (long : 3 ≤ (map.face i).length) :
    ∃ (q : SingleNode → ℝ × ℝ) (f : SubdivisionBoundary Ks) (z : ℝ × ℝ),
      Drawing Ks q ∧ 3 ≤ f.length ∧ (∀ b, f.OnRim (.inl b) ↔ (map.face i).OnRim (.inl b)) ∧
      z ∉ drawingTrace Ks q ∧ map.region i = connectedComponentIn (drawingTrace Ks q)ᶜ z ∧
      map.region i = connectedComponentIn (boundaryTrace q f.rim)ᶜ z := by
  let face := map.face i
  let f := simpleContour face long
  let inc := oneLane (retainedLane face)
  let q := p ∘ inc
  have edge := @oneLane_edge s (retainedLane face)
  have small : drawingTrace Ks q ⊆ drawingTrace Kd p := by
    rintro z (⟨u,rfl⟩|⟨u,v,uv,h⟩)
    · exact Or.inl ⟨inc u,rfl⟩
    · exact Or.inr ⟨inc u,inc v,edge uv,h⟩
  have equal : boundaryTrace q f.rim=boundaryTrace p face.rim := by
    unfold boundaryTrace
    simp only [q,Function.comp_apply,inc,f,same_rim]
    rfl
  have inner : boundaryTrace p face.rim ⊆ drawingTrace Ks q := by
    rw [←equal]
    intro z h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Or.inr ⟨_,_,f.rim_step j,hj⟩
  have n : 3 ≤ face.length*2 := by have := face.two; omega
  obtain ⟨z,out,actual,side⟩ := map.side i n face.rim face.rim_step face.rim_range
  refine ⟨q,f,z,restrict_drawing inc edge draw,long,fun _ => Iff.rfl,fun hit => out (small hit),?_,equal ▸ side⟩
  apply Set.Subset.antisymm
  · rw [actual]; exact connectedComponentIn_mono z (Set.compl_subset_compl.mpr small)
  · rw [side]; exact connectedComponentIn_mono z (Set.compl_subset_compl.mpr inner)

/-- Una forma soporte normalizada toma valor uno en estas esquinas y un
valor estrictamente menor en todos los demás vértices del politopo. -/
def ExposedCorners {B : Type} (X : Matrix B (Fin 3) ℝ) (C : Set B) : Prop :=
  ∃ w, (∀ b ∈ C, (X *ᵥ w) b=1) ∧ ∀ b ∉ C, (X *ᵥ w) b<1

/-- Formulación poliédrica de la unicidad del encaje de Whitney. Las
aristas de un 3-politopo se dibujan como arcos de dos segmentos cada una.
Las caras del dibujo y de la frontera convexa tienen los mismos ciclos de
esquinas. El origen interior permite normalizar el plano soporte a altura
uno. Véanse Diestel, teorema 4.3.2, y Kalai, teorema 19.1.1. -/
def WhitneyPolyhedralFaces : Prop := ∀ {B : Type} [Fintype B] (J : SimpleGraph B) (X : Matrix B (Fin 3) ℝ),
  (0 : Fin 3 → ℝ) ∈ interior (convexHull ℝ (Set.range X)) →
  (∀ i, ∃ w, ∀ j, j≠i → (X *ᵥ w) j < (X *ᵥ w) i) →
  (∀ i j, i≠j → (J.Adj i j ↔ ∃ w, (X *ᵥ w) i = (X *ᵥ w) j ∧
    ∀ k, k≠i → k≠j → (X *ᵥ w) k < (X *ᵥ w) i)) →
  ∀ q, Drawing (subdivision J 1) q → ∀ f : SubdivisionBoundary (subdivision J 1), 3 ≤ f.length →
  ∀ z ∉ drawingTrace (subdivision J 1) q,
    connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z = connectedComponentIn (boundaryTrace q f.rim)ᶜ z →
    ExposedCorners X (Set.range f.corner)

/-- Al aplicar Whitney a la subdivisión simple construida para esta cara,
se obtiene un hiperplano soporte de las coordenadas exactas del núcleo. -/
theorem double_face_exposed (whitney : WhitneyPolyhedralFaces) {m : ℕ} {p : DoubleNode → ℝ × ℝ}
    (draw : Drawing Kd p) (map : SubdivisionFaceMap Kd p m) (i : Fin m) (long : 3 ≤ (map.face i).length) :
    ExposedCorners s.vertexMatrix (Set.range (map.face i).corner) := by
  obtain ⟨q,f,z,drawn,size,corners,off,region,side⟩ := simple_face_of_double draw map i long
  have same : Set.range f.corner = Set.range (map.face i).corner := Set.ext corners
  rw [←same]
  exact whitney s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges
    q drawn f size z off (region.symm.trans side)

/-- Dos regiones distintas del mapa de un 3-politopo tienen a lo sumo dos
esquinas originales comunes. Es la propiedad de intersección de los mapas
poliédricos, que por Whitney vale en cualquier encaje del grafo. Las marcas
de grado dos en las aristas solo parametrizan los arcos del dibujo. -/
def WhitneyFaceIntersections : Prop := ∀ {B : Type} [Fintype B] (J : SimpleGraph B) (X : Matrix B (Fin 3) ℝ),
  (0 : Fin 3 → ℝ) ∈ interior (convexHull ℝ (Set.range X)) →
  (∀ i, ∃ w, ∀ j, j≠i → (X *ᵥ w) j < (X *ᵥ w) i) →
  (∀ i j, i≠j → (J.Adj i j ↔ ∃ w, (X *ᵥ w) i = (X *ᵥ w) j ∧
    ∀ k, k≠i → k≠j → (X *ᵥ w) k < (X *ᵥ w) i)) →
  ∀ q, Drawing (subdivision J 1) q →
    let T := drawingTrace (subdivision J 1) q
    ∀ z ∉ T, ∀ w ∉ T, connectedComponentIn Tᶜ z ≠ connectedComponentIn Tᶜ w →
      ∀ a b : B, a≠b →
      let both := fun i : B => q (.inl i) ∈ frontier (connectedComponentIn Tᶜ z) ∩ frontier (connectedComponentIn Tᶜ w)
      both a → both b → ∀ i, both i → i=a ∨ i=b

end PlanarWL.Article
