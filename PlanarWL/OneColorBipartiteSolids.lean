import PlanarWL.OneColorTriangleIncidence

/-! Tablas de incidencia de los tres grafos del lema 17 en la numeración
del artículo. Las adyacencias y la cobertura de todos los triángulos se
comprueban en el núcleo. -/

namespace PlanarWL.Article
open Core

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def cubeIncidence : IncidenceTable .cube .tetrahedron 4 where
  vertex := ![0,3,5,6]
  center := ![1,2,4,7]
  triangle := ![{0,1,2},{0,1,3},{0,2,3},{1,2,3}]
  vertex_inj := by decide
  center_inj := by decide
  disjoint := by decide
  all := by decide
  triangular := by decide
  unique := by decide
  covers := by decide
  internalV := by decide
  internalC := by decide
  adjacency := by decide
  common := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def rhombicDodecahedronIncidence : IncidenceTable .rhombicDodecahedron .octahedron 8 where
  vertex := ![8,9,10,13,12,11]
  center := ![0,1,2,3,4,5,6,7]
  triangle := ![{0,1,2},{0,1,5},{0,2,4},{0,4,5},{1,2,3},{1,3,5},{2,3,4},{3,4,5}]
  vertex_inj := by decide
  center_inj := by decide
  disjoint := by decide
  all := by decide
  triangular := by decide
  unique := by decide
  covers := by decide
  internalV := by decide
  internalC := by decide
  adjacency := by decide
  common := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def rhombicTriacontahedronIncidence : IncidenceTable .rhombicTriacontahedron .icosahedron 20 where
  vertex := ![20,21,22,26,28,23,24,25,29,31,30,27]
  center := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  triangle := ![{0,1,2},{0,5,6},{1,3,7},{5,7,11},{2,4,8},{4,6,10},{3,8,9},{9,10,11},{1,2,8},{0,2,6},{0,1,7},{5,6,10},{3,7,11},{4,8,9},{1,3,8},{2,4,6},{0,5,7},{5,10,11},{3,9,11},{4,9,10}]
  vertex_inj := by decide
  center_inj := by decide
  disjoint := by decide
  all := by decide
  triangular := by decide
  unique := by decide
  covers := by decide
  internalV := by decide
  internalC := by decide
  adjacency := by decide
  common := by decide

namespace CubicSide
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V} (d : CubicSide J)

private theorem recover {s t : Solid} {n : ℕ} (A : IncidenceTable s t n) (e : t.graph ≃g d.aux)
    (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) : Nonempty (s.graph ≃g J) :=
  ⟨(A.iso.symm.trans (triangleIncidenceCongr e)).trans (d.rebuildIncidence pl dense (A.count_common e))⟩

include d in
theorem classification (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) :
    Nonempty (Solid.cube.graph ≃g J) ∨ Nonempty (Solid.rhombicDodecahedron.graph ≃g J) ∨
    Nonempty (Solid.rhombicTriacontahedron.graph ≃g J) := by
  rcases d.auxiliary_solids pl dense with e|e|e
  · exact Or.inl (d.recover cubeIncidence e.some pl dense)
  · exact Or.inr (Or.inl (d.recover rhombicDodecahedronIncidence e.some pl dense))
  · exact Or.inr (Or.inr (d.recover rhombicTriacontahedronIncidence e.some pl dense))

end CubicSide
end PlanarWL.Article
