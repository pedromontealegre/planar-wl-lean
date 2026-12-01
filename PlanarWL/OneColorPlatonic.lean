import PlanarWL.OneColorSolidTables

/-! Lema 12 y caso triangular del lema 14 de Kiefer y Neuen. -/

namespace PlanarWL.Article
open Core FlagMap
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

private theorem triangular_model {s : Solid} {q n : ℕ} (atlas : Atlas s q 3 n)
    (con : J.Connected) (reg : ∀ x, J.degree x = q) (size : 3 ≤ q) (small : q ≤ 5)
    (common : ∀ {a b}, J.Adj a b → Fintype.card (J.commonNeighbors a b) = 2)
    (bound : s.order ≤ Fintype.card V) (one : OneEdgeColor J) : Nonempty (s.graph ≃g J) := by
  obtain ⟨a,b,ab,_⟩ := one
  have pos : 0 < Fintype.card (J.commonNeighbors a b) := by rw [common ab]; decide
  obtain ⟨c,h⟩ := Fintype.card_pos_iff.mp pos
  let f : TriangleFlag J := ⟨a,b,c,ab,h.2,h.1.symm⟩
  exact iso_of_atlas atlas (triangularFlags (cyclicLinks_of_two_triangles size small reg common) f) con bound

/-- Un grafo planar homogéneo de grado cinco y de un color de arista es
un icosaedro. Euler da al menos doce vértices y el transporte desde las
sesenta aristas orientadas del modelo da el isomorfismo. -/
theorem icosahedron_of_degree_five (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    (pl : Planar J) (reg : ∀ x, J.degree x = 5) : Nonempty (Solid.icosahedron.graph ≃g J) := by
  have count {x y : V} (xy : J.Adj x y) : Fintype.card (J.commonNeighbors x y) = 2 :=
    (common_count_four_five one con hom pl xy reg (Or.inr rfl)).resolve_right (fun h => (by decide : (5:ℕ) ≠ 4) h.1)
  have handshake := regular_handshake reg
  have euler := homogeneous_planar_edges hom pl con (fun x => by rw [reg]; decide)
  apply triangular_model icosahedronAtlas con reg (by decide) (by decide) count _ one
  change 12 ≤ Fintype.card V
  omega

/-- Dos triángulos por arista en grado cuatro fuerzan un octaedro. -/
theorem octahedron_of_two_triangles (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    (pl : Planar J) (reg : ∀ x, J.degree x = 4) {a b : V} (ab : J.Adj a b)
    (two : Fintype.card (J.commonNeighbors a b) = 2) : Nonempty (Solid.octahedron.graph ≃g J) := by
  have count {x y : V} (xy : J.Adj x y) := (one.common_count xy ab).trans two
  have handshake := regular_handshake reg
  have euler := homogeneous_planar_edges hom pl con (fun x => by rw [reg]; decide)
  apply triangular_model octahedronAtlas con reg (by decide) (by decide) count _ one
  change 6 ≤ Fintype.card V
  omega

end PlanarWL.Article
