import PlanarWL.Polyhedra
import Mathlib.Data.Real.Irrational

/-! Identificación absoluta de los nueve núcleos sin parches con cualquier
coloración de vértices. El candidato puede tener colores de arcos. -/

namespace PlanarWL

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

def HasMetricArcs (G : Graph V) : Prop :=
  ∃ (p : V → Point3) (a : V), p a ≠ 0 ∧ Function.Injective p ∧
    Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)) ∧
    ∀ i j k l, dot3 (p i) (p j) = dot3 (p k) (p l) → G.edge i j = G.edge k l

/-- Si cada producto escalar determina la etiqueta inicial de arista,
una sola alineación de la nube preserva el grafo completo. -/
theorem orbits_of_metric_arcs (metric : HasMetricArcs G) : LiftsOrbits G H := by
  obtain ⟨p,a,nz,ip,source,arcs⟩ := metric
  intro z w diag
  have eqv := twoEquivalent_of_diagonal diag
  obtain ⟨q,iq,coh⟩ := transport_space_cloud p ip source eqv
  obtain ⟨k,hk⟩ := match_witnesses diag
  obtain ⟨e,_,ez,row,aligned⟩ := row_gram_alignment ip iq coh nz (hk a).2
  obtain ⟨allPairs,colors⟩ := twoEquivalent_iff.mp eqv
  refine ⟨⟨e,fun x => congrArg Atom.source (profile_atom (row x)),?_⟩,ez⟩
  intro x y
  obtain ⟨⟨i,j⟩,pair⟩ := allPairs.surjective (e x,e y)
  have same := colors (i,j)
  rw [pair] at same
  exact (arcs x y i j ((aligned x y).trans (coh same).symm)).trans (congrArg Atom.edge (profile_atom same))

namespace Core

theorem eval_injective : Function.Injective eval := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  change (a : ℝ)+b*Real.sqrt 5 = c+d*Real.sqrt 5 at same
  have bd : b = d := by
    by_contra ne
    have diff : (b:ℝ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    have irr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
    apply (irrational_iff_ne_rational _).mp irr (c-a) (b-d)
    push_cast
    exact (eq_div_iff diff).mpr (by linarith only [same])
  subst d
  exact Prod.ext (by exact_mod_cast add_right_cancel same) rfl

private theorem point_injective : Function.Injective point := by
  intro p q h
  exact Prod.ext (eval_injective (congrArg (fun t : Point3 => t.1) h))
    (Prod.ext (eval_injective (congrArg (fun t : Point3 => t.2.1) h))
      (eval_injective (congrArg (fun t : Point3 => t.2.2) h)))

private def Solid.edgeDot : Solid → Coeff
  | .tetrahedron => (-1, 0)
  | .cube => (1, 0)
  | .octahedron => (0, 0)
  | .icosahedron => (2, 2)
  | .dodecahedron => (0, 4)
  | .cuboctahedron => (4, 0)
  | .icosidodecahedron => (16, 8)
  | .rhombicDodecahedron => (8, 0)
  | .rhombicTriacontahedron => (600, 200)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem Solid.checked_geometry (s : Solid) :
    (∀ i j, s.coords i = s.coords j → i = j) ∧ s.coords 0 ≠ 0 ∧
    (∀ i j, j ∈ s.neighbors i ↔ exactDot (s.coords i) (s.coords j) = s.edgeDot) ∧
    (∀ i, i ∉ s.neighbors i) := by cases s <;> decide

def Solid.graph (s : Solid) : SimpleGraph (Fin s.order) where
  Adj i j := j ∈ s.neighbors i
  symm := by
    intro i j h
    apply (s.checked_geometry.2.2.1 j i).mpr
    apply eval_injective
    have changeOrder (p q : Point3) : dot3 p q = dot3 q p := by unfold dot3; ring
    rw [eval_exactDot,changeOrder,← eval_exactDot,(s.checked_geometry.2.2.1 i j).mp h]
  loopless := s.checked_geometry.2.2.2

theorem Solid.adj_of_exactDot_eq (s : Solid) {i j k l : Fin s.order}
    (eq : exactDot (s.coords i) (s.coords j) = exactDot (s.coords k) (s.coords l)) :
    s.graph.Adj i j ↔ s.graph.Adj k l := by
  change j ∈ s.neighbors i ↔ l ∈ s.neighbors k
  rw [s.checked_geometry.2.2.1,eq,← s.checked_geometry.2.2.1]

def Solid.colored (s : Solid) (color : Fin s.order → ℕ) : Graph (Fin s.order) :=
  ⟨s.graph,color,fun _ _ => 0⟩

theorem Solid.metric_arcs (s : Solid) (color : Fin s.order → ℕ) : HasMetricArcs (s.colored color) := by
  let A := s.colored color
  let p := fun i => point (s.coords i)
  let edge := fun t : StableColor => ((t 0).edge).isSome = true
  have visible (i v : Fin s.order) : edge (profile A i v) ↔ ∃ t ∈ s.neighbors i, t = v := by
    change (A.edge i v).isSome = true ↔ _
    rw [← A.adj_iff_edge]
    exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩
  have nonzero : p 0 ≠ 0 := by
    intro h
    apply s.checked_geometry.2.1
    exact point_injective (h.trans (show (0 : Point3) = point 0 by simp [point,eval]))
  refine ⟨p,0,nonzero,point_injective.comp (fun {_ _} => s.checked_geometry.1 _ _),?_,?_⟩
  · intro i j k l h
    exact s.gram_coherent (Function.Embedding.refl _) edge visible h
  · intro i j k l distance
    have raw := eval_injective (((eval_exactDot _ _).trans distance).trans (eval_exactDot _ _).symm)
    have neighbors : A.graph.Adj i j ↔ A.graph.Adj k l :=
      (s.checked_geometry.2.2.1 i j).trans (raw ▸ (s.checked_geometry.2.2.1 k l).symm)
    change A.edge i j = A.edge k l
    by_cases ij : A.graph.Adj i j
    · simp only [Graph.edge,if_pos ij,if_pos (neighbors.mp ij)]
      rfl
    · simp only [Graph.edge,if_neg ij,if_neg (neighbors.not.mp ij)]

theorem Solid.orbits (s : Solid) (color : Fin s.order → ℕ) (H : Graph W) : LiftsOrbits (s.colored color) H :=
  orbits_of_metric_arcs (s.metric_arcs color)

theorem Solid.identifies (s : Solid) (color : Fin s.order → ℕ) (H : Graph W) :
    TwoEquivalent (s.colored color) H → Nonempty (Iso (s.colored color) H) := (s.orbits color H).identifies

end Core
end PlanarWL
