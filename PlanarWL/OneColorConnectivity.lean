import PlanarWL.OneEdgeColor
import PlanarWL.KieferReduction
import PlanarWL.PlaneFacialCycles
import PlanarWL.BipartiteMinorEuler

/-! Teorema 9 y cotas de Euler usadas en la demostración del teorema 8. -/

namespace PlanarWL.Article
open scoped Classical
open Tutte

variable {V : Type} [Fintype V] {J : SimpleGraph V}

/-- Todos los vértices tienen el mismo color diagonal al ejecutar 2-WL. -/
def OneVertexColor (J : SimpleGraph V) : Prop :=
  ∀ x y, profile (uncolored J) x x = profile (uncolored J) y y

namespace OneVertexColor

theorem regular (hom : OneVertexColor J) (a b : V) : J.degree a = J.degree b :=
  OneEdgeColor.degree_agrees (hom a b)

/-- La detección de separadores y la existencia de un fragmento mínimo
sin extremos de pares separadores dan el teorema 9 de Kiefer y Neuen. -/
theorem threeConnected (hom : OneVertexColor J) (conn : J.Connected) (dense : ∀ x, 3 ≤ J.degree x) :
    ThreeConnected J := by
  obtain ⟨v⟩ := conn.nonempty
  have size := (dense v).trans_lt (J.degree_lt_card_verts v)
  have cut (a : V) : ¬ CutBlocks.Cut J a := by
    intro bad
    obtain ⟨b,x,hx⟩ := CutBlocks.exists_leaf conn.preconnected ⟨a,bad⟩
    exact CutBlocks.leaf_not_cut hx ((profile_preconnected_delete (hom x a)).not.mpr bad)
  apply threeConnected_of_no_pair size conn.preconnected cut
  intro pairs
  have splits := (hasSeparatingPair_iff J).mp pairs
  obtain ⟨x,hx⟩ := Fragments.exists_two_contacts conn.preconnected (fun a => not_not.mp (cut a))
    (fun x b => by have eq := (DegreeTwo.bivalent_iff_degree J x).mp b; have := dense x; omega) splits
  obtain ⟨a,b,h⟩ := splits
  exact hx.1 ((PairDetection.separator_vertices_stable (uncolored J) (hom a x)).mp ⟨b,h⟩)

/-- La cara más corta proporciona un ciclo. Euler y la suma de longitudes
acotan simultáneamente el grado y la longitud de este ciclo. -/
theorem short_face (hom : OneVertexColor J) (pl : Planar J) (conn : J.Connected)
    (dense : ∀ x, 3 ≤ J.degree x) :
    ∃ (f : SubdivisionBoundary (subdivision J 1)), 3 ≤ f.length ∧
      (∀ x, J.degree x ≤ 5) ∧ f.length ≤ 5 ∧ ((∃ x, 4 ≤ J.degree x) → f.length = 3) := by
  classical
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨p,draw⟩ := pl
  have three := hom.threeConnected conn dense
  have del (a : V) : (J.induce {x | x ≠ a}).Preconnected := by
    have h := three.2 {a} (by simp)
    rwa [show {v : V | v ∉ ({a} : Finset V)} = {v | v ≠ a} by ext; simp] at h
  have size : 3 ≤ Fintype.card V := by have := three.1; omega
  have two := two_distinct_neighbors size conn.preconnected (fun a => not_not.mpr (del a))
  obtain ⟨q,m,_,_,euler,⟨map⟩⟩ := midpoint_face_map planeSubdivisionFaces draw size del two
  have handshake := J.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at handshake
  rw [Finset.sum_congr rfl (fun x _ => hom.regular x v)] at handshake
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id] at handshake
  have ds := dense v
  have pos : 0 < m := by
    by_contra! zero
    have ge := Nat.mul_le_mul_left (Fintype.card V) ds
    omega
  obtain ⟨i,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun i => (map.face i).length)
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  let l := (map.face i).length
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => least j hj)
  rw [map.sum_lengths] at count
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,Fintype.card_prod,mul_one] at count
  have floor : 3 ≤ l := single_subdivision_face_long (map.face i)
  change m * l ≤ _ at count
  have tri := Nat.mul_le_mul_left m floor
  have smallDegree : J.degree v ≤ 5 := by
    by_contra! high
    have ge := Nat.mul_le_mul_left (Fintype.card V) high
    omega
  refine ⟨map.face i,floor,fun x => (hom.regular x v).trans_le smallDegree,?_,?_⟩
  · change l ≤ 5
    by_contra! high
    have ge := Nat.mul_le_mul_left m high
    have deg := Nat.mul_le_mul_left (Fintype.card V) ds
    omega
  · rintro ⟨x,hx⟩
    change l = 3
    by_contra ne
    have length := Nat.mul_le_mul_left m (show 4 ≤ l by omega)
    have deg := Nat.mul_le_mul_left (Fintype.card V) (hx.trans_eq (hom.regular x v))
    omega

end OneVertexColor

namespace OneEdgeColor

/-- Dos colores diagonales distintos dan una bipartición. La cota bipartita
de Euler fuerza que una de las clases tenga grado tres. -/
theorem bicolored_side (one : OneEdgeColor J) (pl : Planar J) (conn : J.Connected)
    (dense : ∀ x, 3 ≤ J.degree x) {a b : V} (ab : J.Adj a b)
    (different : profile (uncolored J) a a ≠ profile (uncolored J) b b) :
    Nonempty (J.Coloring Bool) ∧ (J.degree a = 3 ∨ J.degree b = 3) := by
  classical
  let color (x : V) := decide (profile (uncolored J) x x = profile (uncolored J) a a)
  have proper : J.Coloring Bool := SimpleGraph.Coloring.mk color (by
    intro x y xy
    rcases one.compare ab xy with h|h
    · simp [color,profile_right_endpoint (profile_reverse h),profile_right_endpoint h,different.symm]
    · simp [color,profile_right_endpoint (profile_reverse h),profile_right_endpoint h,different.symm])
  refine ⟨⟨proper⟩,?_⟩
  have size := (dense a).trans_lt (J.degree_lt_card_verts a)
  have bound := BipartiteEuler.planar_edge_bound planeSubdivisionFaces proper pl (by omega)
  by_contra! neither
  have high (x : V) : 4 ≤ J.degree x := by
    have da := dense a
    have db := dense b
    rcases one.endpoint_diagonals conn ab x with h|h <;> have eq := degree_agrees h <;> omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => high x)
  rw [J.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id] at sum
  omega

end OneEdgeColor
end PlanarWL.Article
