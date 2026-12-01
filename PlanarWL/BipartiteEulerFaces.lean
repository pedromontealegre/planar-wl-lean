import PlanarWL.KieferNeuenFace
import Mathlib.Combinatorics.SimpleGraph.Coloring

/-! Conteo de incidencias de Euler en un dibujo 2-conexo. Los puntos medios
marcan las aristas originales. En una cara de un grafo bipartito simple
hay por lo menos cuatro de estas marcas. -/

namespace PlanarWL

open Tutte Article
open scoped Classical

/-- Cada marca de arista pertenece a dos caras y cada posición de un
contorno corresponde a una marca distinta. -/
theorem Tutte.SubdivisionFaceMap.sum_lengths {B E : Type} [Fintype E]
    {K : SimpleGraph (B ⊕ E)} {p : B ⊕ E → ℝ × ℝ} {m : ℕ}
    (d : SubdivisionFaceMap K p m) :
    ∑ f, (d.face f).length = 2 * Fintype.card E := by
  classical
  let hit (f : Fin m) (e : E) : ℕ := if (d.face f).OnRim (.inr e) then 1 else 0
  have by_edge (e : E) : ∑ f, hit f e = 2 := by
    simpa [hit,Finset.sum_boole] using d.twice e
  have by_face (f : Fin m) : ∑ e, hit f e = (d.face f).length := by
    letI : NeZero (d.face f).length := ⟨by have := (d.face f).two; omega⟩
    have rim : (Finset.univ.filter fun e => (d.face f).OnRim (.inr e)) = Finset.univ.map (d.face f).middle := by
      ext e
      simp [SubdivisionBoundary.OnRim]
    simp only [hit,Finset.sum_boole,rim,Finset.card_map,Finset.card_univ,ZMod.card,Nat.cast_id]
  simp_rw [← by_face]
  rw [Finset.sum_comm]
  simp [by_edge,Nat.mul_comm]

namespace BipartiteEuler

/-- En un grafo simple el contorno tiene al menos tres aristas. Una
coloración propia con dos colores excluye también el contorno triangular. -/
theorem four_le_face {V : Type} {G : SimpleGraph V} (c : G.Coloring Bool)
    (f : SubdivisionBoundary (subdivision G 1)) : 4 ≤ f.length := by
  by_contra! short
  have three := single_subdivision_face_long f
  have size : f.length = 3 := by omega
  let color (i : ZMod f.length) := c (f.corner i)
  have step (i : ZMod f.length) : color i ≠ color (i+1) := by
    apply c.valid
    exact (show s(f.corner i,f.corner (i+1)) ∈ G.edgeSet from boundary_edge_of_subdivision f i ▸ (f.middle i).1.property)
  have wrap : (2 : ZMod f.length)+1 = 0 := by
    calc
      (2 : ZMod f.length)+1 = ((3:ℕ) : ZMod f.length) := by norm_num
      _ = 0 := size ▸ ZMod.natCast_self 3
  have ab := step 0
  have bc := step 1
  have ca := step 2
  rw [zero_add] at ab
  rw [one_add_one_eq_two] at bc
  rw [wrap] at ca
  cases a : color 0 <;> cases b : color 1 <;> cases d : color 2 <;> simp_all

/-- Fórmula de Euler y conteo de incidencias para el caso 2-conexo. -/
theorem of_two_connected (faces : PlaneSubdivisionFaces) {V : Type} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring Bool) (planar : Planar G)
    (size : 3 ≤ Fintype.card V) (conn : G.Preconnected)
    (del : ∀ a : V, (G.induce {v | v ≠ a}).Preconnected) :
    Fintype.card G.edgeSet + 4 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨p,draw⟩ := planar
  have two := two_distinct_neighbors size conn (fun a => not_not.mpr (del a))
  obtain ⟨q,m,_,_,euler,⟨d⟩⟩ := midpoint_face_map faces draw size del two
  have count := Finset.sum_le_sum (s := Finset.univ) (fun f _ => four_le_face c (d.face f))
  rw [d.sum_lengths] at count
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_prod,mul_one,Nat.cast_id] at count
  omega

end BipartiteEuler
end PlanarWL
