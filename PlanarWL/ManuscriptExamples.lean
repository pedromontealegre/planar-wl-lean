import PlanarWL.ArticleRelative
import PlanarWL.FaryOccupiedBend

/-! Ejemplos de las notas de trabajo sobre el dibujo de Fáry, la cota
bipartita y el anillo de Tutte. Se incluye la equivalencia entre
isomorfismo e igualdad de histogramas para la entrada planar. -/

namespace PlanarWL.ManuscriptExamples
open scoped Classical
noncomputable section

namespace FaryBend
open Set

private abbrev Plane := ℝ × ℝ
private abbrev a : Plane := (-1,0)
private abbrev b : Plane := (1,0)
private abbrev x : Plane := (0,1)
private abbrev u : Plane := (0,-1)
private abbrev v : Plane := (0,1/2)
private theorem disj : Disjoint (segment ℝ a x ∪ segment ℝ x b) (segment ℝ u v) := by
  rw [disjoint_left]
  rintro z (⟨l,r,hl,hr,sm,eq⟩|⟨l,r,hl,hr,sm,eq⟩) ⟨p,q,hp,hq,ss,f⟩ <;>
    have ex := congrArg Prod.fst eq <;> have ey := congrArg Prod.snd eq <;>
    have fx := congrArg Prod.fst f <;> have fy := congrArg Prod.snd f <;>
    dsimp [a,b,x,u,v] at ex ey fx fy <;> linarith
private theorem meetsBase : (0,0) ∈ segment ℝ a b :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by ext <;> norm_num [a,b]⟩
private theorem meetsCrossing : (0,0) ∈ segment ℝ u v :=
  ⟨1/3,2/3,by norm_num,by norm_num,by norm_num,by ext <;> norm_num [u,v]⟩
/-- Un segmento fijo que atraviesa la cuerda impide enderezar el quiebre. -/
theorem fixed_segment_obstructs_chord (h : Plane ≃ₜ Plane) (ha : h a = a) (hb : h b = b) (fixed : EqOn h id (segment ℝ u v)) :
    h '' (segment ℝ a x ∪ segment ℝ x b) ≠ segment ℝ (h a) (h b) := by
  intro eq
  rw [ha,hb] at eq
  obtain ⟨z,hz,found⟩ := eq.symm ▸ meetsBase
  have same : z=(0,0) := h.injective (found.trans (fixed meetsCrossing).symm)
  exact disjoint_left.mp disj (same ▸ hz) meetsCrossing

end FaryBend

/-- La cota de Euler se alcanza en el camino de tres vértices. -/
theorem bipartite_bound_at_three : Fintype.card (bipartiteNeighbors (fun _ : Fin 1 => (Finset.univ : Finset (Fin 2)))).edgeSet + 4 =
    2 * (2 + 1) := by
  rw [BipartiteEuler.card_edges]
  norm_num

/-- El ciclo de cuatro vértices también alcanza la cota. -/
theorem bipartite_bound_at_four : Fintype.card (bipartiteNeighbors (fun _ : Fin 2 => (Finset.univ : Finset (Fin 2)))).edgeSet + 4 =
    2 * (2 + 2) := by
  rw [BipartiteEuler.card_edges]
  norm_num

namespace TutteQuadrilateral
open Tutte

private abbrev Q := ℝ × ℝ

private def q : ZMod 4 → Q := ![(0,0),(4,0),(3,2),(0,1)]

private noncomputable def support (a b : ℝ) : Q →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

private noncomputable def normals : ZMod 4 → Q →ₗ[ℝ] ℝ :=
  ![support 0 (-1),support 2 1,support (-1) 3,support (-1) 0]

private theorem strictQ : StrictConvexRim q := by
  intro i
  refine ⟨normals i,?_,?_⟩
  · fin_cases i <;> norm_num [normals,q,support,Fin.isValue]
    · change (8:ℝ)=2*3+2; norm_num
    · change (3:ℝ) = -0+3*1; norm_num
    · rfl
  · intro j l r
    fin_cases i <;> fin_cases j <;> norm_num [normals,q,support,Fin.isValue] at * <;> exact r rfl

theorem cycle_drawing : Drawing (polygonGraph 4) q := strictQ.drawing (by decide)

theorem outer_rim : StrictConvexRim (outerCopy (rimCenter q) ∘ q) := strictQ.outer_copy_strict _

theorem positive_weights (i : ZMod 4) : ∃ a b o : ℝ, 0<a ∧ 0<b ∧ 0<o ∧ a+b+o=1 ∧
    a • (q (i-1)-q i)+b • (q (i+1)-q i)+o • (outerCopy (rimCenter q) (q i)-q i)=0 :=
  strictQ.homothetic_weights (by decide) i

end TutteQuadrilateral

/-- Para la fuente planar, el histograma estable caracteriza el isomorfismo. -/
theorem iso_iff_histogram {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (h : Planar G) :
    Nonempty (G ≃g H) ↔ stableHistogram (uncolored G) = stableHistogram (uncolored H) := by
  refine ⟨?_, Article.iso_of_stableHistogram_of_planar G H h⟩
  rintro ⟨f⟩
  let fi : Iso (uncolored G) (uncolored H) := ⟨f.toEquiv, fun _ => rfl, fun x y => by
    classical
    have adj : H.Adj (f.toEquiv x) (f.toEquiv y) ↔ G.Adj x y := f.map_rel_iff
    simp only [Graph.edge, uncolored, adj]⟩
  exact (twoEquivalent_iff_stableHistogram _ _).mp fi.twoEquivalent

end
end PlanarWL.ManuscriptExamples
