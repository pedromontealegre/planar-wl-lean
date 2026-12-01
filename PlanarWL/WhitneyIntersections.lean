import PlanarWL.WhitneySubdivision
import Mathlib.Analysis.NormedSpace.Connected

/-! Intersección de las caras en el propio dibujo de la subdivisión simple.
Cada región se reconoce a lo largo de una semiarista de su frontera. Las
facetas de regiones diferentes tienen planos soporte diferentes. -/

namespace PlanarWL.Article

open Set Tutte Polytope PolygonSeparation
open scoped Classical
noncomputable section

/-- Entre dos regiones distintas, la frontera de la primera contiene un
punto interior de una arista. Los vértices forman un conjunto finito que
por sí solo deja conexo el plano. -/
private theorem frontier_meets_open_edge {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Plane)
    {z w : Plane} (hz : z ∉ drawingTrace G p) (hw : w ∉ drawingTrace G p)
    (different : connectedComponentIn (drawingTrace G p)ᶜ z ≠ connectedComponentIn (drawingTrace G p)ᶜ w) :
    ∃ a b, G.Adj a b ∧ ∃ x ∈ openSegment ℝ (p a) (p b),
      x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ z) := by
  let R := connectedComponentIn (drawingTrace G p)ᶜ z
  have closed := Fary.trace_closed G p
  have clear : R ⊆ (range p)ᶜ := fun _ h vertex => connectedComponentIn_subset _ _ h (Or.inl vertex)
  by_contra none
  have border : frontier R ⊆ range p := by
    intro x h
    rcases frontier_subset_trace closed z h with vertex | ⟨a,b,edge,on⟩
    · exact vertex
    · by_contra absent
      exact none ⟨a,b,edge,x,mem_openSegment_of_ne_left_right
        (fun eq => absent ⟨a,eq⟩) (fun eq => absent ⟨b,eq⟩) on,h⟩
  have base : z ∈ R := mem_connectedComponentIn hz
  have eq := Fary.component_of_frontier closed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn clear border base
  have conn := (finite_range p).countable.isConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane,Module.finrank_prod]))
  have all : R = (range p)ᶜ := eq.symm.trans (conn.isPreconnected.connectedComponentIn (clear base))
  have wr : w ∈ R := by rw [all]; exact fun vertex => hw (Or.inl vertex)
  exact different (connectedComponentIn_eq wr)

/-- Si el dibujo tiene dos regiones distintas, cada una es la región que
corresponde a una faceta del politopo. La afirmación incluye la cara exterior. -/
theorem Polytope.Skeleton.region_support {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}
    (P : Skeleton J X) (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) {q : Node J → Plane}
    (draw : Drawing (subdivision J 1) q) {z w : Plane}
    (hz : z ∉ drawingTrace (subdivision J 1) q) (hw : w ∉ drawingTrace (subdivision J 1) q)
    (different : connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z ≠
      connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ w) :
    ∃ (F : Support X) (large : 3 ≤ Fintype.card F.corners),
      connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z = F.drawingRegion P large draw := by
  obtain ⟨u,v,uv,x,inside,hit⟩ := frontier_meets_open_edge _ _ hz hw different
  have half {m : Mark J} {a : B} (adj : (subdivision J 1).Adj (.inr m) (.inl a))
      (on : x ∈ openSegment ℝ (q (.inr m)) (q (.inl a))) :
      ∃ (F : Support X) (large : 3 ≤ Fintype.card F.corners),
        connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z = F.drawingRegion P large draw := by
    obtain ⟨b,ends⟩ := Sym2.mem_iff_exists.mp (show a ∈ m.1.val from adj)
    have ab : J.Adj a b := (show s(a,b) ∈ J.edgeSet from ends ▸ m.1.property)
    have eq : m = edgeMark ab := Prod.ext (Subtype.ext ends) (Subsingleton.elim ..)
    exact P.region_at_halfedge origin draw ab (eq ▸ on) hit
  cases u with
  | inl a =>
    cases v with
    | inl b => exact ((by decide : (1 : ℕ) ≠ 0) uv.1).elim
    | inr m => exact half uv.symm (by rwa [openSegment_symm])
  | inr m =>
    cases v with
    | inl a => exact half uv inside
    | inr n => exact uv.elim

/-- Resultado 14. Si las fronteras de dos regiones distintas comparten
dos esquinas originales, toda esquina común es una de esas dos. -/
theorem whitneyFaceIntersections : WhitneyFaceIntersections := by
  intro B _ J X origin vertices edges q draw T z hz w hw different a b ab both ha hb v hv
  let P : Skeleton J X := ⟨vertices,edges⟩
  obtain ⟨F,sf,atZ⟩ := P.region_support origin draw hz hw different
  obtain ⟨H,sh,atW⟩ := P.region_support origin draw hw hz different.symm
  have distinct : F ≠ H := by
    rintro rfl
    exact different (atZ.trans atW.symm)
  have common {k : B} (h : both k) : k ∈ F.corners ∩ H.corners := by
    apply And.intro
    · apply (F.corner_on_drawingRegion P sf draw k).mp
      rw [←atZ]
      exact h.1
    · apply (H.corner_on_drawingRegion P sh draw k).mp
      rw [←atW]
      exact h.2
  exact F.intersection_corners H P distinct ab (common ha) (common hb) v (common hv)

end
end PlanarWL.Article
