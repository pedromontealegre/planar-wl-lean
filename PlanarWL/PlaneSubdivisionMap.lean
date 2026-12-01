import PlanarWL.PlaneFaceIncidence

/-! Las caras del mapa de incidencia del manuscrito. Se numeran las componentes
del complemento del dibujo y se suprimen las marcas de grado dos de sus bordes. -/

namespace PlanarWL.Tutte

open Set Article PolygonSeparation
open scoped Classical

/-- Una cara es una componente del complemento, incluida la no acotada. -/
def DrawingFace {V : Type} (G : SimpleGraph V) (p : V → Plane) :=
  {R : Set Plane // ∃ z ∉ drawingTrace G p, R = connectedComponentIn (drawingTrace G p)ᶜ z}

/-- Fórmula clásica de Euler para un grafo plano conexo con al menos un vértice. -/
def PlaneEulerFormula : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Plane),
  Drawing G p → G.Connected → ∃ m, m + Fintype.card V = Fintype.card G.edgeSet + 2 ∧
    Nonempty (Fin m ≃ DrawingFace G p)

/-- Teorema clásico del borde de una cara en un grafo plano 2-conexo.
Solo especifica la frontera geométrica de la componente que contiene a z. -/
def PlaneFacialCycleTheorem : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Plane),
  Drawing G p → 3 ≤ Fintype.card V → G.Preconnected →
  (∀ v, (G.induce {x | x ≠ v}).Preconnected) →
  ∀ z ∉ drawingTrace G p, ∃ c : FacetCycle G,
    frontier (connectedComponentIn (drawingTrace G p)ᶜ z) = boundaryTrace p c.corner

private theorem mark_on_trace {B E : Type} {K : SimpleGraph (B ⊕ E)} (P : SubdivisionParts K)
    {p : B ⊕ E → Plane} (draw : Drawing K p) (c : FacetCycle K)
    {e : E} {v : B ⊕ E} (edge : K.Adj (.inr e) v) {x}
    (inside : x ∈ openSegment ℝ (p (.inr e)) (p v)) :
    x ∈ boundaryTrace p c.corner ↔ Sum.inr e ∈ range c.corner := by
  refine ⟨?_,fun h => P.incident_segment c p h edge (openSegment_subset_segment _ _ _ inside)⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  by_contra absent
  have miss (j) : p (c.corner j) ≠ x := fun eq => no_vertex_in_edge draw edge _ (eq.symm ▸ inside)
  exact disjoint_left.mp (draw.2.2 _ _ _ _ edge (c.step i) (fun k => absent ⟨i,k.1.symm⟩)
    (fun k => absent ⟨i+1,k.1.symm⟩)) inside (mem_openSegment_of_ne_left_right (miss _) (miss _) hi)

/-- Ciclos alternantes, dos caras distintas por marca, lados geométricos y
fórmula de Euler para el multigrafo antes de subdividir sus aristas. -/
theorem planeSubdivisionFaces_of_euler_cycles (euler : PlaneEulerFormula) (cycles : PlaneFacialCycleTheorem) :
    PlaneSubdivisionFaces := by
  classical
  intro B E _ _ K p draw corners marks ends size del
  let P : SubdivisionParts K := ⟨corners,marks,ends⟩
  have conn : K.Preconnected := (SimpleGraph.induceUnivIso K).preconnected_iff.mp (by
    have h := del ∅ (by simp)
    rwa [show {v : B ⊕ E | v ∉ (∅ : Finset (B ⊕ E))} = univ by ext; simp] at h)
  have nonempty := Fintype.card_pos_iff.mp (show 0<Fintype.card (B ⊕ E) by omega)
  obtain ⟨m,count,⟨num⟩⟩ := euler K p draw (K.connected_iff.mpr ⟨conn,nonempty⟩)
  rw [Fintype.card_sum,P.card_edges] at count
  have facial := cycles K p draw size conn (fun v => by
    have h := del {v} (by simp)
    rwa [show {x : B ⊕ E | x ∉ ({v} : Finset (B ⊕ E))} = {x | x ≠ v} by ext; simp] at h)
  let region (i : Fin m) := (num i).val
  have ri : Function.Injective region := Subtype.val_injective.comp num.injective
  choose z off atZ using fun i : Fin m => (num i).property
  choose c border using fun i => facial (z i) (off i)
  choose f same using fun i => P.boundary_of_cycle (c i)
  have allFaces (x) (hx : x ∉ drawingTrace K p) : ∃ i, connectedComponentIn (drawingTrace K p)ᶜ x = region i := by
    let R : DrawingFace K p := ⟨_,x,hx,rfl⟩
    exact ⟨num.symm R,(congrArg Subtype.val (num.apply_symm_apply R)).symm⟩
  have front (i) : frontier (region i)=boundaryTrace p (c i).corner := by
    rw [show region i = _ from atZ i,border]
  refine ⟨m,by omega,⟨⟨f,region,ri,?_,allFaces,?_,?_⟩⟩⟩
  · intro e
    obtain ⟨a,b,_,h⟩ := ends e
    have edge := (h a).mpr (Or.inl rfl)
    let x := (1/2 : ℝ) • p (.inr e) + (1/2 : ℝ) • p (.inl a)
    have inside : x ∈ openSegment ℝ (p (.inr e)) (p (.inl a)) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    obtain ⟨u,hu,v,hv,ne,opts⟩ := two_faces_at_edge draw edge inside facial
    obtain ⟨i,hi⟩ := allFaces u hu
    obtain ⟨j,hj⟩ := allFaces v hv
    have ij : i ≠ j := fun eq => ne (hi.trans (eq ▸ hj.symm))
    have hit (k) : (f k).OnRim (.inr e) ↔ k=i ∨ k=j := by
      rw [same,←mark_on_trace P draw (c k) edge inside,←front]
      rw [show region k = _ from atZ k,opts,←atZ,hi,hj]
      exact or_congr ri.eq_iff ri.eq_iff
    have pair : (Finset.univ.filter fun k => (f k).OnRim (.inr e)) = {i,j} := by ext k; simp [hit]
    simp [pair,ij]
  · intro i x
    rw [front,same]
    refine ⟨fun h => by_contra fun offCycle => vertex_off_trace draw (c i).step offCycle h,?_⟩
    rintro ⟨j,rfl⟩
    exact mem_iUnion.mpr ⟨j,left_mem_segment ℝ _ _⟩
  · intro i l _ size' u edges vertices
    let d : FacetCycle K := ⟨l,size',u,edges⟩
    have eq := P.trace_eq (c i) d p (fun e => ((same i _).symm.trans (vertices _).symm))
    refine ⟨z i,off i,atZ i,?_⟩
    rw [show region i = _ from atZ i]
    exact (Fary.Wood.chosen_region_of_cycle edges (off i) ((border i).trans eq)).1

end PlanarWL.Tutte
