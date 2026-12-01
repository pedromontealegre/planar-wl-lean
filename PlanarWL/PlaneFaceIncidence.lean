import PlanarWL.SubdivisionFaceCycles
import PlanarWL.FaryWoodAugmentation

/-! Incidencias de una arista en un dibujo cuyas caras tienen frontera cíclica.
Una carta en el interior de la arista da dos lados. Jordan los distingue,
pues la otra componente del complemento de un ciclo también llega a su borde. -/

namespace PlanarWL.Tutte

open Set Filter Article PolygonSeparation
open scoped Topology Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

private theorem edge_model (draw : Drawing G p) {a b : V} (edge : G.Adj a b)
    {x : Plane} (inside : x ∈ openSegment ℝ (p a) (p b)) :
    ∀ᶠ y in 𝓝 x, y ∈ drawingTrace G p ↔ y ∈ segment ℝ (p a) (p b) := by
  have noV : x ∉ range p := by rintro ⟨v,rfl⟩; exact no_vertex_in_edge draw edge v inside
  have others (uv : V × V) : ∀ᶠ y in 𝓝 x, G.Adj uv.1 uv.2 →
      y ∈ segment ℝ (p uv.1) (p uv.2) → y ∈ segment ℝ (p a) (p b) := by
    obtain ⟨u,v⟩ := uv
    by_cases h : u=a ∧ v=b
    · rcases h with ⟨rfl,rfl⟩; exact Eventually.of_forall (fun _ _ k => k)
    by_cases k : u=b ∧ v=a
    · rcases k with ⟨rfl,rfl⟩; exact Eventually.of_forall (fun _ _ k => by rwa [segment_symm])
    by_cases uv : G.Adj u v
    · have miss : x ∉ segment ℝ (p u) (p v) := fun z =>
        disjoint_left.mp (draw.2.2 u v a b uv edge h k)
          (mem_openSegment_of_ne_left_right (fun eq => noV ⟨_,eq⟩) (fun eq => noV ⟨_,eq⟩) z) inside
      filter_upwards [(closed_segment (p u) (p v)).isOpen_compl.mem_nhds miss] with y hy
      exact fun _ z => (hy z).elim
    · exact Eventually.of_forall (fun _ e _ => (uv e).elim)
  filter_upwards [(finite_range p).isClosed.isOpen_compl.mem_nhds noV,eventually_all.mpr others] with y hy all
  refine ⟨?_,fun h => Or.inr ⟨a,b,edge,h⟩⟩
  rintro (vertex|⟨u,v,uv,h⟩)
  · exact (hy vertex).elim
  · exact all (u,v) uv h

theorem flat_edge (draw : Drawing G p) {a b : V} (edge : G.Adj a b)
    {x : Plane} (inside : x ∈ openSegment ℝ (p a) (p b)) : FlatAt (drawingTrace G p) x := by
  have model := edge_model draw edge inside
  by_cases sep : (p a).1 ≠ (p b).1
  · exact flat_segment inside sep model
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have sep' : (e (p a)).1 ≠ (e (p b)).1 := fun eq => edge.ne (draw.1 (Prod.ext (not_ne_iff.mp sep) eq))
  have inner : e x ∈ openSegment ℝ (e (p a)) (e (p b)) := by
    obtain ⟨l,r,hl,hr,h,rfl⟩ := inside
    exact ⟨l,r,hl,hr,h,by simp⟩
  obtain ⟨chart,on,localE⟩ := flat_segment (F := e.symm ⁻¹' drawingTrace G p) inner sep' (by
    have m := e.symm.continuous.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (e.symm (e x)),
      y ∈ drawingTrace G p ↔ y ∈ segment ℝ (p a) (p b) by simpa using model)
    filter_upwards [m] with z hz
    exact hz.trans (by simpa using (map_segment_iff e (p a) (p b) (e.symm z)).symm))
  refine ⟨e.toHomeomorph.trans chart,on,?_⟩
  simpa using e.continuous.continuousAt.tendsto.eventually localE

omit [Fintype V] in
/-- En un punto de un ciclo, ninguna cara del dibujo ocupa por sí sola
un entorno. La otra componente de Jordan también llega al punto. -/
theorem no_closure_neighborhood (draw : Drawing G p) (c : FacetCycle G)
    {z : Plane} (off : z ∉ drawingTrace G p)
    {x : Plane} (on : x ∈ boundaryTrace p c.corner) :
    closure (connectedComponentIn (drawingTrace G p)ᶜ z) ∉ 𝓝 x := by
  let F := boundaryTrace p c.corner
  have poly : Drawing (polygonGraph c.length) (p ∘ c.corner) := by
    apply restrict_drawing c.corner _ draw
    intro i j h
    rcases h.2 with rfl|rfl
    · exact c.step i
    · exact (c.step j).symm
  obtain ⟨a,ha,b,hb,disj,fa,fb,cover⟩ := polygonJordan_two_components c.size (p ∘ c.corner) poly
  change connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b = Fᶜ at cover
  have sub : F ⊆ drawingTrace G p := by
    intro y h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr ⟨_,_,c.step i,hi⟩
  have zoff : z ∈ Fᶜ := fun h => off (sub h)
  have no {u v : Plane} (h : Disjoint (connectedComponentIn Fᶜ u) (connectedComponentIn Fᶜ v))
      (front : frontier (connectedComponentIn Fᶜ v)=F) :
      closure (connectedComponentIn Fᶜ u) ∉ 𝓝 x := by
    have op : IsOpen (connectedComponentIn Fᶜ v) := (trace_closed (p ∘ c.corner)).isOpen_compl.connectedComponentIn
    have hit : x ∈ closure (connectedComponentIn Fᶜ v) := (show x ∈ frontier (connectedComponentIn Fᶜ v) by rw [front]; exact on).1
    intro nb
    obtain ⟨y,hy,ky⟩ := mem_closure_iff_nhds.mp hit _ nb
    exact disjoint_left.mp (h.closure_left op) hy ky
  intro near
  have big := mem_of_superset near (closure_mono (connectedComponentIn_mono (x := z) (compl_subset_compl.mpr sub)))
  revert big
  rcases (show z ∈ connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b by rw [cover]; exact zoff) with h|h
  · rw [←connectedComponentIn_eq h]; exact no disj fb
  · rw [←connectedComponentIn_eq h]; exact no disj.symm fa

/-- Las dos regiones incidentes en un punto interior de una arista son
distintas cuando las fronteras de las caras son ciclos. -/
theorem two_faces_at_edge (draw : Drawing G p) {a b : V} (edge : G.Adj a b)
    {x : Plane} (inside : x ∈ openSegment ℝ (p a) (p b))
    (facial : ∀ z ∉ drawingTrace G p, ∃ c : FacetCycle G,
      frontier (connectedComponentIn (drawingTrace G p)ᶜ z) = boundaryTrace p c.corner) :
    ∃ u ∉ drawingTrace G p, ∃ v ∉ drawingTrace G p,
      connectedComponentIn (drawingTrace G p)ᶜ u ≠ connectedComponentIn (drawingTrace G p)ᶜ v ∧
      ∀ z, x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ z) ↔
        connectedComponentIn (drawingTrace G p)ᶜ z = connectedComponentIn (drawingTrace G p)ᶜ u ∨
        connectedComponentIn (drawingTrace G p)ᶜ z = connectedComponentIn (drawingTrace G p)ᶜ v := by
  have on : x ∈ drawingTrace G p := Or.inr ⟨a,b,edge,openSegment_subset_segment _ _ _ inside⟩
  obtain ⟨u,hu,v,hv,fu,fv,options,nb⟩ := incident_components_of_flat on (flat_edge draw edge inside)
  refine ⟨u,hu,v,hv,?_,fun z => ⟨options z,?_⟩⟩
  · intro eq
    obtain ⟨c,hc⟩ := facial u hu
    exact no_closure_neighborhood draw c hu (hc ▸ fu) (by simpa [←eq] using nb)
  · rintro (h|h)
    · rwa [h]
    · rwa [h]

end PlanarWL.Tutte
