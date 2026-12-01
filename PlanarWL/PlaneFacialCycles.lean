import PlanarWL.PlaneBoundaryDegree
import PlanarWL.FacialJordanSide
import PlanarWL.TwoTrees

/-! En un dibujo 2-conexo, cada vértice de la frontera de una cara tiene
grado dos en el grafo de su borde. Se numera una componente de ese grafo,
y Jordan y la conexidad de la traza muestran que es el borde entero. -/

namespace PlanarWL.Tutte

open Set Filter PolygonSeparation Article PlaneEuler
open scoped Topology Classical

private theorem drawing_preconnected {V : Type} {G : SimpleGraph V} (conn : G.Connected) (p : V → Plane) :
    IsPreconnected (drawingTrace G p) := by
  let F := drawingTrace G p
  obtain ⟨a⟩ := conn.nonempty
  let T := connectedComponentIn F (p a)
  have site (v : V) : p v∈F := Or.inl ⟨v,rfl⟩
  have reached (v) : p v∈T := by
    obtain ⟨w⟩ := conn.preconnected a v
    have path {i j} (w' : G.Walk i j) : JoinedIn F (p i) (p j) := by
      induction w' with
      | nil => exact JoinedIn.refl (site _)
      | cons e _ ih => exact (JoinedIn.of_segment_subset (fun _ h => Or.inr ⟨_,_,e,h⟩)).trans ih
    obtain ⟨f,h⟩ := path w
    exact (isConnected_range f.continuous).isPreconnected.subset_connectedComponentIn ⟨0,f.source⟩
      (fun _ ⟨t,eq⟩ => eq ▸ h t) ⟨1,f.target⟩
  have all : F⊆T := by
    rintro y (⟨v,rfl⟩|⟨i,j,ij,h⟩)
    · exact reached v
    · rw [show T=connectedComponentIn F (p i) from connectedComponentIn_eq (reached i)]
      exact (convex_segment (p i) (p j)).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) (fun _ k => Or.inr ⟨_,_,ij,k⟩) h
  change IsPreconnected F
  have eq : F=T := Subset.antisymm all (connectedComponentIn_subset _ _)
  rw [eq]; exact isPreconnected_connectedComponentIn

private theorem facial_cycle_of_degrees {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}
    (draw : Drawing G p) (conn : G.Connected) {z : Plane} (off : z ∉ drawingTrace G p)
    (degrees : ∀ x, p x∈frontier (connectedComponentIn (drawingTrace G p)ᶜ z) →
      (borderGraph G p (connectedComponentIn (drawingTrace G p)ᶜ z)).degree x=2) :
    ∃ c : FacetCycle G, frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c.corner := by
  classical
  let F := drawingTrace G p
  let R := connectedComponentIn Fᶜ z
  let H := borderGraph G p R
  obtain ⟨v⟩ := conn.nonempty
  have prop : R ≠ univ := fun h => connectedComponentIn_subset Fᶜ z
    (show p v∈R by rw [h]; trivial) (Or.inl ⟨v,rfl⟩)
  obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr ⟨⟨z,mem_connectedComponentIn off⟩,prop⟩
  have at_end {a b} (h : H.Adj a b) : p a ∈ frontier R :=
    entire_border_edge draw h.1 (center_inside _ _) h.2 (left_mem_segment ℝ _ _)
  obtain ⟨k,hk⟩ : ∃ k, p k∈frontier R := by
    rcases frontier_cells draw z hy with ⟨k,eq⟩|⟨a,b,ab,_⟩
    · exact ⟨k,eq.symm ▸ hy⟩
    · exact ⟨a,at_end ab⟩
  let C := H.connectedComponentMk k
  have home : k∈C.supp := (C.mem_supp_iff k).mpr rfl
  let J := H.induce C.supp
  have two (x : C.supp) : J.degree x=2 := by
    change (H.induce C.supp).degree x=2
    rw [SimpleGraph.degree_induce_of_neighborSet_subset (G:=H) (v:=x) (fun _ h => (C.mem_supp_congr_adj h).mp x.property)]
    by_cases eq : x.1=k
    · exact eq ▸ degrees k hk
    have neighbor {i j : V} (ne : i≠j) (reach : H.Reachable i j) : ∃ l, H.Adj i l := by
      obtain ⟨w⟩ := reach
      cases w with
      | nil => exact (ne rfl).elim
      | cons h _ => exact ⟨_,h⟩
    obtain ⟨_,edge⟩ := neighbor eq (SimpleGraph.ConnectedComponent.eq.mp ((C.mem_supp_iff _).mp x.property))
    exact degrees _ (at_end edge)
  let n := Fintype.card C.supp
  have size : 3≤n := by have lt := J.degree_lt_card_verts ⟨k,home⟩; rw [two] at lt; exact lt
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨e,nb⟩ := cyclic_numbering_of_card J (rfl : Fintype.card C.supp = n) size C.connected_induce_supp two
  let u : ZMod n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have rim (i) : H.Adj (u i) (u (i+1)) := ((nb i (e (i+1))).mpr (Or.inr rfl)).symm
  let c : FacetCycle G := ⟨n,size,u,fun i => (rim i).1⟩
  have ran (x : V) : x∈range u ↔ x∈C.supp := by
    refine ⟨fun ⟨i,eq⟩ => eq ▸ (e i).property,fun h => ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  let P := boundaryTrace p u
  have sub : P⊆frontier R := by
    intro w hw
    obtain ⟨i,inside⟩ := mem_iUnion.mp hw
    exact entire_border_edge draw (rim i).1 (center_inside _ _) (rim i).2 inside
  have contains {a b} (ab : H.Adj a b) (ha : a∈C.supp) : segment ℝ (p a) (p b) ⊆ P := by
    obtain ⟨i,rfl⟩ := (ran a).mpr ha
    let b' : C.supp := ⟨b,(C.mem_supp_congr_adj ab).mp ha⟩
    have adj : J.Adj b' (e i) := ab.symm
    rcases (nb i b').mp adj with prev|next
    · have eq : b=u (i-1) := congrArg Subtype.val prev
      rw [eq,segment_symm]
      simpa only [sub_add_cancel,P,boundaryTrace] using subset_iUnion
        (fun j => segment ℝ (p (u j)) (p (u (j+1)))) (i-1)
    · have eq : b=u (i+1) := congrArg Subtype.val next
      rw [eq]; exact subset_iUnion (fun j => segment ℝ (p (u j)) (p (u (j+1)))) i
  let D := drawingTrace (H.induce C.suppᶜ) (fun i => p i.1)
  have avoid_vertex {v : V} (hv : v∉C.supp) : p v∉P := vertex_off_trace draw c.step (mt (ran v).mp hv)
  have apart : Disjoint D P := by
    apply disjoint_left.mpr
    rintro w (⟨i,rfl⟩|⟨a,b,ab,on⟩)
    · exact avoid_vertex i.property
    · have ab' : H.Adj a.1 b.1 := ab
      have openSeg := (openEdge_in_region draw c.step ab'.1 (mt (ran a.1).mp a.property)).trans
        (connectedComponentIn_subset _ _)
      exact (openSegment_subset_iff_segment_subset (avoid_vertex a.property) (avoid_vertex b.property)).mp openSeg on
  have cover : frontier R⊆P∪D := by
    intro w h
    rcases frontier_cells draw z h with ⟨a,rfl⟩|⟨a,b,ab,on⟩
    · by_cases ha : a∈C.supp
      · obtain ⟨i,rfl⟩ := (ran a).mpr ha
        exact Or.inl (mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩)
      · exact Or.inr (Or.inl ⟨⟨a,ha⟩,rfl⟩)
    · by_cases ha : a∈C.supp
      · exact Or.inl (contains ab ha on)
      · have hb := mt (C.mem_supp_congr_adj (show H.Adj a b from ab)).mpr ha
        exact Or.inr (Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩,ab,on⟩)
  have poly : Drawing (polygonGraph n) (p ∘ u) := by
    apply restrict_drawing u _ draw
    rintro i j ⟨_,h|h⟩
    · exact h ▸ (rim i).1
    · exact h ▸ (rim j).1.symm
  refine ⟨c,frontier_eq_of_cycle_component (Fary.trace_closed G p) (drawing_preconnected conn p) off size (p ∘ u) poly sub ?_⟩
  intro x hx
  have miss : x∉D := fun h => disjoint_left.mp apart h hx
  filter_upwards [(Fary.trace_closed _ _).isOpen_compl.mem_nhds miss] with y hy
  exact ⟨fun h => (cover h).resolve_right hy,fun h => sub h⟩

/-- Cada cara del dibujo de un grafo 2-conexo está delimitada por un ciclo simple. -/
theorem planeFacialCycleTheorem : PlaneFacialCycleTheorem := by
  classical
  intro V _ G p draw size pre del z off
  have conn := G.connected_iff.mpr ⟨pre,Fintype.card_pos_iff.mp (by omega)⟩
  obtain ⟨rs,listed,count⟩ := euler_lists G draw conn
  apply facial_cycle_of_degrees draw conn off
  intro v hv
  obtain ⟨a,b,ab,va,vb⟩ := two_distinct_neighbors size pre (fun j => not_not.mpr (del j)) v
  have deg : 2≤G.degree v := by
    rw [←G.card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨a,(G.mem_neighborFinset _ _).mpr va,b,(G.mem_neighborFinset _ _).mpr vb,ab⟩
  exact face_degree draw listed deg (degree_le_incident draw v ⟨a,va.ne.symm⟩ (del v) listed count)
    ((listed _).mpr ⟨z,off,rfl⟩) hv

/-- Resultado 10 del manuscrito. Euler, ciclos faciales e incidencias
se obtienen en el mismo dibujo rectilíneo del grafo subdividido. -/
theorem planeSubdivisionFaces : PlaneSubdivisionFaces :=
  planeSubdivisionFaces_of_euler_cycles planeEulerFormula planeFacialCycleTheorem

end PlanarWL.Tutte
