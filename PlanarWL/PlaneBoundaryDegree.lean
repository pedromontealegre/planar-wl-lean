import PlanarWL.PlaneVertexFaces
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Cada cara usa exactamente dos aristas en cada vértice de su frontera.
La cuenta local combina Euler tras borrar el vértice con las dos regiones
que caben a lo largo del interior de una arista. -/

namespace PlanarWL.Tutte.PlaneEuler

open Set Filter PolygonSeparation
open scoped Classical Topology
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

private theorem two_le_border_degree (draw : Drawing G p) {z t : Plane} {v b : V}
    (edge : G.Adj v b)
    (fu : p v ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ z))
    (ft : p v ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ t))
    (ne : connectedComponentIn (drawingTrace G p)ᶜ z ≠ connectedComponentIn (drawingTrace G p)ᶜ t) :
    2 ≤ (borderGraph G p (connectedComponentIn (drawingTrace G p)ᶜ z)).degree v := by
  classical
  let F := drawingTrace G p
  let R := connectedComponentIn Fᶜ z
  let H := borderGraph G p R
  change 2 ≤ H.degree v
  by_contra! few
  have low : (H.neighborFinset v).card ≤ 1 := by rw [H.card_neighborFinset_eq_degree]; omega
  obtain ⟨w,vw,only⟩ : ∃ w, G.Adj v w ∧ ∀ k, H.Adj v k → k=w := by
    by_cases ex : ∃ w, H.Adj v w
    · obtain ⟨w,h⟩ := ex
      exact ⟨w,h.1,fun k hk => Finset.card_le_one.mp low _ ((H.mem_neighborFinset _ _).mpr hk) _ ((H.mem_neighborFinset _ _).mpr h)⟩
    · exact ⟨b,edge,fun k hk => (ex ⟨k,hk⟩).elim⟩
  let line := segment ℝ (p v) (p w)
  let S := {k : V | k≠v}
  let D := drawingTrace (G.induce S) (fun i => p i.1)
  have model : ∀ᶠ y in 𝓝 (p v), y ∈ frontier R ∪ line ↔ y ∈ line := by
    filter_upwards [(Fary.trace_closed _ _).isOpen_compl.mem_nhds (off_vertex_deletion draw v)] with y hy
    change y ∉ D at hy
    refine ⟨fun h => h.elim ?_ id,Or.inr⟩
    intro front
    rcases frontier_cells draw z front with ⟨k,rfl⟩|⟨a,c,ac,on⟩
    · by_cases h : k=v
      · rw [h]; exact left_mem_segment ℝ _ _
      · exact (hy (Or.inl ⟨⟨k,h⟩,rfl⟩)).elim
    · by_cases av : a=v
      · subst a; simpa only [line,←only c ac] using on
      by_cases cv : c=v
      · subst c; change y ∈ segment ℝ (p v) (p w); rw [←only a (H.symm ac),segment_symm]; exact on
      · exact (hy (Or.inr ⟨⟨a,av⟩,⟨c,cv⟩,ac.1,on⟩)).elim
  obtain ⟨N,op,vn,pre⟩ := slit_neighborhood (draw.1.ne vw.ne) model
  obtain ⟨a,ha,ar⟩ := mem_closure_iff.mp fu.1 N op vn
  obtain ⟨c,hc,ct⟩ := mem_closure_iff.mp ft.1 N op vn
  have sub : frontier R ∪ line ⊆ F :=
    union_subset (frontier_subset_trace (Fary.trace_closed G p) z) (fun _ on => Or.inr ⟨_,_,vw,on⟩)
  have side {s y} (yn : y∈N) (inC : y∈connectedComponentIn Fᶜ s) : y∈N \ (frontier R ∪ line) :=
    ⟨yn,fun h => connectedComponentIn_subset _ _ inC (sub h)⟩
  have join := pre.subset_connectedComponentIn (side ha ar)
    (show N \ (frontier R ∪ line) ⊆ (frontier R)ᶜ from fun _ k f => k.2 (Or.inl f)) (side hc ct)
  have openR : IsOpen R := (Fary.trace_closed G p).isOpen_compl.connectedComponentIn
  have region := Fary.component_of_frontier openR isPreconnected_connectedComponentIn
    (show R ⊆ (frontier R)ᶜ from fun _ h f => f.2 (openR.interior_eq.symm ▸ h)) Subset.rfl ar
  rw [region] at join
  exact ne ((connectedComponentIn_eq join).trans (connectedComponentIn_eq ct).symm)

include p in
theorem face_degree (draw : Drawing G p) {rs} (listed : ListsFaces (drawingTrace G p) rs)
    {v : V} (vdegree : 2 ≤ G.degree v)
    (enough : G.degree v ≤ (rs.filter (fun R => p v∈frontier R)).card)
    {R : Set Plane} (rmem : R∈rs) (front : p v∈frontier R) :
    (borderGraph G p R).degree v = 2 := by
  classical
  let I := rs.filter (fun R => p v∈frontier R)
  let N := G.neighborFinset v
  let hit (S : Set Plane) (j : V) := center (p v) (p j) ∈ frontier S
  have degrees (S : Set Plane) : (N.filter (hit S)).card=(borderGraph G p S).degree v := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [N,hit,borderGraph]
  have atLeast (S) (h : S∈I) : 2 ≤ (N.filter (hit S)).card := by
    have many : ({S} : Finset (Set Plane)).card<I.card := by
      rw [Finset.card_singleton]; change G.degree v ≤ I.card at enough; omega
    obtain ⟨T,tm,other⟩ := Finset.exists_mem_not_mem_of_card_lt_card many
    obtain ⟨t,_,rfl⟩ := (listed _).mp (Finset.mem_filter.mp tm).1
    obtain ⟨s,_,rfl⟩ := (listed _).mp (Finset.mem_filter.mp h).1
    obtain ⟨b,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
    rw [degrees]
    exact two_le_border_degree draw e (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp tm).2
      (fun eq => other (Finset.mem_singleton.mpr eq.symm))
  have atMost (j) (hj : j∈N) : (I.filter (fun S => hit S j)).card ≤ 2 := by
    have edge := (G.mem_neighborFinset _ _).mp hj
    have inner := center_inside (p v) (p j)
    have on : center (p v) (p j)∈drawingTrace G p := Or.inr ⟨_,_,edge,openSegment_subset_segment _ _ _ inner⟩
    obtain ⟨a,_,b,_,_,_,options,_⟩ := incident_components_of_flat on (flat_edge draw edge inner)
    let C := connectedComponentIn (drawingTrace G p)ᶜ
    have sub : I.filter (fun S => hit S j) ⊆ {C a,C b} := by
      intro S h
      obtain ⟨si,yes⟩ := Finset.mem_filter.mp h
      obtain ⟨s,_,rfl⟩ := (listed _).mp (Finset.mem_filter.mp si).1
      simpa only [Finset.mem_insert,Finset.mem_singleton] using options s yes
    exact (Finset.card_le_card sub).trans (by have := Finset.card_insert_le (C a) {C b}; simpa using this)
  have total : ∑ S ∈ I, (N.filter (hit S)).card = ∑ j ∈ N, (I.filter (fun S => hit S j)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hit
  have upper := Finset.sum_le_sum (s:=N) atMost
  have ir : R∈I := Finset.mem_filter.mpr ⟨rmem,front⟩
  rw [←degrees]
  refine le_antisymm ?_ (atLeast R ir)
  by_contra! large
  have strict := Finset.sum_lt_sum (s:=I) atLeast ⟨R,ir,large⟩
  rw [total] at strict
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at upper strict
  have nc : N.card=G.degree v := G.card_neighborFinset_eq_degree v
  change G.degree v ≤ I.card at enough
  omega

end
end PlanarWL.Tutte.PlaneEuler
