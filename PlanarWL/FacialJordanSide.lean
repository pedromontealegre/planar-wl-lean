import PlanarWL.PlaneFaceIncidence

/-! Una componente cíclica aislada del borde de una cara es todo su borde.
Las cartas de Jordan dejan el dibujo localmente del lado opuesto a la cara.
La conexidad del dibujo propaga esta conclusión a toda su traza. -/

namespace PlanarWL.Tutte.PolygonSeparation

open Set Filter
open scoped Topology

theorem frontier_eq_of_cycle_component {F : Set Plane} (closed : IsClosed F) (pre : IsPreconnected F)
    {z : Plane} (off : z ∉ F) {n : ℕ} [NeZero n] (size : 3 ≤ n)
    (u : ZMod n → Plane) (poly : Drawing (polygonGraph n) u)
    (sub : boundaryTrace u id ⊆ frontier (connectedComponentIn Fᶜ z))
    (model : ∀ x ∈ boundaryTrace u id, ∀ᶠ y in 𝓝 x,
      y ∈ frontier (connectedComponentIn Fᶜ z) ↔ y ∈ boundaryTrace u id) :
    frontier (connectedComponentIn Fᶜ z) = boundaryTrace u id := by
  let R := connectedComponentIn Fᶜ z
  let C := boundaryTrace u id
  let S := connectedComponentIn Cᶜ z
  have cf : C ⊆ F := sub.trans (frontier_subset_trace closed z)
  have zo : z ∈ Cᶜ := fun h => off (cf h)
  have rsub : R ⊆ S := connectedComponentIn_mono z (compl_subset_compl.mpr cf)
  have openR : IsOpen R := closed.isOpen_compl.connectedComponentIn
  have zr : z ∈ R := mem_connectedComponentIn off
  have sides := polygonJordan_two_components size u poly
  obtain ⟨a,ha,b,hb,dis,fa,fb,cover⟩ := sides
  have other : ∃ o ∉ C, Disjoint S (connectedComponentIn Cᶜ o) ∧ frontier S=C ∧
      frontier (connectedComponentIn Cᶜ o)=C := by
    rcases (show z ∈ connectedComponentIn Cᶜ a ∪ connectedComponentIn Cᶜ b by rw [cover]; exact zo) with h|h
    · have eq : connectedComponentIn Cᶜ a=S := connectedComponentIn_eq h
      exact ⟨b,hb,by rw [←eq]; exact dis,by rw [←eq]; exact fa,fb⟩
    · have eq : connectedComponentIn Cᶜ b=S := connectedComponentIn_eq h
      exact ⟨a,ha,by rw [←eq]; exact dis.symm,by rw [←eq]; exact fb,fa⟩
  obtain ⟨o,ho,disjointSO,sf,ofr⟩ := other
  let O := connectedComponentIn Cᶜ o
  have oo : o ∈ O := mem_connectedComponentIn ho
  have openO : IsOpen O := (trace_closed u).isOpen_compl.connectedComponentIn
  have openS : IsOpen S := (trace_closed u).isOpen_compl.connectedComponentIn
  have separate : Disjoint (closure R) O := (disjointSO.mono_left rsub).closure_left openO
  have ct : C ⊆ closure O := ofr ▸ frontier_subset_closure
  have rComp : connectedComponentIn (frontier R)ᶜ z=R :=
    Fary.component_of_frontier openR isPreconnected_connectedComponentIn
      (fun x h f => f.2 (openR.interior_eq.symm ▸ h)) Subset.rfl zr
  have oComp : connectedComponentIn (frontier R)ᶜ o=O :=
    Fary.component_of_frontier openO isPreconnected_connectedComponentIn
      (fun x h f => disjoint_left.mp separate f.1 h) (ofr ▸ sub) oo
  have diff : R ≠ O := fun h => disjoint_left.mp separate (subset_closure zr) (h ▸ zr)
  have near_curve (x) (on : x ∈ C) : ∀ᶠ y in 𝓝 x, y∈F → y∈closure O := by
    obtain ⟨chart,axis,flat⟩ := polygon_flat size u poly x on
    have localFlat : FlatAt (frontier R) x := ⟨chart,axis,by
      filter_upwards [model x on,flat] with y h k; exact h.trans k⟩
    obtain ⟨i,_,j,_,_,_,opts,nb⟩ := incident_components_of_flat (sub on) localFlat
    have one := opts z (by rw [rComp]; exact sub on)
    have two := opts o (by rw [oComp,ofr]; exact on)
    rw [rComp] at one
    rw [oComp] at two
    have cover' : closure R ∪ closure O ∈ 𝓝 x := by
      rcases one with h|h <;> rcases two with k|k
      · exact (diff (h.trans k.symm)).elim
      · rwa [h,k]
      · rwa [h,k,union_comm]
      · exact (diff (h.trans k.symm)).elim
    filter_upwards [cover',model x on] with y hy localEq fy
    rcases hy with h|h
    · exact ct (localEq.mp ⟨h,fun k => connectedComponentIn_subset _ _ (interior_subset k) fy⟩)
    · exact h
  have near (x) (hx : x∈closure O) : ∀ᶠ y in 𝓝 x, y∈F → y∈closure O := by
    by_cases inside : x∈O
    · filter_upwards [openO.mem_nhds inside] with y hy _; exact subset_closure hy
    · exact near_curve x (ofr ▸ (show x∈frontier O from ⟨hx,fun h => inside (interior_subset h)⟩))
  obtain ⟨x,hx⟩ := (trace_connected u).nonempty
  have all : F ⊆ closure O := by
    intro y hy
    apply (show x∈closure O ↔ y∈closure O from ?_).mp (ct hx)
    apply pre.induction₂ (fun i j => i∈closure O ↔ j∈closure O) _ (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) (cf hx) hy
    intro i hi
    by_cases here : i∈closure O
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (near i here),self_mem_nhdsWithin] with j h hj
      exact iff_of_true here (h hj)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds here)] with j hj
      exact iff_of_false here hj
  have clear : S ⊆ Fᶜ := fun _ h f => disjoint_left.mp (disjointSO.closure_right openS) h (all f)
  have eq := Subset.antisymm rsub (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn zo) clear)
  exact (congrArg frontier eq).trans sf

end PlanarWL.Tutte.PolygonSeparation
