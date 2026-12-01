import PlanarWL.PlaneLeaf
import PlanarWL.PlaneSubdivisionMap
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Fórmula de Euler en el dibujo dado. Al borrar una arista de un ciclo,
Jordan identifica dos caras que se unen. Si ya no quedan ciclos, se quitan
las aristas con extremo libre hasta obtener un conjunto finito de puntos. -/

namespace PlanarWL.Tutte.PlaneEuler

open Set Filter PolygonSeparation Article
open scoped Topology Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

private theorem edge_count_delete {a b : V} (ab : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  have eq : (G.deleteEdges {s(a,b)}).edgeFinset = G.edgeFinset.erase s(a,b) := by ext e; simp [SimpleGraph.edgeSet_deleteEdges,and_comm]
  rw [eq,Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr ab)]

private theorem leaf_of_acyclic (forest : G.IsAcyclic) {u v : V} (uv : G.Adj u v) :
    ∃ a b, G.Adj a b ∧ ∀ i, G.Adj a i → i=b := by
  classical
  let C := G.connectedComponentMk u
  let H := G.induce C.supp
  have home : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
  let start : C.supp := ⟨u,home⟩
  let next : C.supp := ⟨v,(C.mem_supp_congr_adj uv).mp home⟩
  have tree : H.IsTree := ⟨C.connected_induce_supp,fun _ w cyc => forest _ (cyc.map
    (f := (SimpleGraph.Embedding.induce C.supp).toHom) Subtype.val_injective)⟩
  have small : ∃ w, H.degree w < 2 := by
    by_contra! big
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset C.supp)) (fun w _ => big w)
    rw [H.sum_degrees_eq_twice_card_edges] at h
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at h
    have := tree.card_edgeFinset
    omega
  obtain ⟨w,hw⟩ := small
  have someNeighbor : ∃ i, H.Adj w i := by
    by_cases h : w=start
    · exact ⟨next,h ▸ uv⟩
    obtain ⟨path⟩ := tree.isConnected.preconnected w start
    cases path with
    | nil => exact (h rfl).elim
    | cons edge _ => exact ⟨_,edge⟩
  have pos := (H.degree_pos_iff_exists_adj w).mpr someNeighbor
  have one : (H.neighborFinset w).card=1 := by rw [H.card_neighborFinset_eq_degree]; omega
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp one
  have unique (i : C.supp) : H.Adj w i ↔ i=y := by rw [←H.mem_neighborFinset,hy,Finset.mem_singleton]
  refine ⟨w.1,y.1,(unique y).mpr rfl,fun i wi => ?_⟩
  exact congrArg Subtype.val ((unique ⟨i,(C.mem_supp_congr_adj wi).mp w.property⟩).mp wi)

omit [Fintype V] in
private theorem deletion_drawing {a b : V} (d : Drawing G p) : Drawing (G.deleteEdges {s(a,b)}) p := by
  exact restrict_drawing (G := G.deleteEdges {s(a,b)}) (J := G) (Function.Embedding.refl V) (fun {_ _} h => h.1) d

private theorem one_face_of_forest (G : SimpleGraph V) (d : Drawing G p) (forest : G.IsAcyclic) :
    ∃ rs, ListsFaces (drawingTrace G p) rs ∧ rs.card=1 := by
  classical
  induction h : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases empty : ∀ a b, ¬G.Adj a b
    · have tr : drawingTrace G p = range p := by
        ext z; exact ⟨fun k => k.elim id (fun ⟨a,b,e,_⟩ => (empty a b e).elim),Or.inl⟩
      have conn := (finite_range p).countable.isConnected_compl_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane, Module.finrank_prod]))
      obtain ⟨z,hz⟩ := conn.nonempty
      refine ⟨{(range p)ᶜ},?_,Finset.card_singleton _⟩
      intro R
      rw [tr,Finset.mem_singleton]
      exact ⟨fun eq => ⟨z,hz,eq.trans (conn.isPreconnected.connectedComponentIn hz).symm⟩,
        fun ⟨w,hw,eq⟩ => eq.trans (conn.isPreconnected.connectedComponentIn hw)⟩
    · push_neg at empty
      obtain ⟨u,v,uv⟩ := empty
      obtain ⟨a,b,ab,leaf⟩ := leaf_of_acyclic forest uv
      let H := G.deleteEdges {s(a,b)}
      have size := edge_count_delete ab
      have sub : H ≤ G := G.deleteEdges_le _
      obtain ⟨rs,listed,card⟩ := ih H.edgeFinset.card (by change H.edgeFinset.card+1=_ at size; omega)
        H (deletion_drawing d) (fun _ w cycle => forest _ (cycle.mapLe sub)) rfl
      let x := (1/2 : ℝ) • p a + (1/2 : ℝ) • p b
      have inner : x ∈ openSegment ℝ (p a) (p b) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
      obtain ⟨r,u',v',newList,_,_,fu,fv,_,count⟩ := restore_edge d ab inner listed
      exact ⟨r,newList,by simpa [same_face_at_leaf d ab leaf inner fu fv,card] using count⟩

omit [Fintype V] in
private theorem numbered_cycle {a : V} (w : G.Walk a a) (cw : w.IsCycle) :
    ∃ c : FacetCycle G, ¬G.IsBridge s(c.corner 0,c.corner (0+1)) := by
  have size := cw.three_le_length
  letI : NeZero w.length := ⟨by omega⟩
  let u : ZMod w.length ↪ V := ⟨fun i => w.getVert i.val,fun i j h => by
    apply ZMod.val_injective
    exact cw.getVert_injOn' (show i.val ≤ w.length-1 by have := i.val_lt; omega)
      (show j.val ≤ w.length-1 by have := j.val_lt; omega) h⟩
  have edges (i : ZMod w.length) : G.Adj (u i) (u (i+1)) := by
    have step := w.adj_getVert_succ i.val_lt
    change G.Adj (w.getVert i.val) (w.getVert (i+1).val)
    rw [ZMod.val_add,ZMod.val_one'' (by omega : w.length ≠ 1)]
    by_cases small : i.val+1 < w.length
    · rwa [Nat.mod_eq_of_lt small]
    · have eq : i.val+1=w.length := by have := i.val_lt; omega
      rw [eq,Nat.mod_self,w.getVert_zero]
      simpa only [eq,w.getVert_length] using step
  refine ⟨⟨w.length,size,u,edges⟩,?_⟩
  change ¬G.IsBridge s(u 0,u (0+1))
  intro bridge
  have miss := (SimpleGraph.isBridge_iff_adj_and_forall_cycle_not_mem.mp bridge).2 w cw
  apply miss
  change s(w.getVert (0 : ZMod w.length).val,w.getVert (0+1 : ZMod w.length).val) ∈ w.edges
  rw [zero_add,ZMod.val_zero,ZMod.val_one'' (by omega : w.length ≠ 1)]
  cases w with
  | nil => exact cw.not_of_nil.elim
  | cons edge tail => simp [SimpleGraph.Walk.getVert]

theorem euler_lists (G : SimpleGraph V) (d : Drawing G p) (conn : G.Connected) :
    ∃ rs, ListsFaces (drawingTrace G p) rs ∧ rs.card+Fintype.card V=G.edgeFinset.card+2 := by
  classical
  induction h : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases tree : G.IsAcyclic
    · obtain ⟨rs,l,count⟩ := one_face_of_forest G d tree
      have t : G.IsTree := ⟨conn,tree⟩
      have := t.card_edgeFinset
      exact ⟨rs,l,by omega⟩
    · unfold SimpleGraph.IsAcyclic at tree
      push_neg at tree
      obtain ⟨v,w,cycle⟩ := tree
      obtain ⟨c,nonbridge⟩ := numbered_cycle w cycle
      let a := c.corner 0
      let b := c.corner (0+1)
      let H := G.deleteEdges {s(a,b)}
      have edge : G.Adj a b := c.step 0
      have size : H.edgeFinset.card+1=G.edgeFinset.card := edge_count_delete edge
      obtain ⟨rs,listed,card⟩ := ih H.edgeFinset.card (by omega) H (deletion_drawing d)
        (conn.connected_delete_edge_of_not_isBridge nonbridge) rfl
      let x := (1/2 : ℝ) • p a + (1/2 : ℝ) • p b
      have inner : x ∈ openSegment ℝ (p a) (p b) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
      have on : x ∈ boundaryTrace p c.corner := mem_iUnion.mpr ⟨0,openSegment_subset_segment _ _ _ inner⟩
      obtain ⟨r,u,t,newList,hu,_,_,_,nb,count⟩ := restore_edge d edge inner listed
      have diff : connectedComponentIn (drawingTrace G p)ᶜ u ≠ connectedComponentIn (drawingTrace G p)ᶜ t := by
        intro eq
        exact no_closure_neighborhood d c hu on (by simpa [←eq] using nb)
      rw [if_neg diff] at count
      exact ⟨r,newList,by omega⟩

end
end PlanarWL.Tutte.PlaneEuler

namespace PlanarWL.Tutte

/-- Fórmula de Euler para las componentes efectivas del complemento del dibujo. -/
theorem planeEulerFormula : PlaneEulerFormula := by
  classical
  intro V _ G p d conn
  obtain ⟨rs,listed,count⟩ := PlaneEuler.euler_lists G d conn
  let e : (↥rs) ≃ DrawingFace G p := Equiv.subtypeEquivRight listed
  refine ⟨rs.card,by simpa using count,⟨?_⟩⟩
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe rs)).symm.trans e

end PlanarWL.Tutte
