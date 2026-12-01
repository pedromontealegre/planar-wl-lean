import PlanarWL.PlaneEulerFormula

/-! En un vértice cuya eliminación deja un grafo conexo, la fórmula de Euler
cuenta las incidencias locales de caras. Se trabaja con las componentes
efectivas del complemento y con la arista que contiene cada punto de borde. -/

namespace PlanarWL.Tutte.PlaneEuler

open Set Filter PolygonSeparation
open scoped Classical Topology
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

def center (a b : Plane) : Plane := (1/2 : ℝ) • a + (1/2 : ℝ) • b

theorem center_inside (a b : Plane) : center a b ∈ openSegment ℝ a b :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

def borderGraph (G : SimpleGraph V) (p : V → Plane) (R : Set Plane) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ center (p a) (p b) ∈ frontier R
  symm := fun a b h => ⟨h.1.symm,by simpa [center,add_comm] using h.2⟩
  loopless := fun a h => G.loopless a h.1

theorem entire_border_edge (draw : Drawing G p) {z : Plane} {a b : V} (ab : G.Adj a b)
    {t : Plane} (ht : t ∈ openSegment ℝ (p a) (p b))
    (hit : t ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ z)) :
    segment ℝ (p a) (p b) ⊆ frontier (connectedComponentIn (drawingTrace G p)ᶜ z) := by
  apply segment_subset_closure_openSegment.trans
  apply closure_minimal _ isClosed_frontier
  intro s hs
  exact (frontier_along_flat (A := openSegment ℝ (p a) (p b))
    (fun _ k => Or.inr ⟨a,b,ab,openSegment_subset_segment _ _ _ k⟩)
    (convex_openSegment (𝕜:=ℝ) _ _).isPreconnected (fun _ k => flat_edge draw ab k) ht hs z).mp hit

theorem frontier_cells (draw : Drawing G p) (z : Plane) {y : Plane}
    (hy : y ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ z)) :
    (∃ i, p i = y) ∨ ∃ a b, (borderGraph G p (connectedComponentIn (drawingTrace G p)ᶜ z)).Adj a b ∧
      y ∈ segment ℝ (p a) (p b) := by
  rcases frontier_subset_trace (Fary.trace_closed G p) z hy with v|⟨a,b,ab,h⟩
  · exact Or.inl v
  by_cases vert : ∃ i, p i=y
  · exact Or.inl vert
  have no (i : V) : p i≠y := fun k => vert ⟨i,k⟩
  have all := entire_border_edge draw ab (mem_openSegment_of_ne_left_right (no a) (no b) h) hy
  exact Or.inr ⟨a,b,⟨ab,all (openSegment_subset_segment _ _ _ (center_inside _ _))⟩,h⟩

omit [Fintype V] in
theorem off_vertex_deletion (draw : Drawing G p) (v : V) :
    p v ∉ drawingTrace (G.induce {x | x≠v}) (fun x => p x.1) := by
  rintro (⟨w,h⟩|⟨a,b,h,on⟩)
  · exact w.property (draw.1 h)
  · exact no_vertex_in_edge draw (show G.Adj a.1 b.1 from h) _
      (mem_openSegment_of_ne_left_right (draw.1.ne a.property) (draw.1.ne b.property) on)

private theorem degree_deletion (G : SimpleGraph V) (v : V) :
    (G.induce {x | x≠v}).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  let S := {x : V | x≠v}
  have eq : G.edgeFinset ∩ S.toFinset.sym2 = G.edgeFinset \ G.incidenceFinset v := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp [S,SimpleGraph.incidenceSet,Sym2.mem_iff,Finset.mk_mem_sym2_iff]
      tauto
  have inc : G.incidenceFinset v ⊆ G.edgeFinset := by simp [SimpleGraph.incidenceFinset,SimpleGraph.incidenceSet_subset]
  have card := congrArg Finset.card ((G.map_edgeFinset_induce (s:=S)).trans eq)
  rw [Finset.card_map] at card
  rw [show (G.induce {x | x≠v}).edgeFinset.card = _ from card,←G.card_incidenceFinset_eq_degree]
  exact Finset.card_sdiff_add_card_eq_card inc

/-- Borrar v deja en la lista todas las caras que no lo tocan, y crea
una componente que contiene el punto p v. Euler da la cota por el grado. -/
theorem degree_le_incident (draw : Drawing G p) (v : V) (other : ∃ x, x≠v)
    (rest : (G.induce {x | x≠v}).Preconnected) {rs} (listed : ListsFaces (drawingTrace G p) rs)
    (count : rs.card+Fintype.card V=G.edgeFinset.card+2) :
    G.degree v ≤ (rs.filter (fun R => p v ∈ frontier R)).card := by
  classical
  let S := {x : V | x≠v}
  let H := G.induce S
  let q (x : S) := p x.1
  obtain ⟨x,hx⟩ := other
  have nonempty : Nonempty S := ⟨⟨x,hx⟩⟩
  have hDraw : Drawing H q := restrict_drawing (Function.Embedding.subtype S) (fun {_ _} h => h) draw
  obtain ⟨ts,small,euler⟩ := euler_lists H hDraw (H.connected_iff.mpr ⟨rest,nonempty⟩)
  let D := drawingTrace H q
  let F := drawingTrace G p
  have sub : D ⊆ F := by
    rintro y (⟨i,rfl⟩|⟨a,b,ab,k⟩)
    · exact Or.inl ⟨i.1,rfl⟩
    · exact Or.inr ⟨a.1,b.1,ab,k⟩
  have off := off_vertex_deletion draw v
  let T := connectedComponentIn Dᶜ (p v)
  have old (R) (mem : R∈rs) (away : p v ∉ frontier R) : R ∈ ts := by
    obtain ⟨z,hz,rfl⟩ := (listed _).mp mem
    have hz' : z ∉ D := fun h => hz (sub h)
    refine (small _).mpr ⟨z,hz',(Fary.component_of_frontier (Fary.trace_closed G p).isOpen_compl.connectedComponentIn
      isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr sub))
      ?_ (mem_connectedComponentIn (show z ∈ Fᶜ from hz))).symm⟩
    intro y hy
    rcases frontier_cells draw z hy with ⟨j,rfl⟩|⟨a,b,ab,on⟩
    · exact Or.inl ⟨⟨j,fun eq => away (eq ▸ hy)⟩,rfl⟩
    · have all := entire_border_edge draw ab.1 (center_inside _ _) ab.2
      have na : a≠v := fun eq => away (eq ▸ all (left_mem_segment ℝ _ _))
      have nb : b≠v := fun eq => away (eq ▸ all (right_mem_segment ℝ _ _))
      exact Or.inr ⟨⟨a,na⟩,⟨b,nb⟩,ab.1,on⟩
  let free := rs.filter (fun R => p v ∉ frontier R)
  have left : free ⊆ ts.erase T := by
    intro R h
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp h
    refine Finset.mem_erase.mpr ⟨?_,old R mem miss⟩
    obtain ⟨z,hz,eq⟩ := (listed _).mp mem
    intro same
    have inR : p v ∈ R := same ▸ mem_connectedComponentIn (show p v ∈ Dᶜ from off)
    have belong : p v ∈ connectedComponentIn Fᶜ z := eq ▸ inR
    exact connectedComponentIn_subset Fᶜ z belong (Or.inl ⟨v,rfl⟩)
  have card := Finset.card_le_card left
  have tm : T∈ts := (small _).mpr ⟨p v,off,rfl⟩
  have er := Finset.card_erase_add_one tm
  have split := Finset.filter_card_add_filter_neg_card_eq_card (s:=rs) (fun R => p v∈frontier R)
  have de : H.edgeFinset.card+G.degree v=G.edgeFinset.card := degree_deletion G v
  have dv : Fintype.card S + 1 = Fintype.card V := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
    change Fintype.card {w : V // ¬w=v} + 1 = _
    rw [Fintype.card_subtype_compl (fun w => w=v)]
    simp [Fintype.card_unique]; omega
  change _ + free.card = _ at split
  omega

end
end PlanarWL.Tutte.PlaneEuler
