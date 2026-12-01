import PlanarWL.PlaneFaceIncidence

/-! Paso de eliminación de una arista en la demostración de Euler. Al borrar
su interior se unen sus regiones incidentes, y las demás conservan exactamente
los mismos puntos. -/

namespace PlanarWL.Tutte.PlaneEuler

open Set Filter PolygonSeparation
open scoped Classical Topology

def ListsFaces (F : Set Plane) (r : Finset (Set Plane)) : Prop :=
  ∀ R, R ∈ r ↔ ∃ z ∉ F, R = connectedComponentIn Fᶜ z

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

omit [Fintype V] in
private theorem trace_delete {a b : V} (draw : Drawing G p) (edge : G.Adj a b) :
    (drawingTrace (G.deleteEdges {s(a,b)}) p)ᶜ =
      (drawingTrace G p)ᶜ ∪ openSegment ℝ (p a) (p b) := by
  ext z
  have mono : drawingTrace (G.deleteEdges {s(a,b)}) p ⊆ drawingTrace G p := by
    rintro y (h|⟨u,v,h,k⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_,_,h.1,k⟩
  constructor
  · intro miss
    by_cases k : z ∈ drawingTrace G p
    · right
      rcases k with vertex|⟨u,v,h,on⟩
      · exact (miss (Or.inl vertex)).elim
      have same : s(u,v)=s(a,b) := by
        by_contra diff
        exact miss (Or.inr ⟨u,v,SimpleGraph.deleteEdges_adj.mpr ⟨h,diff⟩,on⟩)
      have nz (w : V) : p w ≠ z := fun e => miss (Or.inl ⟨w,e⟩)
      rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_openSegment_of_ne_left_right (nz _) (nz _) on
      · rw [openSegment_symm]; exact mem_openSegment_of_ne_left_right (nz _) (nz _) on
    · exact Or.inl k
  · rintro (off|inside)
    · exact fun h => off (mono h)
    · rintro (⟨v,rfl⟩|⟨u,v,uv,on⟩)
      · exact no_vertex_in_edge draw edge v inside
      · have nz (w : V) : p w ≠ z := fun h => no_vertex_in_edge draw edge _ (h.symm ▸ inside)
        rw [SimpleGraph.deleteEdges_adj] at uv
        exact disjoint_left.mp (draw.2.2 u v a b uv.1 edge
          (fun h => uv.2 (Sym2.eq_iff.mpr (Or.inl h))) (fun h => uv.2 (Sym2.eq_iff.mpr (Or.inr h))))
          (mem_openSegment_of_ne_left_right (nz _) (nz _) on) inside

/-- Al reponer el interior de una arista, una cara de la lista anterior
se sustituye por las dos caras incidentes. Si coinciden, el número se conserva. -/
theorem restore_edge {a b : V} (draw : Drawing G p) (edge : G.Adj a b)
    {x : Plane} (inside : x ∈ openSegment ℝ (p a) (p b))
    {rs : Finset (Set Plane)} (listed : ListsFaces (drawingTrace (G.deleteEdges {s(a,b)}) p) rs) :
    ∃ (r : Finset (Set Plane)) (u v : Plane), ListsFaces (drawingTrace G p) r ∧
      u ∉ drawingTrace G p ∧ v ∉ drawingTrace G p ∧
      x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ u) ∧
      x ∈ frontier (connectedComponentIn (drawingTrace G p)ᶜ v) ∧
      closure (connectedComponentIn (drawingTrace G p)ᶜ u) ∪
        closure (connectedComponentIn (drawingTrace G p)ᶜ v) ∈ 𝓝 x ∧
      r.card = rs.card + (if connectedComponentIn (drawingTrace G p)ᶜ u =
        connectedComponentIn (drawingTrace G p)ᶜ v then 0 else 1) := by
  classical
  let F := drawingTrace G p
  let H := drawingTrace (G.deleteEdges {s(a,b)}) p
  let A := openSegment ℝ (p a) (p b)
  let C := connectedComponentIn Fᶜ
  let D := connectedComponentIn Hᶜ
  have whole : Hᶜ = Fᶜ ∪ A := trace_delete draw edge
  have sub : Fᶜ ⊆ Hᶜ := by rw [whole]; exact subset_union_left
  have aoff : A ⊆ Hᶜ := by rw [whole]; exact subset_union_right
  have aon : A ⊆ F := fun y h => Or.inr ⟨a,b,edge,openSegment_subset_segment _ _ _ h⟩
  have ao : IsPreconnected A := (convex_openSegment (𝕜 := ℝ) (p a) (p b)).isPreconnected
  have common : A ⊆ D x := ao.subset_connectedComponentIn inside aoff
  have opF : IsOpen Fᶜ := (Fary.trace_closed G p).isOpen_compl
  have opH : IsOpen Hᶜ := (Fary.trace_closed _ _).isOpen_compl
  have inC {z} : C z ⊆ D z := connectedComponentIn_mono z sub
  have xSelf : x ∈ D x := mem_connectedComponentIn (aoff inside)
  have visible (z) : x ∈ frontier (C z) → D z = D x := by
    intro hit
    obtain ⟨y,hy,hc⟩ := mem_closure_iff.mp hit.1 _ opH.connectedComponentIn xSelf
    exact (connectedComponentIn_eq (inC hc)).trans (connectedComponentIn_eq hy).symm
  have stable {z} (hz : z ∈ Fᶜ) (notHit : x ∉ frontier (C z)) : D z = C z := by
    apply Fary.component_of_frontier opF.connectedComponentIn isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans sub) _ (mem_connectedComponentIn hz)
    intro y hy
    by_contra miss
    rcases (show y ∈ Fᶜ ∪ A from whole ▸ miss) with old|core
    · have gone : y ∉ closure (C z) := by
        intro touch
        obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp touch _ opF.connectedComponentIn (mem_connectedComponentIn old)
        have eq := (connectedComponentIn_eq hw').trans (connectedComponentIn_eq hw).symm
        apply hy.2
        rw [opF.connectedComponentIn.interior_eq,eq]
        exact mem_connectedComponentIn old
      exact gone hy.1
    · exact notHit ((frontier_along_flat aon ao (fun _ h => flat_edge draw edge h) core inside z).mp hy)
  obtain ⟨u,hu,v,hv,fu,fv,opts,nb⟩ := incident_components_of_flat (aon inside) (flat_edge draw edge inside)
  let r := insert (C u) (insert (C v) (rs.erase (D x)))
  have oldHit : D x ∈ rs := (listed _).mpr ⟨x,aoff inside,rfl⟩
  have proper (w) : C w ≠ D x := fun eq => connectedComponentIn_subset _ w
    (show x ∈ C w by rw [eq]; exact xSelf) (aon inside)
  have fresh {w} (hw : w ∉ F) (hit : x ∈ frontier (C w)) : C w ∉ rs := by
    intro h
    obtain ⟨y,_,eq⟩ := (listed _).mp h
    change C w = D y at eq
    have wIn : w ∈ D y := by rw [←eq]; exact mem_connectedComponentIn hw
    exact proper w (eq.trans ((connectedComponentIn_eq wIn).trans (visible w hit)))
  refine ⟨r,u,v,?_,hu,hv,fu,fv,nb,?_⟩
  · intro R
    simp only [r,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro (rfl|rfl|⟨diff,known⟩)
      · exact ⟨u,hu,rfl⟩
      · exact ⟨v,hv,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := (listed _).mp known
        have old : y ∈ Fᶜ := by
          rcases (show y ∈ Fᶜ ∪ A from whole ▸ hy) with h|h
          · exact h
          · exact (diff (connectedComponentIn_eq (common h)).symm).elim
        exact ⟨y,old,stable old (fun h => diff (visible y h))⟩
    · rintro ⟨z,hz,rfl⟩
      by_cases hit : x ∈ frontier (C z)
      · exact (opts z hit).imp_right Or.inl
      · right; right
        have eq := stable hz hit
        refine ⟨proper z,?_⟩
        change C z ∈ rs
        rw [←eq]; exact (listed _).mpr ⟨z,sub hz,rfl⟩
  · have nU := fresh hu fu
    have nV := fresh hv fv
    have er := Finset.card_erase_of_mem oldHit
    have pos := Finset.card_pos.mpr ⟨_,oldHit⟩
    change (insert (C u) (insert (C v) (rs.erase (D x)))).card = rs.card + (if C u=C v then 0 else 1)
    by_cases same : C u = C v
    · rw [if_pos same,same,Finset.insert_idem,Finset.card_insert_of_not_mem (by simp [nV])]
      omega
    · rw [if_neg same,Finset.card_insert_of_not_mem (by simp [same,nU]),Finset.card_insert_of_not_mem (by simp [nV])]
      omega

end PlanarWL.Tutte.PlaneEuler
