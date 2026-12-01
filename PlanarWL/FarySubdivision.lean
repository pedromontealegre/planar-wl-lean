import PlanarWL.FaryChain

/-! Un dibujo rectilíneo de la subdivisión de las aristas después del
cambio de cara. Los vértices añadidos son cortes interiores de una única
arista. Las aristas nuevas unen cortes consecutivos de la misma arista. -/

namespace PlanarWL.Tutte.Fary

open Set
open PolygonSeparation (Plane)
noncomputable section

variable {X : Type} [Fintype X] (J : SimpleGraph X) (p : X → Plane)

namespace Mesh

abbrev Edge := {e : X × X // J.Adj e.1 e.2 ∧ Fintype.equivFin X e.1 < Fintype.equivFin X e.2}

theorem oriented_edge {u v : X} (h : J.Adj u v) :
    ∃ e : Edge J, (e.val.1=u ∧ e.val.2=v) ∨ (e.val.1=v ∧ e.val.2=u) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin X).injective.ne h.ne) with lt|gt
  · exact ⟨⟨(u,v),h,lt⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(v,u),h.symm,gt⟩,Or.inr ⟨rfl,rfl⟩⟩

abbrev along (e : Edge J) : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (p e.val.1) (p e.val.2)

private theorem open_param (e : Edge J) {l r : ℝ} (hr : l < r) :
    openSegment ℝ (along J p e l) (along J p e r) = along J p e '' Ioo l r := by
  rw [←image_openSegment ℝ (along J p e),openSegment_eq_Ioo hr]

theorem closed_param (e : Edge J) {l r : ℝ} (hr : l ≤ r) :
    segment ℝ (along J p e l) (along J p e r) = along J p e '' Icc l r := by
  rw [←image_segment ℝ (along J p e),segment_eq_Icc hr]

theorem interior_param (e : Edge J) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    along J p e t ∈ openSegment ℝ (p e.val.1) (p e.val.2) :=
  by rw [openSegment_eq_image_lineMap]; exact ⟨t,ht,rfl⟩

theorem edge_unique (draw : Drawing J p) {e d : Edge J} {z : Plane}
    (he : z ∈ openSegment ℝ (p e.val.1) (p e.val.2))
    (hd : z ∈ openSegment ℝ (p d.val.1) (p d.val.2)) : e = d := by
  by_contra ne
  apply disjoint_left.mp (draw.2.2 _ _ _ _ e.property.1 d.property.1 ?_ ?_) he hd
  · exact fun ⟨a,b⟩ => ne (Subtype.ext (Prod.ext a b))
  · rintro ⟨a,b⟩
    have ord := e.property.2
    rw [a,b] at ord
    exact (lt_asymm ord d.property.2)

variable {f : Plane → Plane}
abbrev Cuts := ∀ e : Edge J, EdgeCuts f (p e.val.1) (p e.val.2)

def nodes (D : Cuts J p (f := f)) : Set Plane :=
  range p ∪ ⋃ e : Edge J, along J p e '' (D e).cuts

theorem nodes_finite (D : Cuts J p (f := f)) : (nodes J p D).Finite :=
  (finite_range p).union (finite_iUnion (fun e => (D e).cuts.finite_toSet.image _))

def Atom (D : Cuts J p (f := f)) (a b : Plane) : Prop :=
  ∃ (e : Edge J) (l r : ℝ), Consecutive (D e).cuts l r ∧ a = along J p e l ∧ b = along J p e r

def mesh (D : Cuts J p (f := f)) (draw : Drawing J p) : SimpleGraph (nodes J p D) where
  Adj a b := Atom J p D a b ∨ Atom J p D b a
  symm := fun _ _ h => h.symm
  loopless := by
    intro a h
    obtain ⟨e,l,r,adj,left,right⟩ := h.elim id id
    exact adj.2.2.1.ne (AffineMap.lineMap_injective (k := ℝ) (draw.1.ne e.property.1.ne) (left.symm.trans right))

private theorem atom_param {D : Cuts J p (f := f)} {a b z : Plane}
    (edge : Atom J p D a b) (hz : z ∈ openSegment ℝ a b) :
    ∃ (e : Edge J) (l r t : ℝ), Consecutive (D e).cuts l r ∧
      a = along J p e l ∧ b = along J p e r ∧ t ∈ Ioo l r ∧ along J p e t = z := by
  obtain ⟨e,l,r,adj,rfl,rfl⟩ := edge
  obtain ⟨t,ht,eq⟩ := open_param J p e adj.2.2.1 ▸ hz
  exact ⟨e,l,r,t,adj,rfl,rfl,ht,eq⟩

private theorem in_unit {D : Cuts J p (f := f)} {e : Edge J} {l r t : ℝ}
    (adj : Consecutive (D e).cuts l r) (ht : t ∈ Ioo l r) : t ∈ Ioo (0:ℝ) 1 :=
  ⟨((D e).unit l adj.1).1.trans_lt ht.1,ht.2.trans_le ((D e).unit r adj.2.1).2⟩

private theorem node_off_atom {D : Cuts J p (f := f)} (draw : Drawing J p)
    {a b z : Plane} (hz : z ∈ nodes J p D) (edge : Atom J p D a b) : z ∉ openSegment ℝ a b := by
  intro h
  obtain ⟨e,l,r,t,adj,_,_,ht,rfl⟩ := atom_param J p edge h
  have orig := interior_param J p e (in_unit J p adj ht)
  rcases hz with ⟨v,eq⟩|hcut
  · exact no_vertex_in_edge draw e.property.1 v (eq.symm ▸ orig)
  · obtain ⟨d,s,hs,eq⟩ := mem_iUnion.mp hcut
    have unit := (D d).unit s hs
    rcases unit.1.eq_or_lt with eq0|pos
    · rw [←eq0,along,AffineMap.lineMap_apply_zero] at eq
      exact no_vertex_in_edge draw e.property.1 _ (eq.symm ▸ orig)
    rcases unit.2.eq_or_lt with eq1|small
    · rw [eq1,along,AffineMap.lineMap_apply_one] at eq
      exact no_vertex_in_edge draw e.property.1 _ (eq.symm ▸ orig)
    have old := interior_param J p d ⟨pos,small⟩
    obtain rfl := edge_unique J p draw (eq ▸ old) orig
    obtain rfl := AffineMap.lineMap_injective (k := ℝ) (draw.1.ne d.property.1.ne) eq
    exact adj.2.2.2 _ hs ht

private theorem same_interval {s : Finset ℝ} {l r a b t : ℝ}
    (i : Consecutive s l r) (j : Consecutive s a b) (h : t ∈ Ioo l r) (k : t ∈ Ioo a b) :
    l=a ∧ r=b := by
  constructor
  · rcases lt_trichotomy l a with lt|eq|gt
    · exact False.elim (i.2.2.2 _ j.1 ⟨lt,k.1.trans h.2⟩)
    · exact eq
    · exact False.elim (j.2.2.2 _ i.1 ⟨gt,h.1.trans k.2⟩)
  · rcases lt_trichotomy r b with lt|eq|gt
    · exact False.elim (j.2.2.2 _ i.2.1 ⟨k.1.trans h.2,lt⟩)
    · exact eq
    · exact False.elim (i.2.2.2 _ j.2.1 ⟨h.1.trans k.2,gt⟩)

private theorem atoms_coincide {D : Cuts J p (f := f)} (draw : Drawing J p)
    {a b c d z : Plane} (left : Atom J p D a b) (right : Atom J p D c d)
    (hz : z ∈ openSegment ℝ a b) (hw : z ∈ openSegment ℝ c d) : a=c ∧ b=d := by
  obtain ⟨e,l,r,t,i,rfl,rfl,ht,rfl⟩ := atom_param J p left hz
  obtain ⟨e',l',r',t',j,rfl,rfl,ht',eq⟩ := atom_param J p right hw
  have h := interior_param J p e (in_unit J p i ht)
  have h' := interior_param J p e' (in_unit J p j ht')
  obtain rfl := edge_unique J p draw (eq ▸ h') h
  obtain rfl := AffineMap.lineMap_injective (k := ℝ) (draw.1.ne e'.property.1.ne) eq
  obtain ⟨rfl,rfl⟩ := same_interval i j ht ht'
  exact ⟨rfl,rfl⟩

theorem mesh_drawing (D : Cuts J p (f := f)) (draw : Drawing J p) :
    Drawing (mesh J p D draw) Subtype.val := by
  refine ⟨Subtype.val_injective,?_,?_⟩
  · intro u v x e _ _
    rcases e with uv|vu
    · exact node_off_atom J p draw x.property uv
    · rw [openSegment_symm]; exact node_off_atom J p draw x.property vu
  · intro u v x y e d ne rev
    rw [disjoint_left]
    intro z ha hb
    have same {u v x y : nodes J p D} (a : Atom J p D u v) (b : Atom J p D x y)
        (h : z ∈ openSegment ℝ u.val v.val) (k : z ∈ openSegment ℝ x.val y.val) : u=x ∧ v=y :=
      (atoms_coincide J p draw a b h k).imp Subtype.ext Subtype.ext
    rcases e with uv|vu <;> rcases d with xy|yx
    · exact ne (same uv xy ha hb)
    · exact rev (same uv yx ha (openSegment_symm ℝ x.val y.val ▸ hb))
    · exact rev (same vu xy (openSegment_symm ℝ u.val v.val ▸ ha) hb).symm
    · exact ne (same vu yx (openSegment_symm ℝ u.val v.val ▸ ha) (openSegment_symm ℝ x.val y.val ▸ hb)).symm

theorem mesh_trace (D : Cuts J p (f := f)) (draw : Drawing J p) :
    drawingTrace (mesh J p D draw) Subtype.val = drawingTrace J p := by
  have on (e : Edge J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : along J p e t ∈ drawingTrace J p :=
    Or.inr ⟨_,_,e.property.1,by rw [segment_eq_image_lineMap]; exact ⟨t,ht,rfl⟩⟩
  have node {a : Plane} (ha : a ∈ nodes J p D) : a ∈ drawingTrace J p := by
    rcases ha with h|h
    · exact Or.inl h
    · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h; exact on e ((D e).unit t ht)
  have atom {a b z : Plane} (ab : Atom J p D a b) (hz : z ∈ segment ℝ a b) : z ∈ drawingTrace J p := by
    obtain ⟨e,l,r,adj,rfl,rfl⟩ := ab
    obtain ⟨t,ht,rfl⟩ := closed_param J p e adj.2.2.1.le ▸ hz
    exact on e (Icc_subset_Icc ((D e).unit _ adj.1).1 ((D e).unit _ adj.2.1).2 ht)
  have covered (e : Edge J) {z : Plane} (hz : z ∈ segment ℝ (p e.val.1) (p e.val.2)) :
      z ∈ drawingTrace (mesh J p D draw) Subtype.val := by
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ (p e.val.1) (p e.val.2)) ▸ hz
    have mark {s : ℝ} (hs : s ∈ (D e).cuts) : along J p e s ∈ nodes J p D :=
      Or.inr (mem_iUnion.mpr ⟨e,s,hs,rfl⟩)
    rcases (D e).cover ht with hit|⟨l,r,adj,between⟩
    · exact Or.inl ⟨⟨_,mark hit⟩,rfl⟩
    · refine Or.inr ⟨⟨_,mark adj.1⟩,⟨_,mark adj.2.1⟩,Or.inl ⟨e,l,r,adj,rfl,rfl⟩,?_⟩
      exact (closed_param J p e adj.2.2.1.le).symm ▸ mem_image_of_mem _ (Ioo_subset_Icc_self between)
  ext z
  constructor
  · rintro (⟨v,rfl⟩|⟨a,b,ab,h⟩)
    · exact node v.property
    · rcases ab with ab|ba
      · exact atom ab h
      · exact atom ba (segment_symm ℝ a.val b.val ▸ h)
  · rintro (⟨v,rfl⟩|⟨u,v,uv,h⟩)
    · exact Or.inl ⟨⟨_,Or.inl ⟨v,rfl⟩⟩,rfl⟩
    · obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := oriented_edge J uv
      · exact covered e h
      · exact covered e (segment_symm ℝ (p e.val.2) (p e.val.1) ▸ h)

theorem mesh_straight (D : Cuts J p (f := f)) (draw : Drawing J p) (u v : nodes J p D)
    (e : (mesh J p D draw).Adj u v) : f '' segment ℝ u.val v.val = segment ℝ (f u.val) (f v.val) := by
  have forward {a b : Plane} (ab : Atom J p D a b) : f '' segment ℝ a b = segment ℝ (f a) (f b) := by
    obtain ⟨d,l,r,adj,rfl,rfl⟩ := ab
    exact (D d).straight l r adj
  exact e.elim forward (fun h => by rw [segment_symm ℝ u.val v.val,segment_symm ℝ (f u.val) (f v.val)]; exact forward h)

theorem neighbors_of_cut {s : Finset ℝ} (zero : 0 ∈ s) (one : 1 ∈ s)
    {t : ℝ} (ht : t ∈ s) (interior : t ∈ Ioo (0:ℝ) 1) :
    ∃ l r, Consecutive s l t ∧ Consecutive s t r := by
  classical
  let lower := s.filter (· < t)
  let upper := s.filter (t < ·)
  have lo : lower.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,interior.1⟩⟩
  have hi : upper.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨one,interior.2⟩⟩
  have hl := Finset.mem_filter.mp (lower.max'_mem lo)
  have hr := Finset.mem_filter.mp (upper.min'_mem hi)
  exact ⟨_,_,⟨hl.1,ht,hl.2,fun w hw h => (not_le_of_gt h.1)
    (Finset.le_max' lower w (Finset.mem_filter.mpr ⟨hw,h.2⟩))⟩,
    ⟨ht,hr.1,hr.2,fun w hw h => (not_le_of_gt h.2)
      (Finset.min'_le upper w (Finset.mem_filter.mpr ⟨hw,h.1⟩))⟩⟩

theorem endpoints_unique {s : Finset ℝ} {a b c : ℝ}
    (left : Consecutive s a c) (right : Consecutive s b c) : a=b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (left.2.2.2 _ right.1 ⟨lt,right.2.2.1⟩)
  · exact eq
  · exact False.elim (right.2.2.2 _ left.1 ⟨gt,left.2.2.1⟩)

theorem starts_unique {s : Finset ℝ} {a b c : ℝ}
    (left : Consecutive s a b) (right : Consecutive s a c) : b=c := by
  rcases lt_trichotomy b c with lt|eq|gt
  · exact False.elim (right.2.2.2 _ left.2.1 ⟨left.2.2.1,lt⟩)
  · exact eq
  · exact False.elim (left.2.2.2 _ right.2.1 ⟨right.2.2.1,gt⟩)

theorem mesh_degree_two (D : Cuts J p (f := f)) (draw : Drawing J p) (x : nodes J p D)
    (added : x.val ∉ range p) : ∃ a b : nodes J p D, a ≠ b ∧
      ∀ y, (mesh J p D draw).Adj x y ↔ y=a ∨ y=b := by
  obtain ⟨e,t,ht,loc⟩ := mem_iUnion.mp (x.property.resolve_left added)
  have interior {d : Edge J} {s : ℝ} (hs : s ∈ (D d).cuts) (eq : along J p d s = x.val) : s ∈ Ioo (0:ℝ) 1 := by
    have unit := (D d).unit _ hs
    refine ⟨lt_of_le_of_ne unit.1 ?_,lt_of_le_of_ne unit.2 ?_⟩
    · rintro rfl
      exact added ⟨_,by simpa only [along,AffineMap.lineMap_apply_zero] using eq⟩
    · rintro rfl
      exact added ⟨_,by simpa only [along,AffineMap.lineMap_apply_one] using eq⟩
  have unique {d : Edge J} {s : ℝ} (hs : s ∈ (D d).cuts) (eq : along J p d s = x.val) : d=e :=
    edge_unique J p draw (eq ▸ interior_param J p d (interior hs eq)) (loc ▸ interior_param J p e (interior ht loc))
  obtain ⟨l,r,lt,tr⟩ := neighbors_of_cut (D e).zero (D e).one ht (interior ht loc)
  let a : nodes J p D := ⟨_,Or.inr (mem_iUnion.mpr ⟨e,l,lt.1,rfl⟩)⟩
  let b : nodes J p D := ⟨_,Or.inr (mem_iUnion.mpr ⟨e,r,tr.2.1,rfl⟩)⟩
  have inject := AffineMap.lineMap_injective (k := ℝ) (draw.1.ne e.property.1.ne)
  refine ⟨a,b,fun eq => (lt.2.2.1.trans tr.2.2.1).ne (inject (congrArg Subtype.val eq)),?_⟩
  intro y
  constructor
  · rintro (⟨d,k,m,adj,xk,ym⟩|⟨d,k,m,adj,yk,xm⟩)
    · obtain rfl := unique adj.1 xk.symm
      obtain rfl := inject (xk.symm.trans loc.symm)
      obtain rfl := starts_unique adj tr
      exact Or.inr (Subtype.ext ym)
    · obtain rfl := unique adj.2.1 xm.symm
      obtain rfl := inject (xm.symm.trans loc.symm)
      obtain rfl := endpoints_unique adj lt
      exact Or.inl (Subtype.ext yk)
  · rintro (rfl|rfl)
    · exact Or.inr ⟨e,l,t,lt,rfl,loc.symm⟩
    · exact Or.inl ⟨e,t,r,tr,loc.symm,rfl⟩

end Mesh

open Mesh

/-- Dibujo de una subdivisión de `J` en las posiciones transformadas.
`chain` da los cortes de cada arista en una de sus dos orientaciones.
`degreeTwo` describe exactamente los vecinos de los vértices añadidos. -/
structure RectilinearSubdivision (f : Plane → Plane) where
  sites : Set Plane
  finite : sites.Finite
  graph : SimpleGraph sites
  original : range p ⊆ sites
  drawing : Drawing graph (f ∘ Subtype.val)
  trace : drawingTrace graph (f ∘ Subtype.val) = f '' drawingTrace J p
  degreeTwo : ∀ x : sites, x.val ∉ range p → ∃ a b : sites, a ≠ b ∧
    ∀ y, graph.Adj x y ↔ y=a ∨ y=b
  chain : ∀ u v, J.Adj u v → ∃ a b, ((a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
    ∃ d : EdgeCuts f (p a) (p b),
      ∃ mark : ∀ t ∈ d.cuts, AffineMap.lineMap (p a) (p b) t ∈ sites,
        ∀ l r (i : Consecutive d.cuts l r),
          graph.Adj ⟨_,mark l i.1⟩ ⟨_,mark r i.2.1⟩

variable {J p} {n : ℕ} {c : ZMod n → X}

theorem PolygonalExterior.edgeCuts {f : Plane → Plane} (h : PolygonalExterior J c p f)
    (draw : Drawing J p) (e : Edge J) : Nonempty (EdgeCuts f (p e.val.1) (p e.val.2)) := by
  obtain ⟨parts,cover,pieces⟩ := h.pieces _ _ e.property.1
  have sub : segment ℝ (p e.val.1) (p e.val.2) ⊆ drawingTrace J p :=
    fun z hz => Or.inr ⟨_,_,e.property.1,hz⟩
  exact edgeCuts_of_polygonal (draw.1.ne e.property.1.ne) (h.continuousOn.mono sub)
    (h.injOn.mono sub) parts cover pieces

/-- Se ensamblan en un mismo dibujo los cortes de todas las aristas.
La igualdad de trazas conserva la componente exterior incluso en grafos
disconexos o con vértices aislados. -/
theorem PolygonalExterior.subdivision {f : Plane → Plane} (h : PolygonalExterior J c p f)
    (draw : Drawing J p) : Nonempty (RectilinearSubdivision J p f) := by
  classical
  let D : Cuts J p (f := f) := fun e => (h.edgeCuts draw e).some
  have trace := mesh_trace J p D draw
  have edges := mesh_straight J p D draw
  refine ⟨⟨nodes J p D,nodes_finite J p D,mesh J p D draw,fun _ hx => Or.inl hx,
    drawing_of_edge_images (mesh_drawing J p D draw) (trace.symm ▸ h.injOn) edges,?_,
    mesh_degree_two J p D draw,?_⟩⟩
  · rw [←image_drawingTrace edges,trace]
  · intro u v edge
    obtain ⟨e,dir⟩ := oriented_edge J edge
    exact ⟨_,_,dir,D e,fun t ht => Or.inr (mem_iUnion.mpr ⟨e,t,ht,rfl⟩),
      fun l r i => Or.inl ⟨e,l,r,i,rfl,rfl⟩⟩

/-- Bajo las hipótesis faciales de Fáry existe una subdivisión rectilínea
finita en la que la cara dada es exterior y tiene exactamente el borde
transformado del ciclo original. -/
theorem exists_subdivision_with_chosen_face (draw : Drawing J p) {a : Plane}
    (outside : a ∉ drawingTrace J p)
    (front : frontier (connectedComponentIn (drawingTrace J p)ᶜ a) = boundaryTrace p c) :
    ∃ (f : Plane → Plane) (d : RectilinearSubdivision J p f),
      InjOn f (drawingTrace J p) ∧ ContinuousOn f (drawingTrace J p) ∧
      ∃ z ∉ drawingTrace d.graph (f ∘ Subtype.val),
        let R := connectedComponentIn (drawingTrace d.graph (f ∘ Subtype.val))ᶜ z
        ¬ Bornology.IsBounded R ∧ frontier R = f '' boundaryTrace p c := by
  obtain ⟨f,h⟩ := exists_polygonalExterior J c p outside front
  obtain ⟨d⟩ := h.subdivision draw
  refine ⟨f,d,h.injOn,h.continuousOn,?_⟩
  simpa only [d.trace] using h.exterior

end
end PlanarWL.Tutte.Fary
