import PlanarWL.FarySubdivision

/-! Reducción del enderezamiento global a la eliminación de un solo
vértice de grado dos en un dibujo rectilíneo. -/

namespace PlanarWL.Tutte.Fary

open Set
open PolygonSeparation (Plane)
open Mesh
open scoped Classical
noncomputable section

/-- El par de segmentos incidentes en `x` pasa a la cuerda entre `a`
y `b`. Cada otra arista también queda representada por su cuerda. -/
def StraightensBend {V : Type*} (G : SimpleGraph V) (q : V → Plane) (x a b : V)
    (h : Plane ≃ₜ Plane) : Prop :=
  h '' (segment ℝ (q a) (q x) ∪ segment ℝ (q x) (q b)) = segment ℝ (h (q a)) (h (q b)) ∧
  ∀ u v, G.Adj u v → u ≠ x → v ≠ x →
    h '' segment ℝ (q u) (q v) = segment ℝ (h (q u)) (h (q v))

/-- Enderezamiento de una arista quebrada con un solo vértice de grado
dos. El homeomorfismo lleva los dos tramos a la cuerda y conserva como
segmentos todas las demás aristas del dibujo. -/
def StraightenOneBend : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (q : V → Plane),
  Drawing G q → ∀ x a b : V, a ≠ b → ¬ G.Adj a b → (∀ y, G.Adj x y ↔ y=a ∨ y=b) →
    ∃ h : Plane ≃ₜ Plane, StraightensBend G q x a b h

variable {X : Type} [Fintype X] {J : SimpleGraph X} {p : X → Plane}
  {f : Plane → Plane}

private theorem interior_unique (draw : Drawing J p) (e d : Edge J) {t s : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : along J p d s = along J p e t) : d = e ∧ s=t := by
  have he := interior_param J p e ht
  rcases hs.1.eq_or_lt with zero|pos
  · rw [←zero,along,AffineMap.lineMap_apply_zero] at eq
    exact False.elim (no_vertex_in_edge draw e.property.1 _ (eq.symm ▸ he))
  rcases hs.2.eq_or_lt with one|small
  · rw [one,along,AffineMap.lineMap_apply_one] at eq
    exact False.elim (no_vertex_in_edge draw e.property.1 _ (eq.symm ▸ he))
  have hd := interior_param J p d ⟨pos,small⟩
  obtain rfl := edge_unique J p draw (eq ▸ hd) he
  exact ⟨rfl,AffineMap.lineMap_injective (k := ℝ) (draw.1.ne d.property.1.ne) eq⟩

private def mark (D : Cuts J p (f := f)) (e : Edge J) (t : ℝ) (ht : t ∈ (D e).cuts) :
    nodes J p D := ⟨along J p e t,Or.inr (mem_iUnion.mpr ⟨e,t,ht,rfl⟩)⟩

private theorem step_adj (draw : Drawing J p) (D : Cuts J p (f := f))
    (e : Edge J) {l r : ℝ} (lr : Consecutive (D e).cuts l r) :
    (mesh J p D draw).Adj (mark D e l lr.1) (mark D e r lr.2.1) :=
  Or.inl ⟨e,l,r,lr,rfl,rfl⟩

private theorem branches (draw : Drawing J p) (D : Cuts J p (f := f))
    (e : Edge J) {l t r : ℝ} (lt : Consecutive (D e).cuts l t) (tr : Consecutive (D e).cuts t r) :
    let x := mark D e t lt.2.1
    let a := mark D e l lt.1
    let b := mark D e r tr.2.1
    a ≠ b ∧ ¬ (mesh J p D draw).Adj a b ∧ ∀ y, (mesh J p D draw).Adj x y ↔ y=a ∨ y=b := by
  let x := mark D e t lt.2.1
  let a := mark D e l lt.1
  let b := mark D e r tr.2.1
  have inj := AffineMap.lineMap_injective (k := ℝ) (draw.1.ne e.property.1.ne)
  have ab : a ≠ b := fun eq => (lt.2.2.1.trans tr.2.2.1).ne (inj (congrArg Subtype.val eq))
  have inside : x.val ∈ openSegment ℝ a.val b.val := by
    change along J p e t ∈ openSegment ℝ (along J p e l) (along J p e r)
    rw [←image_openSegment ℝ (along J p e),openSegment_eq_Ioo (lt.2.2.1.trans tr.2.2.1)]
    exact ⟨_,⟨lt.2.2.1,tr.2.2.1⟩,rfl⟩
  have nonedge : ¬ (mesh J p D draw).Adj a b := fun adj =>
    no_vertex_in_edge (mesh_drawing J p D draw) adj x inside
  have off : x.val ∉ range p := by
    rintro ⟨v,eq⟩
    have ht : t ∈ Ioo (0:ℝ) 1 :=
      ⟨((D e).unit l lt.1).1.trans_lt lt.2.2.1,tr.2.2.1.trans_le ((D e).unit r tr.2.1).2⟩
    exact no_vertex_in_edge draw e.property.1 v (eq.symm ▸ interior_param J p e ht)
  obtain ⟨u,v,_,neighborhood⟩ := mesh_degree_two J p D draw x off
  have ha := (neighborhood a).mp (step_adj draw D e lt).symm
  have hb := (neighborhood b).mp (step_adj draw D e tr)
  refine ⟨ab,nonedge,fun y => (neighborhood y).trans ?_⟩
  change (y = u ∨ y = v) ↔ y = a ∨ y = b
  rcases ha with rfl|rfl <;> rcases hb with eq|eq
  · exact False.elim (ab eq.symm)
  · rw [eq]
  · rw [eq,or_comm]
  · exact False.elim (ab eq.symm)

private theorem homeomorph_exterior {T B : Set Plane} (h : Plane ≃ₜ Plane)
    (ext : ∃ z ∉ T, ¬ Bornology.IsBounded (connectedComponentIn Tᶜ z) ∧
      frontier (connectedComponentIn Tᶜ z) = B) :
    ∃ z ∉ h '' T, ¬ Bornology.IsBounded (connectedComponentIn (h '' T)ᶜ z) ∧
      frontier (connectedComponentIn (h '' T)ᶜ z) = h '' B := by
  obtain ⟨z,hz,ub,face⟩ := ext
  have compl : h '' Tᶜ = (h '' T)ᶜ := h.toEquiv.image_compl T
  have off : h z ∉ h '' T := fun ⟨w,hw,eq⟩ => hz (h.injective eq ▸ hw)
  have eq : h '' connectedComponentIn Tᶜ z = connectedComponentIn (h '' T)ᶜ (h z) := by
    apply Subset.antisymm
    · exact compl ▸ h.continuous.image_connectedComponentIn_subset hz
    · have back := h.symm.continuous.image_connectedComponentIn_subset (s := (h '' T)ᶜ) off
      have backSet : h.symm '' (h '' T)ᶜ = Tᶜ := by rw [←compl,image_image]; simp
      rw [backSet,h.symm_apply_apply] at back
      exact fun w hw => ⟨h.symm w,back (mem_image_of_mem _ hw),h.apply_symm_apply _⟩
  refine ⟨h z,off,?_,by rw [←eq,←h.image_frontier,face]⟩
  intro bounded
  apply ub
  rw [←eq] at bounded
  have compact := bounded.isCompact_closure.image h.symm.continuous
  apply compact.isBounded.subset
  intro w hw
  exact ⟨h w,subset_closure (mem_image_of_mem _ hw),h.symm_apply_apply _⟩

private theorem split_segment (e : Edge J) {l t r : ℝ} (lt : l ≤ t) (tr : t ≤ r) :
    segment ℝ (along J p e l) (along J p e r) =
      segment ℝ (along J p e l) (along J p e t) ∪ segment ℝ (along J p e t) (along J p e r) := by
  rw [closed_param J p e (lt.trans tr),closed_param J p e lt,closed_param J p e tr,
    ←image_union,Icc_union_Icc_eq_Icc lt tr]

private theorem erase_one (bend : StraightenOneBend) (draw : Drawing J p)
    (inj : InjOn f (drawingTrace J p)) (D : Cuts J p (f := f)) (e : Edge J)
    {t : ℝ} (ht : t ∈ (D e).cuts) (interior : t ∈ Ioo (0:ℝ) 1) :
    ∃ (h : Plane ≃ₜ Plane) (next : Cuts J p (f := h ∘ f)),
      (∑ d, (next d).cuts.card) < ∑ d, (D d).cuts.card := by
  classical
  letI : Fintype (nodes J p D) := (nodes_finite J p D).fintype
  obtain ⟨l,r,lt,tr⟩ := neighbors_of_cut (D e).zero (D e).one ht interior
  let x := mark D e t ht
  let a := mark D e l lt.1
  let b := mark D e r tr.2.1
  let G := mesh J p D draw
  let q : nodes J p D → Plane := f ∘ Subtype.val
  have drawing : Drawing G q := drawing_of_edge_images (mesh_drawing J p D draw)
    ((mesh_trace J p D draw).symm ▸ inj) (mesh_straight J p D draw)
  obtain ⟨ab,nonedge,neighbors⟩ := branches draw D e lt tr
  obtain ⟨h,joined,preserved⟩ := bend G q drawing x a b ab nonedge neighbors
  let keep (d : Edge J) := (D d).cuts.filter (fun s => ¬(d=e ∧ s=t))
  have mem {d : Edge J} {s : ℝ} : s ∈ keep d ↔ s ∈ (D d).cuts ∧ ¬(d=e ∧ s=t) := Finset.mem_filter
  have next (d : Edge J) {l' r' : ℝ} (adj : Consecutive (keep d) l' r') :
      let u := along J p d l'
      let v := along J p d r'
      (h ∘ f) '' segment ℝ u v = segment ℝ (h (f u)) (h (f v)) := by
    have lo := mem.mp adj.1
    have hi := mem.mp adj.2.1
    have lost (w : ℝ) (hw : w ∈ (D d).cuts) (between : w ∈ Ioo l' r') : d=e ∧ w=t := by
      exact Classical.byContradiction (fun no => adj.2.2.2 _ (mem.mpr ⟨hw,no⟩) between)
    by_cases spans : d=e ∧ t ∈ Ioo l' r'
    · obtain ⟨rfl,between⟩ := spans
      have left : Consecutive (D d).cuts l' t :=
        ⟨lo.1,ht,between.1,fun w hw rel => rel.2.ne ((lost w hw ⟨rel.1,rel.2.trans between.2⟩).2)⟩
      have right : Consecutive (D d).cuts t r' :=
        ⟨ht,hi.1,between.2,fun w hw rel => rel.1.ne' ((lost w hw ⟨between.1.trans rel.1,rel.2⟩).2)⟩
      obtain rfl := endpoints_unique left lt
      obtain rfl := starts_unique right tr
      change (fun s => h (f s)) '' segment ℝ (along J p d l') (along J p d r') = _
      rw [←image_image (g := h) (f := f),split_segment d between.1.le between.2.le,image_union,
        (D d).straight _ _ left,(D d).straight _ _ right]
      exact joined
    · have old : Consecutive (D d).cuts l' r' := ⟨lo.1,hi.1,adj.2.2.1,fun w hw h => by
        obtain ⟨eq,rfl⟩ := lost w hw h
        exact spans ⟨eq,h⟩⟩
      have distinct {s : ℝ} (hs : s ∈ keep d) : mark D d s (mem.mp hs).1 ≠ x := by
        intro eq
        exact (mem.mp hs).2 (interior_unique draw e d interior ((D d).unit _ (mem.mp hs).1) (congrArg Subtype.val eq))
      change (fun s => h (f s)) '' segment ℝ (along J p d l') (along J p d r') = _
      rw [←image_image (g := h) (f := f),(D d).straight _ _ old]
      exact preserved _ _ (step_adj draw D d old) (distinct adj.1) (distinct adj.2.1)
  refine ⟨h,fun d => ⟨keep d,mem.mpr ⟨(D d).zero,fun h => interior.1.ne h.2⟩,
    mem.mpr ⟨(D d).one,fun h => interior.2.ne' h.2⟩,fun s hs => (D d).unit _ (mem.mp hs).1,
    fun _ _ adj => next d adj⟩,?_⟩
  apply Finset.sum_lt_sum (fun d _ => Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨e,Finset.mem_univ _,Finset.card_lt_card ?_⟩
  exact Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨t,ht,fun h => (mem.mp h).2 ⟨rfl,rfl⟩⟩

variable {n : ℕ} {c : ZMod n → X}

private theorem straighten_cuts (bend : StraightenOneBend) (draw : Drawing J p)
    (steps : ∀ i, J.Adj (c i) (c (i+1))) (inj : InjOn f (drawingTrace J p)) (D : Cuts J p (f := f))
    (ext : ∃ z ∉ f '' drawingTrace J p, ¬ Bornology.IsBounded (connectedComponentIn (f '' drawingTrace J p)ᶜ z) ∧
      frontier (connectedComponentIn (f '' drawingTrace J p)ᶜ z) = f '' boundaryTrace p c) : OuterCycle J c := by
  classical
  generalize hn : (∑ d, (D d).cuts.card) = k
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases extra : ∃ (e : Edge J) (t : ℝ), t ∈ (D e).cuts ∧ t ∈ Ioo (0:ℝ) 1
    · obtain ⟨e,t,ht,interior⟩ := extra
      obtain ⟨h,next,less⟩ := erase_one bend draw inj D e ht interior
      have face := homeomorph_exterior h ext
      simp only [image_image] at face
      exact ih _ (hn ▸ less) (f := h ∘ f) (h.injective.injOn.comp inj (mapsTo_image _ _)) next face rfl
    · have line (e : Edge J) : f '' segment ℝ (p e.val.1) (p e.val.2) =
          segment ℝ (f (p e.val.1)) (f (p e.val.2)) := by
        have adj : Consecutive (D e).cuts 0 1 := ⟨(D e).zero,(D e).one,zero_lt_one,
          fun t ht between => extra ⟨e,t,ht,between⟩⟩
        simpa only [AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using (D e).straight 0 1 adj
      have edges (u v : X) (uv : J.Adj u v) : f '' segment ℝ (p u) (p v) = segment ℝ (f (p u)) (f (p v)) := by
        obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := oriented_edge J uv
        · exact line e
        · rw [segment_symm ℝ (p e.val.2) (p e.val.1),segment_symm ℝ (f (p e.val.2)) (f (p e.val.1))]
          exact line e
      obtain ⟨z,hz,unbounded,face⟩ := ext
      rw [image_drawingTrace edges] at hz unbounded face
      refine ⟨_,z,drawing_of_edge_images draw inj edges,hz,unbounded,face.trans ?_⟩
      simp only [boundaryTrace,image_iUnion,edges _ _ (steps _),Function.comp_apply]

/-- Para demostrar el resultado 2 basta eliminar un único vértice de grado
dos preservando el encaje plano. La inducción cuenta los cortes de todas
las aristas y mantiene la cara exterior en cada paso. -/
theorem faryWithChosenFace_of_straightenOneBend (bend : StraightenOneBend) : FaryWithChosenFace := by
  intro X _ n _ _ J c steps p draw a outside front
  obtain ⟨f,h⟩ := exists_polygonalExterior J c p outside front
  classical
  exact straighten_cuts bend draw steps h.injOn (fun e => (h.edgeCuts draw e).some) h.exterior

end
end PlanarWL.Tutte.Fary
