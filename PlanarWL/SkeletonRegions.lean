import PlanarWL.DrawnCycleCut
import PlanarWL.SkeletonContacts

/-! Localización de los contactos en una cara de un subgrafo dibujado.
Sirve para un esqueleto arbitrario de las secciones 5 y 6. -/

namespace PlanarWL.Tutte

variable {V I : Type*} {G : SimpleGraph V} {K : SimpleGraph I} {p : V → ℝ × ℝ} {c : I ↪ V}

structure DrawnSkeleton (G : SimpleGraph V) (K : SimpleGraph I) (p : V → ℝ × ℝ) (c : I ↪ V) : Prop where
  draw : Drawing G p
  edges : ∀ {i j}, K.Adj i j → G.Adj (c i) (c j)

variable (d : DrawnSkeleton G K p c)
include d
local notation "T" => drawingTrace K (p ∘ c)

theorem DrawnSkeleton.off {v : V} (h : v ∉ Set.range c) : p v ∉ T := by
  rintro (⟨i,eq⟩ | ⟨i,j,e,inside⟩)
  · exact h ⟨i,d.draw.1 eq⟩
  · have ne (i : I) : p (c i) ≠ p v := fun eq => h ⟨i,d.draw.1 eq⟩
    exact no_vertex_in_edge d.draw (d.edges e) v (mem_openSegment_of_ne_left_right (ne _) (ne _) inside)

private theorem DrawnSkeleton.segment_off {x y : V} (edge : G.Adj x y)
    (es : ∀ i j, K.Adj i j → ¬(x=c i ∧ y=c j)) : openSegment ℝ (p x) (p y) ⊆ Tᶜ := by
  rintro z inz (⟨i,eq⟩ | ⟨i,j,link,h⟩)
  · change p (c i) = z at eq
    rw [← eq] at inz
    exact no_vertex_in_edge d.draw edge (c i) inz
  · have ne (k : I) : p (c k) ≠ z := fun eq => no_vertex_in_edge d.draw edge (c k) (eq ▸ inz)
    have disjoint := d.draw.2.2 _ _ _ _ edge (d.edges link) (es i j link) (es j i link.symm)
    exact Set.disjoint_left.mp disjoint inz (mem_openSegment_of_ne_left_right (ne _) (ne _) h)

theorem DrawnSkeleton.incident_segment {x y : V} (edge : G.Adj x y) (hx : x ∉ Set.range c) :
    openSegment ℝ (p x) (p y) ⊆ connectedComponentIn Tᶜ (p x) := by
  let E := openSegment ℝ (p x) (p y)
  have touch : p x ∈ closure E := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  have pre := (convex_openSegment (𝕜 := ℝ) (p x) (p y)).isPreconnected.subset_closure
    (Set.subset_insert (p x) E) (Set.insert_subset touch subset_closure)
  exact (Set.subset_insert _ _).trans (pre.subset_connectedComponentIn (Set.mem_insert _ _)
    (Set.insert_subset (d.off hx) (d.segment_off edge (fun i _ _ h => hx ⟨i,h.1.symm⟩))))

theorem DrawnSkeleton.patch_region {x y : {v // v ∉ Set.range c}} (h : (G.induce (Set.range c)ᶜ).Reachable x y) :
    p y ∈ connectedComponentIn Tᶜ (p x) := by
  have paths {u v : {a // a ∉ Set.range c}} (e : (G.induce (Set.range c)ᶜ).Adj u v) : JoinedIn Tᶜ (p u) (p v) :=
    JoinedIn.of_segment_subset ((openSegment_subset_iff_segment_subset (d.off u.property) (d.off v.property)).mp
      (d.segment_off e (fun i _ _ h => u.property ⟨i,h.1.symm⟩)))
  obtain ⟨w⟩ := h
  have joined {u v : {a // a ∉ Set.range c}} (w : (G.induce (Set.range c)ᶜ).Walk u v) : JoinedIn Tᶜ (p u) (p v) := by
    induction w with
    | @nil a => exact JoinedIn.refl (d.off a.property)
    | cons e _ ih => exact (paths e).trans ih
  obtain ⟨path,within⟩ := joined w
  have whole : Set.range path ⊆ Tᶜ := fun _ ⟨t,eq⟩ => eq ▸ within t
  exact (isConnected_range path.continuous).isPreconnected.subset_connectedComponentIn
    ⟨0,path.source⟩ whole ⟨1,path.target⟩

theorem DrawnSkeleton.contact_frontier (x : {v // v ∉ Set.range c}) {i : I}
    (h : c i ∈ contacts G (patchSet G (Set.range c) x)) : p (c i) ∈ frontier (connectedComponentIn Tᶜ (p x)) := by
  obtain ⟨_,v,⟨off,path⟩,edge⟩ := h
  let R := connectedComponentIn Tᶜ (p v)
  have closureR : p (c i) ∈ closure R := closure_mono (d.incident_segment edge off)
    (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))
  have on : p (c i) ∈ T := Or.inl ⟨i,rfl⟩
  have out : p (c i) ∉ R := fun h => connectedComponentIn_subset _ _ h on
  rw [connectedComponentIn_eq (d.patch_region path)]
  exact ⟨closureR,fun h => out (interior_subset h)⟩

theorem DrawnSkeleton.contact_of_range {F : Set V} (same : F=Set.range c) (x : {v // v ∉ F}) {i : I}
    (hit : c i ∈ contacts G (patchSet G F x)) : p (c i) ∈ frontier (connectedComponentIn Tᶜ (p x)) := by
  subst F
  exact d.contact_frontier x hit

theorem DrawnSkeleton.direct_region {a b : I} (nou : ¬K.Adj a b) (direct : G.Adj (c a) (c b)) :
    ∃ z ∉ T, p (c a) ∈ frontier (connectedComponentIn Tᶜ z) ∧ p (c b) ∈ frontier (connectedComponentIn Tᶜ z) ∧
      openSegment ℝ (p (c a)) (p (c b)) ⊆ connectedComponentIn Tᶜ z := by
    let E := openSegment ℝ (p (c a)) (p (c b))
    let z := (1/2:ℝ) • p (c a) + (1/2:ℝ) • p (c b)
    have inside : z ∈ E := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have off : E ⊆ Tᶜ := d.segment_off direct (fun i j e ⟨ai,bj⟩ =>
      nou (c.injective ai ▸ c.injective bj ▸ e))
    have region := (convex_openSegment (𝕜 := ℝ) (p (c a)) (p (c b))).isPreconnected.subset_connectedComponentIn inside off
    have border (i : I) (ht : p (c i) ∈ closure E) : p (c i) ∈ frontier (connectedComponentIn Tᶜ z) :=
      ⟨closure_mono region ht,fun int => connectedComponentIn_subset _ _ (interior_subset int) (Or.inl ⟨i,rfl⟩)⟩
    exact ⟨z,off inside,border a (segment_subset_closure_openSegment (left_mem_segment ℝ _ _)),
      border b (segment_subset_closure_openSegment (right_mem_segment ℝ _ _)),region⟩

/-- Dos clavos no adyacentes en el esqueleto que se contactan en el ambiente
pertenecen juntos a la frontera de una región, incluso para una arista directa. -/
theorem DrawnSkeleton.contact_cofacial {a b : I} (nou : ¬K.Adj a b)
    (h : SkeletonContact G (Set.range c) (c a) (c b)) :
    ∃ z ∉ T, p (c a) ∈ frontier (connectedComponentIn Tᶜ z) ∧ p (c b) ∈ frontier (connectedComponentIn Tᶜ z) := by
  obtain direct | ⟨u,v,first,path,last⟩ := h.2.2.2
  · obtain ⟨z,off,left,right,_⟩ := d.direct_region nou direct
    exact ⟨z,off,left,right⟩
  · refine ⟨p u,d.off u.property,d.contact_frontier u ?_,d.contact_frontier u ?_⟩
    · exact ⟨fun h => h.choose ⟨a,rfl⟩,u,⟨u.property,.refl _⟩,first.symm⟩
    · exact ⟨fun h => h.choose ⟨b,rfl⟩,v,⟨v.property,path⟩,last⟩

end PlanarWL.Tutte
