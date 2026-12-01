import PlanarWL.PolytopeFacetCycles
import PlanarWL.PlaneFaceIncidence

/-! El ciclo inducido de una faceta, con una marca en cada arista, sigue
siendo un ciclo inducido y no separador en la subdivisión. Jordan identifica
un lado vacío en el dibujo dado, incluso si las marcas forman recodos. -/

namespace PlanarWL.Article.Polytope

open Set Tutte
open scoped Classical
noncomputable section
variable {B : Type} {J : SimpleGraph B} {X : B → Vec}

abbrev Mark (J : SimpleGraph B) := J.edgeSet × Fin 1
abbrev Node (J : SimpleGraph B) := B ⊕ Mark J

def edgeMark {a b : B} (e : J.Adj a b) : Mark J := (⟨s(a,b),e⟩,0)

theorem subdivision_parts (J : SimpleGraph B) : SubdivisionParts (subdivision J 1) := by
  refine ⟨fun _ _ h => (by decide : (1 : ℕ) ≠ 0) h.1,fun _ _ h => h,?_⟩
  intro m
  obtain ⟨a,b,ends⟩ : ∃ a b, m.1.val = s(a,b) := Sym2.inductionOn m.1.val fun a b => ⟨a,b,rfl⟩
  have edge : J.Adj a b := (show s(a,b) ∈ J.edgeSet from ends ▸ m.1.property)
  exact ⟨a,b,edge.ne,fun v => by change v ∈ m.1.val ↔ _; rw [ends,Sym2.mem_iff]⟩

def fullCycle (f : SubdivisionBoundary (subdivision J 1)) : FacetCycle (subdivision J 1) :=
  ⟨f.length*2,by have := f.two; omega,f.rim,f.rim_step⟩

theorem rim_chordless (f : SubdivisionBoundary (subdivision J 1)) (i j : ZMod (f.length*2))
    (edge : (subdivision J 1).Adj (f.rim i) (f.rim j)) : j=i+1 ∨ i=j+1 := by
  have atMark {s t : ZMod (f.length*2)} {m : Mark J} (eq : f.rim s = .inr m)
      (adj : (subdivision J 1).Adj (f.rim s) (f.rim t)) : t=s+1 ∨ s=t+1 := by
    rcases (subdivision_parts J).neighbors_on_cycle (fullCycle f) eq (eq ▸ adj) with prev|next
    · right
      rw [f.rim.injective prev,sub_add_cancel]
    · exact Or.inl (f.rim.injective next)
  cases hi : f.rim i with
  | inr m => exact atMark hi edge
  | inl a =>
    cases hj : f.rim j with
    | inr m => exact (atMark hj edge.symm).symm
    | inl b => exact ((subdivision_parts J).corners a b (hi ▸ hj ▸ edge)).elim

/-- Un contorno de la subdivisión junto con la identificación de todas sus
esquinas y de todas sus marcas en el grafo original. -/
structure MarkedBoundary (J : SimpleGraph B) (C : Set B) where
  face : SubdivisionBoundary (subdivision J 1)
  corners : range face.corner = C
  marks : ∀ {a b : B} (ab : J.Adj a b), edgeMark ab ∈ range face.middle ↔ a ∈ C ∧ b ∈ C

private theorem mark_injective {n : ℕ} [NeZero n] (size : 3 ≤ n) (c : ZMod n ↪ B)
    (edges : ∀ i, J.Adj (c i) (c (i+1))) : Function.Injective (fun i => edgeMark (edges i)) := by
  intro i j eq
  have ends := congrArg (fun m : Mark J => m.1.val) eq
  change s(c i,c (i+1)) = s(c j,c (j+1)) at ends
  rcases Sym2.eq_iff.mp ends with same|rev
  · exact c.injective same.1
  · have next := c.injective rev.2
    have prev := c.injective rev.1
    exact (prev_ne_next size i (by rw [← next] at prev; linear_combination prev)).elim

theorem Support.markedBoundary [Fintype B] (F : Support X) (P : Skeleton J X)
    (size : 3 ≤ Fintype.card F.corners) : Nonempty (MarkedBoundary J F.corners) := by
  obtain ⟨n,instanceN,sizeN,c,ran,step,chordless⟩ := F.cycle P size
  letI : NeZero n := instanceN
  let f : SubdivisionBoundary (subdivision J 1) := {
    length := n
    two := by omega
    corner := c
    middle := ⟨fun i => edgeMark (step i),mark_injective sizeN c step⟩
    incidences := fun i => ⟨Sym2.mem_mk_left ..,Sym2.mem_mk_right ..⟩ }
  refine ⟨⟨f,ran,?_⟩⟩
  intro a b ab
  rw [←ran]
  constructor
  · rintro ⟨i,hi⟩
    have ends : s(c i,c (i+1)) = s(a,b) := congrArg (fun m : Mark J => m.1.val) hi
    rcases Sym2.eq_iff.mp ends with eq|eq
    · exact ⟨⟨i,eq.1⟩,⟨i+1,eq.2⟩⟩
    · exact ⟨⟨i+1,eq.2⟩,⟨i,eq.1⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    rcases chordless i j ab with same|same
    · subst j
      exact ⟨i,rfl⟩
    · subst i
      exact ⟨j,Prod.ext (Subtype.ext (Sym2.eq_swap ..)) rfl⟩

theorem MarkedBoundary.complement_connected {C : Set B} (M : MarkedBoundary J C)
    (conn : (J.induce Cᶜ).Preconnected) : ((subdivision J 1).induce (range M.face.rim)ᶜ).Preconnected := by
  let K := subdivision J 1
  let O : Set B := Cᶜ
  let D := (range M.face.rim)ᶜ
  let H := K.induce D
  have old (a : B) : (.inl a : Node J) ∈ D ↔ a ∉ C := by
    change _ ∉ range M.face.rim ↔ _
    rw [M.face.rim_range]
    change a ∉ range M.face.corner ↔ a ∉ C
    rw [M.corners]
  have mark {a b} (ab : J.Adj a b) : (.inr (edgeMark ab) : Node J) ∈ D ↔ ¬ (a ∈ C ∧ b ∈ C) := by
    change _ ∉ range M.face.rim ↔ _
    exact not_congr ((M.face.rim_range _).trans (M.marks ab))
  let corner (a : O) : D := ⟨.inl a.val,(old a).mpr a.property⟩
  have join (u v : O) : H.Reachable (corner u) (corner v) := by
    have path := ((J.induce Cᶜ).reachable_iff_reflTransGen _ _).mp (conn u v)
    induction path with
    | refl => exact .refl _
    | @tail x y _ edge ih =>
      let ab : J.Adj x.val y.val := edge
      let m : D := ⟨.inr (edgeMark ab),(mark ab).mpr (fun h => x.property h.1)⟩
      exact ih.trans ((SimpleGraph.Adj.reachable (show H.Adj (corner x) m from Sym2.mem_mk_left ..)).trans
        (SimpleGraph.Adj.reachable (show H.Adj m (corner y) from Sym2.mem_mk_right ..)))
  have attach (v : D) : ∃ a : O, H.Reachable v (corner a) := by
    obtain ⟨a|m,hv⟩ := v
    · exact ⟨⟨a,(old a).mp hv⟩,.refl _⟩
    obtain ⟨a,b,ends⟩ : ∃ a b, m.1.val=s(a,b) := Sym2.inductionOn m.1.val fun a b => ⟨a,b,rfl⟩
    have ab : J.Adj a b := (show s(a,b) ∈ J.edgeSet from ends ▸ m.1.property)
    have eq : m = edgeMark ab := Prod.ext (Subtype.ext ends) (Subsingleton.elim ..)
    have outside := (mark ab).mp (eq ▸ hv)
    by_cases ha : a ∈ C
    · have hb : b ∉ C := fun hit => outside ⟨ha,hit⟩
      exact ⟨⟨b,hb⟩,SimpleGraph.Adj.reachable (show H.Adj ⟨.inr m,hv⟩ (corner ⟨b,hb⟩) from (show b ∈ m.1.val from ends ▸ Sym2.mem_mk_right ..))⟩
    · exact ⟨⟨a,ha⟩,SimpleGraph.Adj.reachable (show H.Adj ⟨.inr m,hv⟩ (corner ⟨a,ha⟩) from (show a ∈ m.1.val from ends ▸ Sym2.mem_mk_left ..))⟩
  intro x y
  obtain ⟨a,xa⟩ := attach x
  obtain ⟨b,yb⟩ := attach y
  exact xa.trans ((join a b).trans yb.symm)

theorem corner_on_trace {q : Node J → ℝ × ℝ} (draw : Drawing (subdivision J 1) q)
    (f : SubdivisionBoundary (subdivision J 1)) (v : B) :
    q (.inl v) ∈ boundaryTrace q f.rim ↔ v ∈ range f.corner := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra off
    exact vertex_off_trace draw f.rim_step (fun on => off ((f.rim_range (.inl v)).mp on)) h
  · obtain ⟨i,eq⟩ := (f.rim_range (.inl v)).mpr h
    exact eq ▸ mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩

/-- En el dibujo dado cada faceta es la frontera de una región.
Su frontera contiene cada semiarista de una esquina a una marca de la faceta. -/
theorem Support.drawing_face [Fintype B] (F : Support X) (P : Skeleton J X)
    (size : 3 ≤ Fintype.card F.corners) {q : Node J → ℝ × ℝ} (draw : Drawing (subdivision J 1) q) :
    ∃ z ∉ drawingTrace (subdivision J 1) q,
      (∀ v, q (.inl v) ∈ frontier (connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z) ↔ v ∈ F.corners) ∧
      ∀ {a b : B} (ab : J.Adj a b), a ∈ F.corners → b ∈ F.corners →
        segment ℝ (q (.inr (edgeMark ab))) (q (.inl a)) ⊆ frontier (connectedComponentIn (drawingTrace (subdivision J 1) q)ᶜ z) := by
  obtain ⟨M⟩ := F.markedBoundary P size
  let f := M.face
  obtain ⟨z,off,_,front⟩ := face_of_nonseparating_cycle polygonJordan draw (fullCycle f).size
    f.rim f.rim_step (rim_chordless f) (M.complement_connected (F.complement_connected P))
  refine ⟨z,off,fun v => ?_,fun {a b} ab ha hb => ?_⟩
  · rw [front]
    exact (corner_on_trace draw f v).trans (Set.ext_iff.mp M.corners v)
  · rw [front]
    exact (subdivision_parts J).incident_segment (fullCycle f) q ((f.rim_range _).mpr ((M.marks ab).mpr ⟨ha,hb⟩))
      (show (subdivision J 1).Adj (.inr (edgeMark ab)) (.inl a) from Sym2.mem_mk_left ..)

end
end PlanarWL.Article.Polytope
