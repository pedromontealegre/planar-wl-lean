import PlanarWL.PlanePatch
import PlanarWL.FacialCycle

/-! Corte por un lado de una poligonal facial. El lado puede contener
varias componentes al borrar la frontera, o ser la región no acotada. -/

namespace PlanarWL.Tutte

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {p : V → ℝ × ℝ} {n : ℕ} [NeZero n]

/-- Se conservan todos los vértices del lado elegido y todos los vecinos
de sus vértices interiores. La región opuesta se puede elegir como cara
exterior del subgrafo recortado. -/
noncomputable def patchOfSide (jordan : PolygonJordan) (fary : FaryWithChosenFace)
    (draw : Drawing G.graph p) (size : 3 ≤ n) (c : ZMod n ↪ V) (edge : ∀ i, G.graph.Adj (c i) (c (i+1)))
    (F : Set V) (pins : Set.range c ⊆ F) (z : ℝ × ℝ)
    (free : ∀ v ∈ F, p v ∉ connectedComponentIn (boundaryTrace p c)ᶜ z) : PlanePatch G F := by
  let T := boundaryTrace p c
  let R := connectedComponentIn Tᶜ z
  let S : Set V := Set.range c ∪ p ⁻¹' R
  have inS (i) : c i ∈ S := Or.inl ⟨i,rfl⟩
  let rim : ZMod n ↪ S := ⟨fun i => ⟨c i,inS i⟩,fun _ _ h => c.injective (congrArg Subtype.val h)⟩
  have on (v : S) : v ∈ Set.range rim ↔ v.val ∈ Set.range c :=
    ⟨fun ⟨i,h⟩ => ⟨i,congrArg Subtype.val h⟩,fun ⟨i,h⟩ => ⟨i,Subtype.ext h⟩⟩
  let J := sideGraph G.graph c S
  have step (i) : J.Adj (rim i) (rim (i+1)) := ⟨edge i,Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩
  have drawn : Drawing J (fun x => p x.val) :=
    restrict_drawing (G := J) ⟨Subtype.val,Subtype.val_injective⟩ (fun h => h.1) draw
  have polygon : Drawing (polygonGraph n) (p ∘ c) := by
    apply restrict_drawing c _ draw
    rintro i j ⟨_,h|h⟩
    · exact h ▸ edge i
    · exact h ▸ (edge j).symm
  have other : ∃ w ∉ T, frontier (connectedComponentIn Tᶜ w)=T ∧ Disjoint R (connectedComponentIn Tᶜ w) := by
    obtain ⟨a,ha,b,hb,ab,fa,fb⟩ := jordan size (p ∘ c) polygon
    by_cases h : Disjoint R (connectedComponentIn Tᶜ a)
    · exact ⟨a,ha,fa,h⟩
    · obtain ⟨q,qr,qa⟩ := Set.not_disjoint_iff.mp h
      have eq : R = connectedComponentIn Tᶜ a := (connectedComponentIn_eq qr).trans (connectedComponentIn_eq qa).symm
      exact ⟨b,hb,fb,eq.symm ▸ ab⟩
  have outer : OuterCycle J rim := by
    obtain ⟨w,off,front,sep⟩ := other
    obtain ⟨clear,same⟩ := region_after_side draw edge S inS w off
      (fun x hx => Set.disjoint_left.mp sep (x.property.resolve_left hx))
    exact fary size J rim step _ drawn w clear (same ▸ front)
  refine { vertices := S, length := n, size := size, pin := rim, graph := J, step := step, outer := outer,
           marked := ?_, neighbors := ?_, adj := ?_ }
  · intro x
    rw [on]
    exact ⟨fun marked => x.property.resolve_right (free x marked),fun h => pins h⟩
  · intro x interior y xy
    have off := mt (on x).mpr interior
    by_cases hy : y ∈ Set.range c
    · exact Or.inl hy
    · have path : (G.graph.induce (Set.range c)ᶜ).Reachable ⟨x,off⟩ ⟨y,hy⟩ :=
        SimpleGraph.Adj.reachable xy
      apply Or.inr
      change p y ∈ connectedComponentIn Tᶜ z
      rw [connectedComponentIn_eq (show p x ∈ R from x.property.resolve_left off)]
      exact patch_in_region draw edge path
  · intro x y interior
    exact ⟨fun h => h.1,fun h => ⟨h,Or.inl (mt (on x).mpr interior)⟩⟩

omit [Fintype V] in
/-- Un ciclo inducido cuyo complemento es conexo delimita una cara del
dibujo: Jordan da un lado que no contiene ningún otro vértice ni arista. -/
theorem face_of_nonseparating_cycle {K : SimpleGraph V} (jordan : PolygonJordan) (draw : Drawing K p)
    (size : 3 ≤ n) (c : ZMod n ↪ V) (edges : ∀ i, K.Adj (c i) (c (i+1)))
    (chordless : ∀ i j, K.Adj (c i) (c j) → j=i+1 ∨ i=j+1)
    (connected : (K.induce (Set.range c)ᶜ).Preconnected) :
    ∃ z ∉ drawingTrace K p, connectedComponentIn (drawingTrace K p)ᶜ z=connectedComponentIn (boundaryTrace p c)ᶜ z ∧
      frontier (connectedComponentIn (drawingTrace K p)ᶜ z)=boundaryTrace p c := by
  let T := boundaryTrace p c
  have polygon : Drawing (polygonGraph n) (p ∘ c) := by
    apply restrict_drawing c _ draw
    rintro i j ⟨_,h|h⟩
    · exact h ▸ edges i
    · exact h ▸ (edges j).symm
  obtain ⟨a,ha,b,hb,sep,fa,fb⟩ := jordan size _ polygon
  let clear := fun z => ∀ x ∉ Set.range c, p x ∉ connectedComponentIn Tᶜ z
  have other : ∃ z ∉ T, frontier (connectedComponentIn Tᶜ z)=T ∧ clear z := by
    by_cases h : clear a
    · exact ⟨a,ha,fa,h⟩
    · simp only [clear,not_forall,Classical.not_imp,not_not] at h
      obtain ⟨x,hx,hxa⟩ := h
      refine ⟨b,hb,fb,fun y hy hyb => ?_⟩
      have path := patch_in_region draw edges (connected ⟨x,hx⟩ ⟨y,hy⟩)
      have hya : p y ∈ connectedComponentIn Tᶜ a := by rw [connectedComponentIn_eq hxa]; exact path
      exact Set.disjoint_left.mp sep hya hyb
  obtain ⟨z,hz,front,empty⟩ := other
  let S : Set V := Set.univ
  let J := sideGraph K c S
  have all (x y : S) : J.Adj x y ↔ K.Adj x.val y.val := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    by_cases a : x.val ∈ Set.range c
    · by_cases b : y.val ∈ Set.range c
      · obtain ⟨i,hi⟩ := a
        obtain ⟨j,hj⟩ := b
        rw [←hi,←hj] at h
        rcases chordless i j h with rfl|rfl
        · exact Or.inr (Or.inr ⟨i,Or.inl ⟨hi.symm,hj.symm⟩⟩)
        · exact Or.inr (Or.inr ⟨j,Or.inr ⟨hj.symm,hi.symm⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a
  let q (x : S) := p x
  have same : drawingTrace J q=drawingTrace K p := by
    ext w
    constructor
    · rintro (⟨v,rfl⟩|⟨x,y,e,seg⟩)
      · exact Or.inl ⟨v.val,rfl⟩
      · exact Or.inr ⟨x.val,y.val,(all x y).mp e,seg⟩
    · rintro (⟨v,rfl⟩|⟨x,y,e,seg⟩)
      · exact Or.inl ⟨⟨v,Set.mem_univ v⟩,rfl⟩
      · exact Or.inr ⟨⟨x,Set.mem_univ x⟩,⟨y,Set.mem_univ y⟩,(all _ _).mpr e,seg⟩
  obtain ⟨off,which⟩ := region_after_side draw edges S (fun _ => Set.mem_univ _) z hz (fun x h => empty x h)
  change z ∉ drawingTrace J q at off
  change connectedComponentIn (drawingTrace J q)ᶜ z=connectedComponentIn Tᶜ z at which
  rw [same] at off which
  exact ⟨z,off,which,which ▸ front⟩

end PlanarWL.Tutte
