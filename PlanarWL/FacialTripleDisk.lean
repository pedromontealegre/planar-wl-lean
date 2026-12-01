import PlanarWL.TutteEmbedding
import PlanarWL.RegularTutte
import PlanarWL.PlaneFacialCycles

/-! Para aplicar el argumento de resortes a tres vértices cualesquiera de una
cara, se copia su ciclo exterior y se dejan radios solo en los vértices
marcados. El disco sigue siendo internamente 3-conexo. -/

namespace PlanarWL.Tutte

open Set
open scoped Classical
variable {V : Type} [Fintype V] {n : ℕ} [NeZero n]

/-- Copia exterior de un ciclo facial, con un radio en cada vértice de F. -/
def facialPinGraph (J : SimpleGraph V) (c : ZMod n ↪ V) (F : Finset V) :
    SimpleGraph (V ⊕ ZMod n) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inr i, .inr j => (polygonGraph n).Adj i j
    | .inl x, .inr i => x = c i ∧ x ∈ F
    | .inr i, .inl x => x = c i ∧ x ∈ F
  symm := by rintro (x | i) (y | j) h <;> first | exact h.symm | exact h
  loopless := by rintro (x | i) <;> first | exact J.loopless _ | exact (polygonGraph n).loopless _

private theorem pinGraph_internal (size : 3 ≤ n) {J : SimpleGraph V} (three : ThreeConnected J)
    (c : ZMod n ↪ V) (F : Finset V) (enough : 3 ≤ F.card) (onFace : ∀ x ∈ F, x ∈ range c) :
    InternallyThreeConnected (facialPinGraph J c F) (Function.Embedding.inr (α := V) (β := ZMod n)) := by
  classical
  have large := three.1
  refine ⟨by rw [Fintype.card_sum]; omega, ?_⟩
  intro D small
  let L := D.toLeft
  let R := D.toRight
  have budget : L.card + R.card ≤ 2 := Finset.card_toLeft_add_card_toRight.trans_le small
  have count : (L ∪ R.map c).card ≤ 2 := (Finset.card_union_le ..).trans (by simpa using budget)
  obtain ⟨a,mark,intact⟩ : ∃ a ∈ F, a ∉ L ∪ R.map c := by
    by_contra! lost
    have := Finset.card_le_card lost
    omega
  obtain ⟨r, pin⟩ := onFace a mark
  subst a
  have liveL : c r ∉ L := fun h => intact (Finset.mem_union_left _ h)
  have liveR : r ∉ R := fun h => intact (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h))
  let H := (facialPinGraph J c F).induce {t | t ∉ D}
  let left (x : {v // v ∉ L}) : {v // v ∉ D} := ⟨Sum.inl x,x.property ∘ Finset.mem_toLeft.mpr⟩
  let right (i : {v // v ∉ R}) : {v // v ∉ D} := ⟨Sum.inr i,i.property ∘ Finset.mem_toRight.mpr⟩
  let oldHom : (J.induce {x | x ∉ L}) →g H := ⟨left,fun e => e⟩
  let rimHom : ((polygonGraph n).induce {i | i ∉ R}) →g H := ⟨right,fun e => e⟩
  have oldToRim (x : {v // v ∉ L}) : H.Reachable (left x) (right ⟨r,liveR⟩) := by
    have path := (three.2 L (by omega) x ⟨c r,liveL⟩).map oldHom
    exact path.trans (SimpleGraph.Adj.reachable (show H.Adj (left ⟨c r,liveL⟩) (right ⟨r,liveR⟩) from ⟨rfl,mark⟩))
  by_cases few : R.card ≤ 1
  · left
    have reaches (v : {t | t ∉ D}) : H.Reachable v (right ⟨r,liveR⟩) := by
      obtain ⟨x|i,off⟩ := v
      · exact oldToRim ⟨x, off ∘ Finset.mem_toLeft.mp⟩
      · exact ((cycle_delete_one size _ (PolygonSeparation.step_adj size) R few)
          ⟨i,off ∘ Finset.mem_toRight.mp⟩ ⟨r,liveR⟩).map rimHom
    exact fun x y => (reaches x).trans (reaches y).symm
  · have empty : L = ∅ := Finset.card_eq_zero.mp (by omega)
    have bound : R.card ≤ D.card := Finset.card_toRight_le
    refine Or.inr ⟨by omega, ?_, ?_⟩
    · rintro (x|i) h
      · have hx : x ∈ L := Finset.mem_toLeft.mpr h
        simp [empty] at hx
      · exact ⟨i,rfl⟩
    · rintro ⟨x|i,off⟩
      · exact ⟨r,(right ⟨r,liveR⟩).property,oldToRim ⟨x,off ∘ Finset.mem_toLeft.mp⟩⟩
      · exact ⟨i,off,.refl _⟩

private theorem pinGraph_outer (size : 3 ≤ n) {J : SimpleGraph V} (c : ZMod n ↪ V) (F : Finset V)
    (step : ∀ i, J.Adj (c i) (c (i+1))) (outer : OuterCycle J c) (conn : J.Preconnected) :
    OuterCycle (facialPinGraph J c F) (Sum.inr : ZMod n → V ⊕ ZMod n) := by
  let K := facialPinGraph J c F
  let pin := Function.Embedding.inr (α := V) (β := ZMod n)
  obtain ⟨p,_,full,_,_,_⟩ := outerCycle_of_collar size J c step outer conn
  have sub : K ≤ collarGraph J (polygonGraph n) c := by
    rintro (x|i) (y|j) e <;> first | exact e | exact e.1
  have drawing : Drawing K p := restrict_drawing (G := K) (J := collarGraph J (polygonGraph n) c)
    (Function.Embedding.refl _) (fun e => sub e) full
  let old (x : V) : {a : V ⊕ ZMod n // a ∉ range pin} := ⟨Sum.inl x,by rintro ⟨_,eq⟩; exact Sum.inr_ne_inl eq⟩
  let hom : J →g K.induce (range pin)ᶜ := ⟨old,fun e => e⟩
  have onto : Function.Surjective old := by
    rintro ⟨x|i,h⟩
    · exact ⟨x,rfl⟩
    · exact (h ⟨i,rfl⟩).elim
  have part : (K.induce (range pin)ᶜ).Preconnected := by
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact (conn a b).map hom
  have rim (i : ZMod n) : K.Adj (pin i) (pin (i+1)) := PolygonSeparation.step_adj size i
  obtain ⟨z,off,_,front⟩ := face_of_nonseparating_cycle polygonJordan drawing size pin rim
    (fun _ _ h => h.2) part
  exact faryWithChosenFace size K pin rim p drawing z off front

/-- Los tres radios bastan para que la colocación armónica en el polígono
regular exterior sea inyectiva incluso entre los vértices del grafo original. -/
theorem facialPins_harmonicDrawing (tutte : BarycentricEmbedding) {J : SimpleGraph V}
    (three : ThreeConnected J) {p : V → ℝ × ℝ} (drawing : Drawing J p) {z : ℝ × ℝ}
    (off : z ∉ drawingTrace J p) (F : Finset V) (enough : 3 ≤ F.card)
    (boundary : ∀ x ∈ F, p x ∈ frontier (connectedComponentIn (drawingTrace J p)ᶜ z)) :
    ∃ f : Article.FacetCycle J,
      let K := facialPinGraph J f.corner F
      let pin := (Sum.inr : ZMod f.length → V ⊕ ZMod f.length)
      Drawing K (harmonicPolygon (uncolored K) pin) := by
  classical
  have orig := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = univ by ext; simp] at orig
  have conn := J.induceUnivIso.preconnected_iff.mp orig
  have del (a : V) : (J.induce {v | v ≠ a}).Preconnected := by
    have h := three.2 {a} (by simp)
    rwa [show {v : V | v ∉ ({a} : Finset V)} = {v | v ≠ a} by ext; simp] at h
  obtain ⟨f,face⟩ := planeFacialCycleTheorem J p drawing (by have := three.1; omega) conn del z off
  have onFace (x) (hx : x ∈ F) : x ∈ range f.corner := by
    apply Classical.byContradiction
    intro absent
    exact vertex_off_trace drawing f.step absent (face ▸ boundary x hx)
  have outer := faryWithChosenFace f.size J f.corner f.step p drawing z off face
  let K := facialPinGraph J f.corner F
  let pin := Function.Embedding.inr (α := V) (β := ZMod f.length)
  refine ⟨f,tutte f.size K pin (fun i => PolygonSeparation.step_adj f.size i)
    (pinGraph_outer f.size f.corner F f.step outer conn)
    (pinGraph_internal f.size three f.corner F enough onFace) _
    (harmonicPolygon_on_boundary pin pin.injective) ?_⟩
  exact fun x hx => degree_smul_of_transition K _ x (harmonicPolygon_mean (uncolored K) pin x hx)

end PlanarWL.Tutte
