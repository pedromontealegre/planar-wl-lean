import PlanarWL.PlaneDualDeletion
import PlanarWL.PlaneVertexFaces
import PlanarWL.SubdivisionDisks

/-! Borrado en el dibujo y contracción en el dual de la sección 6.2.
Las clausuras de las caras originales cubren cada región del dibujo retenido.
Si las clausuras de dos caras distintas se tocan allí, sus contornos comparten una marca borrada. -/

namespace PlanarWL.Tutte

open Set PolygonSeparation
open scoped Classical

namespace DualDeletion

/-- Un conjunto conexo cubierto por una familia finita de cerrados enlaza
las piezas que toca mediante intersecciones dentro del propio conjunto. -/
private theorem chain_of_cover {X I : Type} [TopologicalSpace X] [Finite I] {S : Set X}
    (pre : IsPreconnected S) (C : I → Set X) (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ S, ∃ i, x ∈ C i) {step : I → I → Prop}
    (meet : ∀ x ∈ S, ∀ i j, x ∈ C i → x ∈ C j → i = j ∨ step i j)
    {i j : I} (start : (S ∩ C i).Nonempty) (stop : (S ∩ C j).Nonempty) :
    Relation.ReflTransGen step i j := by
  let A : Set I := {k | Relation.ReflTransGen step i k}
  let U (D : Set I) := ⋃ k ∈ D, C k
  have closedU (D : Set I) : IsClosed (U D) := D.toFinite.isClosed_biUnion (fun k _ => closed k)
  have memU {D : Set I} {x : X} : x ∈ U D ↔ ∃ k ∈ D, x ∈ C k := by simp [U]
  by_contra unreachable
  have all : S ⊆ U A ∪ U Aᶜ := by
    intro x hx
    obtain ⟨k,hk⟩ := cover x hx
    by_cases reach : k ∈ A
    · exact Or.inl (memU.mpr ⟨k,reach,hk⟩)
    · exact Or.inr (memU.mpr ⟨k,reach,hk⟩)
  obtain ⟨z,hz,zi⟩ := start
  obtain ⟨w,hw,wj⟩ := stop
  obtain ⟨x,hx,left,right⟩ := isPreconnected_closed_iff.mp pre _ _ (closedU A) (closedU Aᶜ) all
    ⟨z,hz,memU.mpr ⟨i,Relation.ReflTransGen.refl,zi⟩⟩ ⟨w,hw,memU.mpr ⟨j,unreachable,wj⟩⟩
  obtain ⟨a,ha,xa⟩ := memU.mp left
  obtain ⟨b,hb,xb⟩ := memU.mp right
  rcases meet x hx a b xa xb with rfl | ab
  · exact hb ha
  · exact hb (Relation.ReflTransGen.tail ha ab)

variable {B E F : Type} {K : SimpleGraph (B ⊕ E)} {p : B ⊕ E → Plane} {m : ℕ}

private theorem region_component (map : SubdivisionFaceMap K p m) (i : Fin m) :
    ∃ z ∉ drawingTrace K p, map.region i = connectedComponentIn (drawingTrace K p)ᶜ z := by
  let f := map.face i
  obtain ⟨z,off,region,_⟩ := map.side i (by have := f.two; omega : 3 ≤ f.length*2)
    f.rim f.rim_step f.rim_range
  exact ⟨z,off,region⟩

private theorem region_at (map : SubdivisionFaceMap K p m) {i : Fin m} {z : Plane} (hz : z ∈ map.region i) :
    map.region i = connectedComponentIn (drawingTrace K p)ᶜ z := by
  obtain ⟨u,_,eq⟩ := region_component map i
  exact eq.trans (connectedComponentIn_eq (eq ▸ hz))

private theorem region_clear (map : SubdivisionFaceMap K p m) (i : Fin m) :
    map.region i ⊆ (drawingTrace K p)ᶜ := by
  obtain ⟨z,_,eq⟩ := region_component map i
  rw [eq]
  exact connectedComponentIn_subset _ _

private theorem mem_of_mem_closure_component {D : Set Plane} (closed : IsClosed D) {z x : Plane}
    (off : x ∉ D) (touch : x ∈ closure (connectedComponentIn Dᶜ z)) :
    x ∈ connectedComponentIn Dᶜ z := by
  by_contra absent
  exact off (frontier_subset_trace closed z ⟨touch,fun h => absent (interior_subset h)⟩)

variable {keep : F ↪ E} {J : SimpleGraph (B ⊕ F)}
local notation "T" => drawingTrace J (p ∘ Sum.map id keep)

/-- Dos caras comparten una arista que se borró del dibujo. -/
def Across (map : SubdivisionFaceMap K p m) (keep : F ↪ E) (i j : Fin m) : Prop :=
  ∃ e ∉ range keep, (map.face i).OnRim (.inr e) ∧ (map.face j).OnRim (.inr e)

private theorem trace_subset
    (edges : ∀ a b, J.Adj a b ↔ K.Adj (Sum.map id keep a) (Sum.map id keep b)) :
    T ⊆ drawingTrace K p := by
  rintro y (⟨v,rfl⟩ | ⟨a,b,ab,on⟩)
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,_,(edges a b).mp ab,on⟩

/-- Fuera del dibujo retenido, todo punto de la traza original es una
marca borrada o un punto interior de una de sus dos semiaristas. -/
private theorem deleted_cell
    (corners : ∀ a b : B, ¬K.Adj (.inl a) (.inl b)) (marks : ∀ e f : E, ¬K.Adj (.inr e) (.inr f))
    (edges : ∀ a b, J.Adj a b ↔ K.Adj (Sum.map id keep a) (Sum.map id keep b))
    {x : Plane} (old : x ∈ drawingTrace K p) (free : x ∉ T) :
    ∃ e ∉ range keep, x = p (.inr e) ∨
      ∃ b, K.Adj (.inr e) (.inl b) ∧ x ∈ openSegment ℝ (p (.inr e)) (p (.inl b)) := by
  by_cases atVertex : x ∈ range p
  · obtain ⟨b | e,rfl⟩ := atVertex
    · exact (free (Or.inl ⟨.inl b,rfl⟩)).elim
    · refine ⟨e,?_,Or.inl rfl⟩
      rintro ⟨f,rfl⟩
      exact free (Or.inl ⟨.inr f,rfl⟩)
  obtain ⟨u,v,uv,on⟩ := old.resolve_left atVertex
  have half {e : E} {b : B} (ab : K.Adj (.inr e) (.inl b)) (hit : x ∈ segment ℝ (p (.inr e)) (p (.inl b))) :
      ∃ k ∉ range keep, x = p (.inr k) ∨
        ∃ a, K.Adj (.inr k) (.inl a) ∧ x ∈ openSegment ℝ (p (.inr k)) (p (.inl a)) := by
    refine ⟨e,?_,Or.inr ⟨b,ab,mem_openSegment_of_ne_left_right
      (fun h => atVertex ⟨_,h⟩) (fun h => atVertex ⟨_,h⟩) hit⟩⟩
    rintro ⟨f,rfl⟩
    exact free (Or.inr ⟨.inr f,.inl b,(edges _ _).mpr ab,hit⟩)
  cases u with
  | inl a =>
    cases v with
    | inl b => exact (corners a b uv).elim
    | inr e => exact half uv.symm (by rwa [segment_symm])
  | inr e =>
    cases v with
    | inl b => exact half uv on
    | inr f => exact (marks e f uv).elim

/-- Todas las caras cuya clausura contiene el punto comparten la misma
marca si el punto ha quedado libre por el borrado. -/
private theorem incident_at_deleted [Fintype B] [Fintype E] (map : SubdivisionFaceMap K p m) (draw : Drawing K p)
    {x : Plane} (old : x ∈ drawingTrace K p) {e : E}
    (whereOn : x = p (.inr e) ∨ ∃ b, K.Adj (.inr e) (.inl b) ∧ x ∈ openSegment ℝ (p (.inr e)) (p (.inl b))) :
    (∃ i, x ∈ closure (map.region i)) ∧
      ∀ i, x ∈ closure (map.region i) → (map.face i).OnRim (.inr e) := by
  have front (i : Fin m) (touch : x ∈ closure (map.region i)) : x ∈ frontier (map.region i) :=
    ⟨touch,fun h => region_clear map i (interior_subset h) old⟩
  rcases whereOn with rfl | ⟨b,edge,inside⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun i => (map.face i).OnRim (.inr e)).card by
      rw [map.twice]; decide)
    have rim := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i,((map.boundary i _).mpr rim).1⟩,fun j touch => (map.boundary j _).mp (front j touch)⟩
  · obtain ⟨u,hu,_,_,hit,_⟩ := incident_components_of_flat old (flat_edge draw edge inside)
    obtain ⟨i,eq⟩ := map.complete u hu
    refine ⟨⟨i,eq ▸ hit.1⟩,?_⟩
    intro j touch
    obtain ⟨v,_,atV⟩ := region_component map j
    apply (map.boundary j _).mp
    rw [atV]
    exact PlaneEuler.entire_border_edge draw edge inside (atV ▸ front j touch) (left_mem_segment ℝ _ _)

/-- Las clausuras de las caras cubren el complemento del dibujo retenido.
Si dos caras distintas se tocan allí, comparten una arista borrada. -/
private theorem faces_at [Fintype B] [Fintype E] (map : SubdivisionFaceMap K p m) (draw : Drawing K p)
    (corners : ∀ a b : B, ¬K.Adj (.inl a) (.inl b)) (marks : ∀ e f : E, ¬K.Adj (.inr e) (.inr f))
    (edges : ∀ a b, J.Adj a b ↔ K.Adj (Sum.map id keep a) (Sum.map id keep b))
    {x : Plane} (free : x ∉ T) :
    (∃ i, x ∈ closure (map.region i)) ∧
      ∀ i j, x ∈ closure (map.region i) → x ∈ closure (map.region j) → i = j ∨ Across map keep i j := by
  by_cases old : x ∈ drawingTrace K p
  · obtain ⟨e,gone,whereOn⟩ := deleted_cell corners marks edges old free
    obtain ⟨cover,incident⟩ := incident_at_deleted map draw old whereOn
    exact ⟨cover,fun i j hi hj => Or.inr ⟨e,gone,incident i hi,incident j hj⟩⟩
  · obtain ⟨k,eq⟩ := map.complete x old
    have unique (i) (h : x ∈ closure (map.region i)) : map.region i = connectedComponentIn (drawingTrace K p)ᶜ x := by
      obtain ⟨z,_,reg⟩ := region_component map i
      apply region_at map
      rw [reg] at h ⊢
      exact mem_of_mem_closure_component (Fary.trace_closed K p) old h
    exact ⟨⟨k,subset_closure (eq ▸ mem_connectedComponentIn old)⟩,
      fun i j hi hj => Or.inl (map.region_injective ((unique i hi).trans (unique j hj).symm))⟩

/-- La marca de una arista borrada queda fuera del dibujo retenido,
también cuando hay otros caminos con los mismos extremos. -/
private theorem deleted_mark_free (draw : Drawing K p)
    (edges : ∀ a b, J.Adj a b ↔ K.Adj (Sum.map id keep a) (Sum.map id keep b))
    {e : E} (gone : e ∉ range keep) : p (.inr e) ∉ T := by
  have absent (v : B ⊕ F) : Sum.map id keep v ≠ .inr e := by
    cases v with
    | inl b => exact Sum.noConfusion
    | inr f => exact fun h => gone ⟨f,Sum.inr.inj h⟩
  rintro (⟨v,eq⟩ | ⟨a,b,ab,on⟩)
  · exact absent v (draw.1 eq)
  · exact no_vertex_in_edge draw ((edges a b).mp ab) (.inr e) (mem_openSegment_of_ne_left_right
      (fun eq => absent a (draw.1 eq)) (fun eq => absent b (draw.1 eq)) on)

/-- Cada paso por una marca borrada fusiona las dos caras incidentes.
Una cadena completa queda en una sola región del dibujo retenido. -/
theorem same_region_of_chain [Fintype B] [Fintype F] (map : SubdivisionFaceMap K p m) (draw : Drawing K p)
    (edges : ∀ a b, J.Adj a b ↔ K.Adj (Sum.map id keep a) (Sum.map id keep b))
    {i j : Fin m} {z w : Plane} (zi : z ∈ map.region i) (wj : w ∈ map.region j)
    (path : Relation.ReflTransGen (Across map keep) i j) :
    connectedComponentIn Tᶜ z = connectedComponentIn Tᶜ w := by
  choose point _ base using region_component map
  let R (a : Fin m) := connectedComponentIn Tᶜ (point a)
  have sub (a : Fin m) : map.region a ⊆ R a := by
    rw [base a]
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr (trace_subset edges))
  have touch {a : Fin m} {e : E} (gone : e ∉ range keep) (rim : (map.face a).OnRim (.inr e)) :
      p (.inr e) ∈ R a :=
    mem_of_mem_closure_component (Fary.trace_closed _ _) (deleted_mark_free draw edges gone)
      (closure_mono (sub a) ((map.boundary a _).mpr rim).1)
  have merge {a b} (step : Across map keep a b) : R a = R b := by
    obtain ⟨e,gone,left,right⟩ := step
    exact (connectedComponentIn_eq (touch gone left)).trans (connectedComponentIn_eq (touch gone right)).symm
  have equal : R i = R j := by
    clear wj
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (merge step)
  exact (connectedComponentIn_eq (sub i zi)).symm.trans (equal.trans (connectedComponentIn_eq (sub j wj)))

end DualDeletion

open DualDeletion

/-- Resultado 13. Dos caras en una misma región tras el borrado están
unidas en el dual por una cadena de aristas borradas. -/
theorem planeDualDeletion : PlaneDualDeletion := by
  intro B E F _ _ _ K p draw corners marks _ m map keep J _ edges T i j z w zi wj same
  let S := connectedComponentIn Tᶜ z
  have faces (x : Plane) (hx : x ∈ S) := faces_at map draw corners marks edges (connectedComponentIn_subset _ _ hx)
  have clear (a : Fin m) : map.region a ⊆ Tᶜ := (region_clear map a).trans (compl_subset_compl.mpr (trace_subset edges))
  apply chain_of_cover (S := S) (step := Across map keep) isPreconnected_connectedComponentIn
    (fun a => closure (map.region a)) (fun _ => isClosed_closure) (fun x hx => (faces x hx).1)
    (fun x hx => (faces x hx).2)
  · exact ⟨z,mem_connectedComponentIn (clear i zi),subset_closure zi⟩
  · refine ⟨w,?_,subset_closure wj⟩
    change w ∈ connectedComponentIn Tᶜ z
    rw [same]
    exact mem_connectedComponentIn (clear j wj)

end PlanarWL.Tutte
