import PlanarWL.OneColorLineCycles
import PlanarWL.OneColorCubic

/-! Los modelos rectificados de la figura 2 son los grafos de líneas
del cubo y del dodecaedro. Las dos biyecciones se comprueban en la
numeración concreta de Polyhedra. -/

namespace PlanarWL.Article
open Core

structure RectificationTable (s t : Solid) where
  left : Fin s.order → Fin t.order
  right : Fin s.order → Fin t.order
  edge : ∀ i, right i ∈ t.neighbors (left i)
  unique : ∀ i j, (left i=left j ∧ right i=right j) ∨ (left i=right j ∧ right i=left j) → i=j
  cover : ∀ a b, b ∈ t.neighbors a → ∃ i, (left i=a ∧ right i=b) ∨ (left i=b ∧ right i=a)
  adjacent : ∀ i j, j ∈ s.neighbors i ↔ i ≠ j ∧
    (left i=left j ∨ left i=right j ∨ right i=left j ∨ right i=right j)

namespace RectificationTable
variable {s t : Solid} (A : RectificationTable s t)

noncomputable def iso : s.graph ≃g t.graph.lineGraph := by
  let F (i : Fin s.order) : t.graph.edgeSet := ⟨s(A.left i,A.right i), A.edge i⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j h
      exact A.unique i j (Sym2.eq_iff.mp (congrArg Subtype.val h))
    · rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨i,h⟩ := A.cover a b he
        exact ⟨i,Subtype.ext (Sym2.eq_iff.mpr h)⟩
  refine ⟨Equiv.ofBijective _ bij,?_⟩
  intro i j
  change t.graph.lineGraph.Adj (F i) (F j) ↔ j ∈ s.neighbors i
  rw [SimpleGraph.lineGraph_adj_iff_exists,A.adjacent,bij.1.ne_iff]
  apply and_congr_right
  intro _
  change (∃ z, z ∈ s(A.left i,A.right i) ∧ z ∈ s(A.left j,A.right j)) ↔ _
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨z,(rfl|rfl),(h|h)⟩ <;> tauto
  · rintro (h|h|h|h)
    · exact ⟨_,Or.inl rfl,Or.inl h⟩
    · exact ⟨_,Or.inl rfl,Or.inr h⟩
    · exact ⟨_,Or.inr rfl,Or.inl h⟩
    · exact ⟨_,Or.inr rfl,Or.inr h⟩

end RectificationTable

noncomputable def lineCongr {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y} (e : K ≃g H) :
    K.lineGraph ≃g H.lineGraph where
  toEquiv := e.mapEdgeSet
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.lineGraph_adj_iff_exists,SimpleGraph.lineGraph_adj_iff_exists,e.mapEdgeSet.injective.ne_iff]
    have mem (v : X) (z : K.edgeSet) : e v ∈ (e.mapEdgeSet z).val ↔ v ∈ z.val := by
      change e v ∈ Sym2.map e z.val ↔ _
      rw [Sym2.mem_map]
      exact ⟨fun ⟨w,hw,eq⟩ => e.injective eq ▸ hw,fun h => ⟨v,h,rfl⟩⟩
    apply and_congr_right
    intro _
    refine ⟨?_,fun ⟨v,h,k⟩ => ⟨e v,(mem _ _).mpr h,(mem _ _).mpr k⟩⟩
    rintro ⟨w,h,k⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    exact ⟨v,(mem _ _).mp h,(mem _ _).mp k⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def cuboctahedronRectification : RectificationTable .cuboctahedron .cube where
  left := ![0,0,0,1,1,2,2,3,4,4,5,6]
  right := ![1,2,4,3,5,3,6,7,5,6,7,7]
  edge := by decide
  unique := by decide
  cover := by decide
  adjacent := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def icosidodecahedronRectification : RectificationTable .icosidodecahedron .dodecahedron where
  left := ![0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,9,10,11,12,13]
  right := ![8,9,10,9,11,16,10,12,14,12,16,17,8,13,15,11,15,19,13,14,18,17,18,19,14,15,16,17,18,19]
  edge := by decide
  unique := by decide
  cover := by decide
  adjacent := by decide

end PlanarWL.Article
