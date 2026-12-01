import PlanarWL.OneColorBipartiteMinor
import PlanarWL.OneColorPlatonic
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Reconstrucción por incidencia entre esquinas y triángulos en el lema 17.
La exclusión de K₃,₃ separa vértices cúbicos con el mismo conjunto de vecinos. -/

namespace PlanarWL.Article
open Core
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V}

abbrev TriangleOf {X : Type} (K : SimpleGraph X) := {S : Finset X // K.IsNClique 3 S}

namespace TriangleOf
variable {X : Type} {K : SimpleGraph X}

theorem third_unique (t : TriangleOf K) {a b : X} (ha : a ∈ t.val) (hb : b ∈ t.val) (ab : a ≠ b) :
    ∃! c, c ∈ t.val ∧ c ≠ a ∧ c ≠ b := by
  classical
  have size : ((t.val.erase a).erase b).card=1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha,t.property.card_eq]
  obtain ⟨c,h⟩ := Finset.card_eq_one.mp size
  have iff (x : X) : x=c ↔ x ∈ t.val ∧ x ≠ a ∧ x ≠ b := by
    have eq : x ∈ (t.val.erase a).erase b ↔ x ∈ ({c} : Finset X) := h ▸ Iff.rfl
    simpa only [Finset.mem_erase,Finset.mem_singleton,and_left_comm,and_comm,and_assoc] using eq.symm
  exact ⟨c,(iff _).mp rfl,fun x hx => (iff _).mpr hx⟩

theorem eq_triple [DecidableEq X] (t : TriangleOf K) {a b c : X} (ha : a ∈ t.val) (hb : b ∈ t.val) (hc : c ∈ t.val)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : t.val = {a,b,c} := by
  classical
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro v h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.elim (fun e => e ▸ ha) (fun h => h.elim (fun e => e ▸ hb) (fun e => e ▸ hc))
  · simp [t.property.card_eq,ab,ac,bc]

end TriangleOf

namespace CubicSide
variable (d : CubicSide J)

noncomputable def triangle (l : d.Low) : TriangleOf d.aux :=
  ⟨Finset.univ.map (d.corners l),by
    constructor
    · rintro x hx y hy ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
      exact d.corners_link l (fun eq => ne (congrArg _ eq))
    · simp⟩

theorem in_triangle (l : d.Low) (a : d.High) : a ∈ (d.triangle l).val ↔ J.Adj l.val a.val := by
  change _ ∈ Finset.univ.map _ ↔ _
  simpa only [Finset.mem_map,Finset.mem_univ,true_and] using d.mem_corners l a

theorem triangle_injective (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) : Function.Injective d.triangle := by
  classical
  intro l m eq
  by_contra ne
  let F := J.neighborSet l.val
  have equal (x : V) : J.Adj l.val x ↔ J.Adj m.val x := by
    by_cases hx : d.small x
    · exact iff_of_false (fun h => (d.opposite h).mp l.property hx) (fun h => (d.opposite h).mp m.property hx)
    · let a : d.High := ⟨x,hx⟩
      rw [←show a.val=x from rfl,←d.in_triangle,eq,d.in_triangle]
  have ml : m.val ∉ F := fun edge => (d.opposite (show J.Adj l.val m.val from edge)).mp l.property m.property
  let u : {v // v ∉ F} := ⟨l.val,J.loopless _⟩
  let v : {v // v ∉ F} := ⟨m.val,ml⟩
  have isolated {w : {v // v ∉ F}} (h : ∀ z, J.Adj w.val z → z ∈ F) {z : {v // v ∉ F}}
      (path : (J.induce Fᶜ).Reachable w z) : w=z := by
    obtain ⟨p⟩ := path
    cases p with
    | nil => rfl
    | @cons _ y _ edge tail => exact (y.property (h y.val edge)).elim
  have left {z} (p : (J.induce Fᶜ).Reachable u z) := isolated (w:=u) (fun _ h => h) p
  have right {z} (p : (J.induce Fᶜ).Reachable v z) := isolated (w:=v) (fun x h => (equal x).mpr h) p
  have apart : ¬ (J.induce Fᶜ).Reachable u v := fun p => ne (Subtype.ext (congrArg (fun w : {x // x ∉ F} => w.val) (left p)))
  have full (w : {v // v ∉ F}) (adj : ∀ a ∈ F, J.Adj w.val a) : F ⊆ contacts J (patchSet J F w) :=
    fun a ha => ⟨fun h => h.choose ha,w.val,⟨w.property,.refl _⟩,adj a ha⟩
  have excludes := forbidsK33_of_bipartiteMinorEdgeBound (bipartiteMinorEdgeBound_of_euler planarMinorClosure Tutte.planeSubdivisionFaces) J pl
  have cover := two_full_patches_cover (d.one.threeConnected d.connected dense) (fun model => excludes (contact_minor model))
    apart (full u fun _ h => h) (full v fun a h => (equal a).mp h)
  let a := d.corners l 0
  have sub : J.neighborFinset a.val ⊆ {l.val,m.val} := by
    intro z hz
    have az := (J.mem_neighborFinset _ _).mp hz
    have small : d.small z := (d.opposite az.symm).mpr a.property
    have off : z ∉ F := fun h => (d.opposite (show J.Adj l.val z from h)).mp l.property small
    rcases cover ⟨z,off⟩ with p|p
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val (left p)).symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val (right p)).symm))
  have bound := Finset.card_le_card sub
  rw [J.card_neighborFinset_eq_degree] at bound
  have cap := Finset.card_insert_le l.val {m.val}
  rw [Finset.card_singleton] at cap
  have := dense a.val
  omega

/-- Los centros de una arista se inyectan en los vecinos comunes de sus
extremos por la tercera esquina del triángulo. -/
noncomputable def thirdEmbedding (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) {a b : d.High} (ab : d.aux.Adj a b) :
    {l : d.Low // J.Adj a.val l.val ∧ J.Adj l.val b.val} ↪ d.aux.commonNeighbors a b := by
  classical
  let L := {l : d.Low // J.Adj a.val l.val ∧ J.Adj l.val b.val}
  have ha (l : L) := (d.in_triangle l.val a).mpr l.property.1.symm
  have hb (l : L) := (d.in_triangle l.val b).mpr l.property.2
  let other (l : L) := ((d.triangle l.val).third_unique (ha l) (hb l) ab.1).exists.choose
  have spec (l : L) := ((d.triangle l.val).third_unique (ha l) (hb l) ab.1).exists.choose_spec
  let f (l : L) : d.aux.commonNeighbors a b := ⟨other l,(d.triangle l.val).property.isClique
    (ha l) (spec l).1 (spec l).2.1.symm,(d.triangle l.val).property.isClique (hb l) (spec l).1 (spec l).2.2.symm⟩
  refine ⟨f,fun l m h => Subtype.ext (d.triangle_injective pl dense (Subtype.ext ?_))⟩
  have eq : other l=other m := congrArg Subtype.val h
  have line (z : L) : (d.triangle z.val).val = {a,b,other z} := (d.triangle z.val).eq_triple (ha z) (hb z) (spec z).1 ab.1 (spec z).2.1.symm (spec z).2.2.symm
  rw [line l,line m,eq]

theorem third_mem (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) {a b : d.High} (ab : d.aux.Adj a b)
    (l : {l : d.Low // J.Adj a.val l.val ∧ J.Adj l.val b.val}) :
    (d.thirdEmbedding pl dense ab l).val ∈ (d.triangle l.val).val :=
  ((d.triangle l.val).third_unique ((d.in_triangle _ _).mpr l.property.1.symm)
    ((d.in_triangle _ _).mpr l.property.2) ab.1).exists.choose_spec.1

theorem two_triangles (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) {a b : d.High} (ab : d.aux.Adj a b) :
    2 ≤ Fintype.card (d.aux.commonNeighbors a b) :=
  (d.two_centers pl dense ab).trans (Fintype.card_le_of_embedding (d.thirdEmbedding pl dense ab))

theorem auxiliary_solids (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v) :
    Nonempty (Solid.tetrahedron.graph ≃g d.aux) ∨ Nonempty (Solid.octahedron.graph ≃g d.aux) ∨
    Nonempty (Solid.icosahedron.graph ≃g d.aux) := by
  obtain ⟨a,b,ab,_⟩ := d.aux_one
  have ge := (d.two_triangles pl dense ab).trans_lt ab.card_commonNeighbors_lt_degree
  have reg x := d.aux_hom.regular x a
  have floor x : 3 ≤ d.aux.degree x := (reg x).symm ▸ ge
  have plane := d.aux_planar pl dense
  obtain ⟨_,_,ub,_,_⟩ := d.aux_hom.short_face plane d.aux_connected floor
  rcases (show d.aux.degree a=3 ∨ d.aux.degree a=4 ∨ d.aux.degree a=5 from by have := ub a; omega) with k|k|k
  · exact Or.inl (tetrahedron_of_cubic_triangle d.aux_one d.aux_connected d.aux_hom (fun x => (reg x).trans k) d.aux_triangle)
  · have deg x := (reg x).trans k
    have c := common_count_four_five d.aux_one d.aux_connected d.aux_hom plane ab deg (Or.inl rfl)
    have lb := d.two_triangles pl dense ab
    exact Or.inr (Or.inl (octahedron_of_two_triangles d.aux_one d.aux_connected d.aux_hom plane deg ab (by omega)))
  · exact Or.inr (Or.inr (icosahedron_of_degree_five d.aux_one d.aux_connected d.aux_hom plane (fun x => (reg x).trans k)))

end CubicSide
end PlanarWL.Article
