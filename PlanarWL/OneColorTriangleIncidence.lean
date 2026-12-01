import PlanarWL.OneColorIncidence

/-! El grafo de incidencia vértice-triángulo y el isomorfismo que
reconstruye el grafo bipartito de la sección 3. -/

namespace PlanarWL.Article
open Core
open scoped Classical

def triangleIncidence {X : Type} (K : SimpleGraph X) : SimpleGraph (X ⊕ TriangleOf K) where
  Adj
    | .inl a, .inr t => a ∈ t.val
    | .inr t, .inl a => a ∈ t.val
    | _, _ => False
  symm := by rintro (x|x) (y|y) h <;> exact h
  loopless := by rintro (x|x) h <;> exact h

noncomputable def mapTriangle {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y}
    (e : K ≃g H) (t : TriangleOf K) : TriangleOf H :=
  ⟨t.val.map e.toEquiv.toEmbedding,by
    constructor
    · rintro _ ha _ hb ne
      obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp hb
      exact e.map_rel_iff.mpr (t.property.isClique ha' hb' (fun eq => ne (congrArg _ eq)))
    · rw [Finset.card_map,t.property.card_eq]⟩

theorem mapTriangle_mem {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y}
    (e : K ≃g H) (t : TriangleOf K) (v : X) : e v ∈ (mapTriangle e t).val ↔ v ∈ t.val := by
  change _ ∈ Finset.map _ _ ↔ _
  exact ⟨fun h => by obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp h; exact e.injective eq ▸ hx,
    fun h => Finset.mem_map.mpr ⟨v,h,rfl⟩⟩

noncomputable def triangleCongr {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y} (e : K ≃g H) :
    TriangleOf K ≃ TriangleOf H where
  toFun := mapTriangle e
  invFun := mapTriangle e.symm
  left_inv t := Subtype.ext (Finset.ext fun v => by
    have h := mapTriangle_mem e.symm (mapTriangle e t) (e v)
    simpa only [RelIso.symm_apply_apply,mapTriangle_mem] using h)
  right_inv t := Subtype.ext (Finset.ext fun v => by
    have h := mapTriangle_mem e (mapTriangle e.symm t) (e.symm v)
    simpa only [RelIso.apply_symm_apply,mapTriangle_mem] using h)

noncomputable def triangleIncidenceCongr {X Y : Type} {K : SimpleGraph X} {H : SimpleGraph Y} (e : K ≃g H) :
    triangleIncidence K ≃g triangleIncidence H where
  toEquiv := Equiv.sumCongr e.toEquiv (triangleCongr e)
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · rfl
    · exact mapTriangle_mem e y x
    · exact mapTriangle_mem e x y
    · rfl

namespace CubicSide
variable {V : Type} [Fintype V] {J : SimpleGraph V} (d : CubicSide J)
theorem triangle_surjective (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v)
    (two : ∀ {a b}, d.aux.Adj a b → Fintype.card (d.aux.commonNeighbors a b)=2) :
    Function.Surjective d.triangle := by
  classical
  intro t
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp t.property.card_eq
  have edges := SimpleGraph.is3Clique_triple_iff.mp (eq ▸ t.property)
  let f := d.thirdEmbedding pl dense edges.1
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,
    le_antisymm (Fintype.card_le_of_embedding f) ((two edges.1).symm ▸ d.two_centers pl dense edges.1)⟩
  obtain ⟨l,hl⟩ := onto.2 (⟨c,edges.2⟩ : d.aux.commonNeighbors a b)
  refine ⟨l.val,Subtype.ext ?_⟩
  rw [eq]
  apply (d.triangle l.val).eq_triple ((d.in_triangle _ _).mpr l.property.1.symm) ((d.in_triangle _ _).mpr l.property.2) _ ab ac bc
  have h := d.third_mem pl dense edges.1 l
  change (f l).val ∈ (d.triangle l.val).val at h
  simpa only [hl] using h

noncomputable def rebuildIncidence (pl : Planar J) (dense : ∀ v, 3 ≤ J.degree v)
    (two : ∀ {a b}, d.aux.Adj a b → Fintype.card (d.aux.commonNeighbors a b)=2) :
    triangleIncidence d.aux ≃g J := by
  let E := Equiv.ofBijective d.triangle ⟨d.triangle_injective pl dense,d.triangle_surjective pl dense two⟩
  let tri := E.symm
  let wrap : d.High ⊕ d.Low ≃ V := (Equiv.sumComm ..).trans (Equiv.sumCompl d.small)
  refine ⟨(Equiv.sumCongr (Equiv.refl _) tri).trans wrap,?_⟩
  have eq (t : TriangleOf d.aux) : d.triangle (tri t) = t := E.apply_symm_apply t
  rintro (x|x) (y|y)
  · exact iff_false_intro (fun h : J.Adj x.val y.val => x.property ((d.opposite h).mpr y.property))
  · change J.Adj x.val (tri y).val ↔ x ∈ y.val
    rw [J.adj_comm,←d.in_triangle,eq]
  · change J.Adj (tri x).val y.val ↔ y ∈ x.val
    rw [←d.in_triangle,eq]
  · exact iff_false_intro (fun h : J.Adj (tri x).val (tri y).val => (d.opposite h).mp (tri x).property (tri y).property)

end CubicSide

/-- Numeración concreta de las dos clases de un modelo de incidencia. -/
structure IncidenceTable (s t : Solid) (n : ℕ) where
  vertex : Fin t.order → Fin s.order
  center : Fin n → Fin s.order
  triangle : Fin n → Finset (Fin t.order)
  vertex_inj : ∀ i j, vertex i = vertex j → i=j
  center_inj : ∀ i j, center i = center j → i=j
  disjoint : ∀ i j, vertex i ≠ center j
  all : ∀ v, (∃ i, vertex i=v) ∨ ∃ j, center j=v
  triangular : ∀ i, (triangle i).card=3 ∧ ∀ a ∈ triangle i, ∀ b ∈ triangle i, a ≠ b → b ∈ t.neighbors a
  unique : ∀ i j, triangle i = triangle j → i=j
  covers : ∀ a b c, b ∈ t.neighbors a → c ∈ t.neighbors a → c ∈ t.neighbors b →
    ∃ i, a ∈ triangle i ∧ b ∈ triangle i ∧ c ∈ triangle i
  internalV : ∀ i j, vertex j ∉ s.neighbors (vertex i)
  internalC : ∀ i j, center j ∉ s.neighbors (center i)
  adjacency : ∀ i j, center j ∈ s.neighbors (vertex i) ↔ i ∈ triangle j
  common : ∀ a b, b ∈ t.neighbors a → ((t.neighbors a) ∩ (t.neighbors b)).card=2

namespace IncidenceTable
variable {s t : Solid} {n : ℕ} (A : IncidenceTable s t n)

noncomputable def tri (i : Fin n) : TriangleOf t.graph :=
  ⟨A.triangle i,⟨fun a ha b hb ne => (A.triangular i).2 a ha b hb ne,(A.triangular i).1⟩⟩

noncomputable def centers : Fin n ≃ TriangleOf t.graph := Equiv.ofBijective A.tri (by
  constructor
  · intro i j h
    exact A.unique i j (congrArg Subtype.val h)
  · intro z
    obtain ⟨a,b,c,ab,ac,bc,he⟩ := Finset.card_eq_three.mp z.property.card_eq
    have edges := SimpleGraph.is3Clique_triple_iff.mp (he ▸ z.property)
    obtain ⟨i,ha,hb,hc⟩ := A.covers a b c edges.1 edges.2.1 edges.2.2
    exact ⟨i,Subtype.ext (((A.tri i).eq_triple ha hb hc ab ac bc).trans he.symm)⟩)

noncomputable def iso : triangleIncidence t.graph ≃g s.graph := by
  let f : Fin t.order ⊕ Fin n → Fin s.order := Sum.elim A.vertex A.center
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|i) (b|j) h
      · exact congrArg _ (A.vertex_inj _ _ h)
      · exact (A.disjoint _ _ h).elim
      · exact (A.disjoint _ _ h.symm).elim
      · exact congrArg _ (A.center_inj _ _ h)
    · intro z
      rcases A.all z with ⟨i,h⟩|⟨j,h⟩
      · exact ⟨.inl i,h⟩
      · exact ⟨.inr j,h⟩
  refine ⟨(Equiv.sumCongr (Equiv.refl _) A.centers.symm).trans (Equiv.ofBijective f bij),?_⟩
  have mem (i : Fin t.order) (z : TriangleOf t.graph) : i ∈ A.triangle (A.centers.symm z) ↔ i ∈ z.val := by
    have h := congrArg Subtype.val (A.centers.apply_symm_apply z)
    change A.triangle (A.centers.symm z) = z.val at h
    rw [h]
  rintro (a|a) (b|b)
  · exact iff_false_intro (A.internalV a b)
  · exact (A.adjacency ..).trans (mem a b)
  · exact (s.graph.adj_comm _ _).trans ((A.adjacency ..).trans (mem b a))
  · exact iff_false_intro (A.internalC (A.centers.symm a) (A.centers.symm b))

include A in
theorem count_common {X : Type} [Fintype X] {H : SimpleGraph X} (e : t.graph ≃g H) {a b : X} (ab : H.Adj a b) :
    Fintype.card (H.commonNeighbors a b)=2 := by
  classical
  let u := e.symm a
  let v := e.symm b
  have edge : t.graph.Adj u v := e.symm.map_rel_iff.mpr ab
  let f : H.commonNeighbors a b ≃ ↥((t.neighbors u) ∩ (t.neighbors v)) :=
    e.symm.toEquiv.subtypeEquiv fun x => by
      change (H.Adj a x ∧ H.Adj b x) ↔ e.symm x ∈ (t.neighbors u ∩ t.neighbors v)
      rw [Finset.mem_inter]
      exact and_congr e.symm.map_rel_iff.symm e.symm.map_rel_iff.symm
  exact (Fintype.card_congr f).trans ((Fintype.card_coe _).trans (A.common u v edge))

end IncidenceTable
end PlanarWL.Article
