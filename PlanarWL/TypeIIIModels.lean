import PlanarWL.TypeIIIBundles
import PlanarWL.KieferNeuenClassification
import PlanarWL.PolyhedralLenses

/-! Paso del catálogo de componentes del teorema 8 a las multiplicidades
permitidas en el teorema 30. En el caso de un ciclo, borrar dos esquinas
consecutivas deja un camino, también cuando el ciclo tiene longitud tres. -/

namespace PlanarWL.Article

open Core
open scoped Classical
variable {V B : Type} [Fintype V] [Fintype B] {G : Graph V} {a b : V}

private theorem iso_degree_eq {X Y : Type} [Fintype X] [Fintype Y] {J : SimpleGraph X} {K : SimpleGraph Y}
    (e : J ≃g K) (x : X) : J.degree x = K.degree (e x) := by
  rw [← J.card_neighborSet_eq_degree,← K.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.toEquiv.subtypeEquiv (fun y => e.map_rel_iff.symm))

/-- Una componente con más aristas que vértices fuerza un grado superior a dos. -/
theorem typeIII_has_branch (ab : G.graph.Adj a b) (branch : TypeIIIColor (skeleton G a b)) :
    ∃ x, 2 < (activeSkeleton G a b).degree x := by
  let K := skeleton G a b
  have edge : K.Adj a b := ⟨ab,Or.inl rfl⟩
  let C : ActiveComponent K := ⟨K.connectedComponentMk a,a,rfl,b,edge⟩
  let J := K.induce C.val.supp
  by_contra! small
  have upper (x : C.val.supp) : J.degree x ≤ 2 := by
    obtain ⟨z,hz⟩ := C.exists_adj x.property
    let v : {t // ∃ u, K.Adj u t} := ⟨x.val,z,hz.symm⟩
    have d := small v
    have dv : (activeSkeleton G a b).degree v = K.degree x.val :=
      SimpleGraph.degree_induce_of_neighborSet_subset (G := K) (s := {t | ∃ u, K.Adj u t}) (v := v) (fun _ h => ⟨v.val,h⟩)
    rw [dv] at d
    exact (SimpleGraph.degree_induce_of_neighborSet_subset (G := K) (s := C.val.supp) (v := x)
      (fun y h => (C.val.mem_supp_congr_adj h).mp x.property)).trans_le d
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => upper x)
  rw [J.sum_degrees_eq_twice_card_edges] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  have larger : Fintype.card C.val.supp < J.edgeFinset.card := branch C
  omega

theorem subdivision_degree_corner (H : SimpleGraph B) {k : ℕ} (pos : 0 < k) (x : B) :
    (subdivision H k).degree (.inl x) = H.degree x * k := by
  classical
  let f (z : H.neighborSet x × Fin k) : (subdivision H k).neighborSet (.inl x) :=
    ⟨.inr (⟨s(x,z.1.val),z.1.property⟩,z.2),Sym2.mem_mk_left ..⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,i⟩ ⟨⟨v,hv⟩,j⟩ eq
    have both := Sum.inr.inj (congrArg Subtype.val eq)
    have same := congrArg (fun z : H.edgeSet × Fin k => z.1.val) both
    change s(x,u) = s(x,v) at same
    have mem : u ∈ s(x,v) := same ▸ Sym2.mem_mk_right x u
    have uv := (Sym2.mem_iff.mp mem).resolve_left (show H.Adj x u from hu).ne.symm
    exact Prod.ext (Subtype.ext uv) (show i = j from congrArg (fun z : H.edgeSet × Fin k => z.2) both)
  have onto : Function.Surjective f := by
    rintro ⟨v|⟨e,i⟩,h⟩
    · exact (pos.ne' h.1).elim
    · obtain ⟨u,v,ends⟩ : ∃ u v, e.val = s(u,v) := Sym2.inductionOn e.val fun u v => ⟨u,v,rfl⟩
      have uv : H.Adj u v := (show s(u,v) ∈ H.edgeSet from ends ▸ e.property)
      rcases Sym2.mem_iff.mp (ends ▸ (show x ∈ e.val from h)) with rfl | rfl
      · exact ⟨(⟨v,uv⟩,i),Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext ends.symm) rfl))⟩
      · exact ⟨(⟨u,uv.symm⟩,i),Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext ((Sym2.eq_swap ..).trans ends.symm)) rfl))⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

theorem subdivision_degree_middle (H : SimpleGraph B) {k : ℕ} (z : H.edgeSet × Fin k) :
    (subdivision H k).degree (.inr z) = 2 := by
  obtain ⟨u,v,ends⟩ : ∃ u v, z.1.val=s(u,v) := Sym2.inductionOn z.1.val fun u v => ⟨u,v,rfl⟩
  have uv : H.Adj u v := (show s(u,v) ∈ H.edgeSet from ends ▸ z.1.property)
  apply (DegreeTwo.bivalent_iff_degree _ _).mp
  refine ⟨.inl u,.inl v,Sum.inl_injective.ne uv.ne,?_⟩
  rintro (w|w)
  · change w ∈ z.1.val ↔ _
    simp [ends,Sym2.mem_iff]
  · simp [subdivision]

theorem cycle_survivors (d : ℕ) :
    ((SimpleGraph.cycleGraph (d+3)).induce {v | v ≠ 0 ∧ v ≠ 1}).Preconnected := by
  let R := {v : Fin (d+3) | v ≠ 0 ∧ v ≠ 1}
  let f (i : Fin (d+1)) : R := ⟨⟨i.val+2,by omega⟩,by
    constructor <;> intro eq <;> have := congrArg Fin.val eq <;> simp at this⟩
  let hom : SimpleGraph.pathGraph (d+1) →g (SimpleGraph.cycleGraph (d+3)).induce R := ⟨f,by
    intro u v edge
    change (SimpleGraph.cycleGraph (d+3)).Adj (f u).val (f v).val
    apply SimpleGraph.pathGraph_le_cycleGraph
    apply SimpleGraph.pathGraph_adj.mpr
    exact (SimpleGraph.pathGraph_adj.mp edge).imp (fun h => by change _+2+1=_+2; omega)
      (fun h => by change _+2+1=_+2; omega)⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have n0 : x.val ≠ 0 := fun h => hx.1 (Fin.ext h)
    have n1 : x.val ≠ 1 := fun h => hx.2 (Fin.ext (by simpa using h))
    exact ⟨⟨x.val-2,by have := x.isLt; omega⟩,Subtype.ext (Fin.ext (by change x.val-2+2=x.val; omega))⟩
  intro x y
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact ((SimpleGraph.pathGraph_preconnected _ u v).map hom)

private theorem neighbor_card_iso {X Y : Type} {J : SimpleGraph X} {K : SimpleGraph Y}
    (e : J ≃g K) (x : X) : Nat.card (K.neighborSet (e x)) = Nat.card (J.neighborSet x) :=
  (Nat.card_congr (e.toEquiv.subtypeEquiv (fun _ => e.map_rel_iff.symm))).symm

private theorem corner_card (H : SimpleGraph B) {k : ℕ} (pos : 0 < k) (y : B) :
    Nat.card ((subdivision H k).neighborSet (.inl y)) = Nat.card (H.neighborSet y) * k := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using
    subdivision_degree_corner H pos y

private theorem middle_card (H : SimpleGraph B) {k : ℕ} (z : H.edgeSet × Fin k) :
    Nat.card ((subdivision H k).neighborSet (.inr z)) = 2 := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using
    subdivision_degree_middle H z

private theorem cycle_card (d : ℕ) (y : Fin (d+3)) :
    Nat.card ((SimpleGraph.cycleGraph (d+3)).neighborSet y) = 2 := by
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.cycleGraph_degree_three_le]

theorem cycle_has_two_strands {X : Type} [Fintype X] {J : SimpleGraph X} (branch : ∃ x, 2 < J.degree x)
    {d k : ℕ} (pos : 0 < k) (iso : subdivision (SimpleGraph.cycleGraph (d+3)) k ≃g J) : 2 ≤ k := by
  obtain ⟨x,degree⟩ := branch
  rw [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at degree
  obtain ⟨y|z,rfl⟩ := iso.surjective x
  · rw [neighbor_card_iso iso (.inl y),corner_card _ pos,cycle_card] at degree
    omega
  · rw [neighbor_card_iso iso (.inr z),middle_card] at degree
    omega

/-- La alternativa de ciclo del catálogo preliminar tiene exactamente dos
intermedios por arista. El tipo III excluye la subdivisión simple. -/
theorem typeIII_cycle_multiplicity (planar : Planar G.graph) (three : ThreeConnected G.graph)
    (ab : G.graph.Adj a b) (branched : TypeIIIColor (skeleton G a b))
    {n k : ℕ} (size : 3 ≤ n) (pos : 0 < k)
    (iso : subdivision (SimpleGraph.cycleGraph n) k ≃g activeSkeleton G a b) : k = 2 := by
  obtain ⟨d,rfl⟩ : ∃ d,n=d+3 := ⟨n-3,by omega⟩
  let o : Occurrence G (subdivision (SimpleGraph.cycleGraph (d+3)) k) := ⟨a,b,ab,iso⟩
  have step : (SimpleGraph.cycleGraph (d+3)).Adj 0 1 := SimpleGraph.pathGraph_le_cycleGraph
    (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp)))
  have upper := o.parallelMultiplicity_le_two (by simp) SimpleGraph.cycleGraph_connected
    step (cycle_survivors d) planar three
  exact le_antisymm upper (cycle_has_two_strands (typeIII_has_branch ab branched) pos iso)

/-- En cada núcleo poliédrico la tabla de esquinas supervivientes
certifica la hipótesis de la afirmación 31. -/
theorem typeIII_solid_multiplicity (s : Solid) {k : ℕ} (o : Occurrence G (subdivision s.graph k))
    (planar : Planar G.graph) (three : ThreeConnected G.graph) : k ≤ 2 := by
  have edge : s.graph.Adj (OrbitCertificate.edgeBase s).1 (OrbitCertificate.edgeBase s).2 := by
    change (OrbitCertificate.edgeBase s).2 ∈ s.neighbors (OrbitCertificate.edgeBase s).1
    cases s <;> decide
  have card : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
  apply o.parallelMultiplicity_le_two card (s.graph.connected_iff.mpr ⟨s.preconnected,inferInstance⟩) edge _ planar three
  have sets : {v : Fin s.order | v ≠ (OrbitCertificate.edgeBase s).1 ∧ v ≠ (OrbitCertificate.edgeBase s).2} =
      {v : Fin s.order | v ∉ s((OrbitCertificate.edgeBase s).1,(OrbitCertificate.edgeBase s).2)} := by
    ext x
    simp only [Set.mem_setOf_eq,Sym2.mem_iff,not_or]
  rw [sets]
  exact s.surviving_corners edge

theorem pole_size_of_branch {X : Type} [Fintype X] {J : SimpleGraph X} (branch : ∃ x, 2 < J.degree x) {m : ℕ}
    (iso : completeBipartiteGraph (Fin 2) (Fin m) ≃g J) : 3 ≤ m := by
  classical
  obtain ⟨x,great⟩ := branch
  obtain ⟨y|z,rfl⟩ := iso.surjective x
  · have e : Fin m ≃ (completeBipartiteGraph (Fin 2) (Fin m)).neighborSet (.inl y) :=
      Equiv.ofBijective (fun j => ⟨.inr j,by simp [SimpleGraph.mem_neighborSet,completeBipartiteGraph]⟩) ⟨
        fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), by
          rintro ⟨i|j,h⟩
          · simp [SimpleGraph.mem_neighborSet,completeBipartiteGraph] at h
          · exact ⟨j,rfl⟩⟩
    have card := Fintype.card_congr e
    rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,iso_degree_eq iso (.inl y)] at card
    omega
  · have e : Fin 2 ≃ (completeBipartiteGraph (Fin 2) (Fin m)).neighborSet (.inr z) :=
      Equiv.ofBijective (fun j => ⟨.inl j,by simp [SimpleGraph.mem_neighborSet,completeBipartiteGraph]⟩) ⟨
        fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
          rintro ⟨i|j,h⟩
          · exact ⟨i,rfl⟩
          · simp [SimpleGraph.mem_neighborSet,completeBipartiteGraph] at h⟩
    have card := Fintype.card_congr e
    rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,iso_degree_eq iso (.inr z)] at card
    omega

theorem branch_of_edge_excess {X : Type} [Fintype X] (J : SimpleGraph X)
    (excess : Fintype.card X < J.edgeFinset.card) : ∃ x, 2 < J.degree x := by
  by_contra! small
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => small x)
  rw [J.sum_degrees_eq_twice_card_edges] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  omega

/-- Si el soporte preliminar es K₂,ₘ, la definición del tipo III fuerza m ≥ 3. -/
theorem typeIII_pole_size (ab : G.graph.Adj a b) (branched : TypeIIIColor (skeleton G a b)) {m : ℕ}
    (iso : completeBipartiteGraph (Fin 2) (Fin m) ≃g activeSkeleton G a b) : 3 ≤ m :=
  pole_size_of_branch (typeIII_has_branch ab branched) iso

end PlanarWL.Article
