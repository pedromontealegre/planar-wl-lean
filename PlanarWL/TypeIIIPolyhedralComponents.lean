import PlanarWL.TypeIIIComponentContacts
import PlanarWL.WhitneyOriginalMap
import PlanarWL.SingleGluing

/-! Comprobación de los núcleos poliédricos en el lema 28. En un núcleo
original, cada posible clase de contacto contiene un conjunto de esquinas
de suma cero. En una subdivisión, todos los contactos de un mismo lado de
la bipartición se transfieren por caminos de longitud par. En ambos casos
la cara que contiene el exterior tendría un plano soporte imposible. -/

namespace PlanarWL.Article

open Core Tutte
open scoped Classical
variable {V B : Type} [Fintype V] {G : Graph V} {a b : V}
variable {s : Solid}

namespace ComponentExterior
variable (d : ComponentExterior G a b)

def placement {H : SimpleGraph B} (iso : H ≃g (skeleton G a b).induce d.comp.val.supp) : B ↪ V :=
  iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem copy_edge {H : SimpleGraph B} (iso : H ≃g (skeleton G a b).induce d.comp.val.supp) {x y : B}
    (xy : H.Adj x y) : (skeleton G a b).Adj (d.placement iso x) (d.placement iso y) :=
  iso.map_rel_iff.mpr xy

theorem placement_frontier {H : SimpleGraph B} {f : B ↪ V} {p : V → ℝ × ℝ}
    (sub : DrawnSkeleton G.graph H p f) (inside : ∀ i, f i ∈ d.comp.val.supp) {i : B}
    (hit : f i ∈ d.boundary) :
    p (f i) ∈ frontier (connectedComponentIn (drawingTrace H (p ∘ f))ᶜ (p d.root)) := by
  have incl : Set.range f ⊆ d.comp.val.supp := fun _ ⟨j,h⟩ => h ▸ inside j
  let r : {v // v ∉ Set.range f} := ⟨d.root,fun h => d.root.property (incl h)⟩
  apply sub.contact_frontier r
  obtain ⟨_,v,⟨off,path⟩,edge⟩ := hit
  refine ⟨fun h => h.choose ⟨i,rfl⟩,v,⟨fun h => off (incl h),?_⟩,edge⟩
  exact path.map (G.graph.induceHomOfLE (Set.compl_subset_compl.mpr incl)).toHom

end ComponentExterior

private def evenBall (s : Solid) (i : Fin s.order) : ℕ → Finset (Fin s.order)
  | 0 => {i}
  | n+1 =>
    let T := evenBall s i n
    T ∪ T.biUnion (fun j => (s.neighbors j).biUnion s.neighbors)

private def neighborOfZero : (s : Solid) → Fin s.order
  | .dodecahedron | .rhombicDodecahedron => 8
  | .rhombicTriacontahedron => 20
  | _ => 1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Tres iteraciones de dos pasos bastan en los nueve modelos. Se
comprueban con enteros los coeficientes de 1 y de √5 de cada coordenada. -/
private theorem check_even_balls (s : Solid) :
    neighborOfZero s ∈ s.neighbors 0 ∧
    (∑ i ∈ evenBall s 0 3, s.coords i) = 0 ∧
    (∑ i ∈ evenBall s (neighborOfZero s) 3, s.coords i) = 0 := by
  cases s <;> decide

private theorem ball_contains (s : Solid) (i : Fin s.order) (n : ℕ) : i ∈ evenBall s i n := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih => exact Finset.mem_union_left _ ih

private theorem color_on_ball (d : ComponentExterior G a b)
    (iso : s.graph ≃g (skeleton G a b).induce d.comp.val.supp) (i : Fin s.order) (n : ℕ)
    {j : Fin s.order} (hit : j ∈ evenBall s i n) :
    profile G (d.placement iso i) (d.placement iso i) = profile G (d.placement iso j) (d.placement iso j) := by
  induction n generalizing j with
  | zero => exact Finset.mem_singleton.mp hit ▸ rfl
  | succ n ih =>
    rcases Finset.mem_union.mp hit with earlier|steps
    · exact ih earlier
    · obtain ⟨u,hu,next⟩ := Finset.mem_biUnion.mp steps
      obtain ⟨v,hv,hj⟩ := Finset.mem_biUnion.mp next
      exact (ih hu).trans (skeleton_two_steps (d.copy_edge iso hv) (d.copy_edge iso hj))

/-- Ninguno de los nueve grafos originales puede ser la componente propia
elegida en la demostración del lema 28. -/
theorem ComponentExterior.no_original (d : ComponentExterior G a b) (s : Solid)
    (iso : s.graph ≃g (skeleton G a b).induce d.comp.val.supp) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) : False := by
  let f := d.placement iso
  obtain ⟨p,draw⟩ := planar
  have sub : DrawnSkeleton G.graph s.graph p f := ⟨draw,fun h => (d.copy_edge iso h).1⟩
  have drawn : Drawing s.graph (p ∘ f) := restrict_drawing f sub.edges draw
  obtain ⟨m,⟨map⟩⟩ := whitneyOriginalFaces s.graph s.vertexMatrix s.polytopeModel.origin
    s.polytopeModel.vertices s.polytopeModel.edges _ drawn
  have off : d.root.val ∉ Set.range f := by
    rintro ⟨j,h⟩
    exact d.root.property (h ▸ (iso j).property)
  obtain ⟨k,hk⟩ := map.complete (p d.root) (sub.off off)
  obtain ⟨w,on,_⟩ := map.exposed k
  have obstruction (i : Fin s.order) (hit : f i ∈ d.boundary)
      (balance : (∑ j ∈ evenBall s i 3, s.coords j) = 0) : False := by
    let T := evenBall s i 3
    have value (j : Fin s.order) (hj : j ∈ T) : dotProduct (s.vertexMatrix j) w = 1 := by
      have h := (d.transfer (iso i).property (iso j).property (color_on_ball d iso i 3 hj)).mp hit
      have border := d.placement_frontier sub (fun v => (iso v).property) h
      rw [hk] at border
      exact on j ((map.boundary k j).mp border)
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun v := dotProduct v w, map_add' x y := add_dotProduct x y w,
        map_smul' r x := smul_dotProduct r x w }
    have sum : (∑ j ∈ T, L (s.vertexMatrix j)) = T.card := calc
      _ = ∑ _ ∈ T, (1 : ℝ) := Finset.sum_congr rfl value
      _ = T.card := by simp
    rw [← map_sum,s.centered_on T balance,map_zero] at sum
    have pos : 0 < T.card := Finset.card_pos.mpr ⟨i,ball_contains s i 3⟩
    exact (Nat.cast_pos.mpr pos : (0:ℝ)<T.card).ne sum
  obtain ⟨edge,first,last⟩ := check_even_balls s
  rcases d.hits_edges three (iso 0).property (d.copy_edge iso (show s.graph.Adj 0 (neighborOfZero s) from edge))
    with h|h
  · exact obstruction 0 h first
  · exact obstruction _ h last

private def firstLane (s : Solid) {k : ℕ} (pos : 0 < k) :
    Fin s.order ⊕ (s.graph.edgeSet × Fin 1) ↪ Fin s.order ⊕ (s.graph.edgeSet × Fin k) where
  toFun := Sum.map id (fun w => (w.1,⟨0,pos⟩))
  inj' := by
    rintro (a|⟨e,i⟩) (b|⟨f,j⟩) eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · exact Sum.noConfusion eq
    · exact Sum.noConfusion eq
    · exact congrArg Sum.inr (Prod.ext (congrArg (fun w : s.graph.edgeSet × Fin k => w.1) (Sum.inr.inj eq)) (Subsingleton.elim _ _))

/-- Para cualquier multiplicidad positiva, una cara del núcleo tendría
que contener todas las esquinas. Cada incidencia toca el exterior en la
esquina o en la marca, y la marca arrastra a sus dos extremos a la cara. -/
theorem ComponentExterior.no_subdivided (d : ComponentExterior G a b) (s : Solid) {k : ℕ} (pos : 0 < k)
    (iso : subdivision s.graph k ≃g (skeleton G a b).induce d.comp.val.supp) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) : False := by
  let f := (firstLane s pos).trans (d.placement iso)
  have live {x y} (edge : (subdivision s.graph 1).Adj x y) : (skeleton G a b).Adj (f x) (f y) := by
    apply d.copy_edge iso
    obtain i|w := x <;> obtain j|v := y
    · exact ((by decide : (1:ℕ) ≠ 0) edge.1).elim
    · exact edge
    · exact edge
    · exact edge.elim
  obtain ⟨p,draw⟩ := planar
  have sub : DrawnSkeleton G.graph (subdivision s.graph 1) p f := ⟨draw,fun h => (live h).1⟩
  have drawn := restrict_drawing f sub.edges draw
  obtain ⟨m,⟨map⟩⟩ := single_face_map_of_drawing planeSubdivisionFaces drawn
  have inside (i) : f i ∈ d.comp.val.supp := (iso (firstLane s pos i)).property
  have off : d.root.val ∉ Set.range f := by rintro ⟨i,h⟩; exact d.root.property (h ▸ inside i)
  obtain ⟨l,whereFace⟩ := map.complete (p d.root) (sub.off off)
  have on (x) (hit : f x ∈ d.boundary) : (map.face l).OnRim x := by
    apply (map.boundary l x).mp
    rw [←whereFace]
    exact d.placement_frontier sub inside hit
  obtain ⟨i,miss⟩ := facet_misses_corner (single_exposed drawn map whitneyPolyhedralFaces l)
  obtain ⟨j,ij⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 1) ((ConvexCertificate.checked s).2.1 i))
  let e : s.graph.edgeSet := ⟨s(i,j),ij⟩
  have incident : (subdivision s.graph 1).Adj (.inl i) (.inr (e,0)) := Sym2.mem_mk_left ..
  rcases d.hits_edges three (inside (.inl i)) (live incident) with h|h
  · exact miss (on _ h)
  · exact miss (ends_on_rim (map.face l) e (on _ h) i (Sym2.mem_mk_left ..))

end PlanarWL.Article
