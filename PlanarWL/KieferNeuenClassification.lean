import PlanarWL.KieferNeuenCycles
import PlanarWL.KieferNeuenStar
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Clasificación de la entrada planar 3-conexa por los tipos de sus
colores estables. Kiefer y Neuen, secciones 4.2–4.4. -/

namespace PlanarWL.Article

open scoped Classical
open Core

variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

private theorem endpoint_degrees (ab : G.graph.Adj a b) {x y : V}
    (xy : (skeleton G a b).Adj x y) :
    let K := skeleton G a b
    (K.degree x = K.degree a ∧ K.degree y = K.degree b) ∨
      (K.degree x = K.degree b ∧ K.degree y = K.degree a) := by
  rcases xy.2 with h | h
  · exact Or.inl ⟨skeleton_degree_of_diagonal ab (profile_right_endpoint (profile_reverse h)),
      skeleton_degree_of_diagonal ab (profile_right_endpoint h)⟩
  · exact Or.inr ⟨skeleton_degree_of_diagonal ab (profile_right_endpoint (profile_reverse h)),
      skeleton_degree_of_diagonal ab (profile_right_endpoint h)⟩

/-- Por Euler, una componente conexa plana tiene al menos tres caras
exactamente cuando tiene más aristas que vértices. -/
def TypeIIIColor (K : SimpleGraph V) : Prop :=
  ∀ C : ActiveComponent K, Fintype.card C.val.supp < (K.induce C.val.supp).edgeFinset.card

/-- Si ambos grados del color son al menos dos y alguno supera dos,
la suma de grados certifica el tipo III en cada componente activa. -/
theorem typeIII_of_degrees (ab : G.graph.Adj a b)
    (ha : 2 ≤ (skeleton G a b).degree a) (hb : 2 ≤ (skeleton G a b).degree b)
    (large : 2 < (skeleton G a b).degree a ∨ 2 < (skeleton G a b).degree b) :
    TypeIIIColor (skeleton G a b) := by
  classical
  intro C
  let K := skeleton G a b
  let J := K.induce C.val.supp
  have deg (x : C.val.supp) : J.degree x = K.degree x.val :=
    SimpleGraph.degree_induce_of_neighborSet_subset (fun _ h => (C.val.mem_supp_congr_adj h).mp x.property)
  have lower (x : C.val.supp) : 2 ≤ J.degree x := by
    obtain ⟨y,h⟩ := C.exists_adj x.property
    rw [deg]
    rcases endpoint_degrees ab h with h | h
    · exact h.1 ▸ ha
    · exact h.1 ▸ hb
  obtain ⟨x,hx,y,xy⟩ := C.property
  have hy := (C.val.mem_supp_congr_adj xy).mp hx
  have greater : ∃ z : C.val.supp, 2 < J.degree z := by
    have choice : 2 < K.degree x ∨ 2 < K.degree y := by
      rcases endpoint_degrees ab xy with ⟨left,right⟩ | ⟨left,right⟩
      · rw [left,right]; exact large
      · rw [left,right]; exact large.symm
    rcases choice with h | h
    · exact ⟨⟨x,hx⟩,by rwa [deg]⟩
    · exact ⟨⟨y,hy⟩,by rwa [deg]⟩
  obtain ⟨z,hz⟩ := greater
  have total := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => lower x) ⟨z,Finset.mem_univ _,hz⟩
  rw [J.sum_degrees_eq_twice_card_edges] at total
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  change Fintype.card C.val.supp < J.edgeFinset.card
  omega

private theorem edges_eq_vertices_of_two (ab : G.graph.Adj a b) (da : (skeleton G a b).degree a = 2)
    (db : (skeleton G a b).degree b = 2) (C : ActiveComponent (skeleton G a b)) :
    ((skeleton G a b).induce C.val.supp).edgeFinset.card = Fintype.card C.val.supp := by
  let K := skeleton G a b
  let J := K.induce C.val.supp
  have two (x : C.val.supp) : J.degree x = 2 := by
    rw [show J.degree x = K.degree x.val from SimpleGraph.degree_induce_of_neighborSet_subset
      (fun _ h => (C.val.mem_supp_congr_adj h).mp x.property)]
    obtain ⟨y,xy⟩ := C.exists_adj x.property
    rcases endpoint_degrees ab xy with h | h
    · exact h.1.trans da
    · exact h.1.trans db
  have sum := J.sum_degrees_eq_twice_card_edges
  simp only [two,Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  change J.edgeFinset.card = Fintype.card C.val.supp
  omega

/-- Basta que una componente activa tenga dos caras (tantas aristas como
vértices). Su ciclo proporciona ambos grados mínimos. La coherencia y la
suma de grados fuerzan entonces el grado dos en todo el soporte. -/
theorem typeII_of_two_faces (ab : G.graph.Adj a b) (C : ActiveComponent (skeleton G a b))
    (count : ((skeleton G a b).induce C.val.supp).edgeFinset.card = Fintype.card C.val.supp) :
    ∃ d : TypeII G, d.a = a ∧ d.b = b := by
  classical
  let K := skeleton G a b
  let J := K.induce C.val.supp
  have cyclic : ∃ v, ∃ p : J.Walk v v, p.IsCycle := by
    by_contra! acyclic
    have h : J.IsTree := ⟨C.val.connected_induce_supp,fun {_} p => acyclic _ p⟩
    have eq := h.card_edgeFinset
    change J.edgeFinset.card = Fintype.card C.val.supp at count
    omega
  obtain ⟨v,p,cycle⟩ := cyclic
  have lower (i : ℕ) : 2 ≤ K.degree (p.getVert i).val := by
    let x := p.getVert i
    have sub := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
    rw [cycle.ncard_neighborSet_toSubgraph_eq_two (p.getVert_mem_support i),
      Set.ncard_eq_toFinset_card'] at sub
    change 2 ≤ J.degree x at sub
    have deg : J.degree x = K.degree x.val := SimpleGraph.degree_induce_of_neighborSet_subset
      (fun _ h => (C.val.mem_supp_congr_adj h).mp x.property)
    exact deg ▸ sub
  have long := cycle.three_le_length
  have edge : K.Adj (p.getVert 0).val (p.getVert 1).val := p.adj_getVert_succ (i := 0) (by omega)
  have min : 2 ≤ K.degree a ∧ 2 ≤ K.degree b := by
    rcases endpoint_degrees ab edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨l ▸ lower 0,r ▸ lower 1⟩
    · exact ⟨r ▸ lower 1,l ▸ lower 0⟩
  have small (big : 2 < K.degree a ∨ 2 < K.degree b) : False :=
    (Nat.ne_of_lt (typeIII_of_degrees ab min.1 min.2 big C)) count.symm
  have exactDegrees : K.degree a = 2 ∧ K.degree b = 2 :=
    ⟨le_antisymm (le_of_not_gt (fun h => small (Or.inl h))) min.1,
     le_antisymm (le_of_not_gt (fun h => small (Or.inr h))) min.2⟩
  apply typeII_of_degree_two ab
  intro x y h
  rcases endpoint_degrees ab h with deg | deg
  · exact deg.1.trans exactDegrees.1
  · exact deg.1.trans exactDegrees.2

/-- Grafo entero del color elegido, después de retirar los vértices aislados. -/
abbrev activeSkeleton (G : Graph V) (a b : V) :=
  (skeleton G a b).induce {v | ∃ u, (skeleton G a b).Adj u v}

def platonicSolids : Finset Solid :=
  {.tetrahedron,.cube,.octahedron,.dodecahedron,.icosahedron}

def solidsFig2aToG : Finset Solid :=
  insert .cuboctahedron (insert .icosidodecahedron platonicSolids)

/-- Las seis alternativas del teorema 30 en el grafo subyacente de un
color de tipo III. La figura 2(h) da el mismo grafo simple que 2(b). -/
inductive TypeIIIShape {X : Type} (J : SimpleGraph X) : Prop where
  | poles (m : ℕ) (size : 3 ≤ m) (iso : completeBipartiteGraph (Fin 2) (Fin m) ≃g J)
  | ring (n : ℕ) (size : 3 ≤ n) (iso : subdivision (SimpleGraph.cycleGraph n) 2 ≃g J)
  | originalBicolored (s : Solid) (model : s ∈ ({.cube,.rhombicDodecahedron,.rhombicTriacontahedron} : Finset Solid))
      (iso : s.graph ≃g J)
  | originalUnicolored (s : Solid) (model : s ∈ solidsFig2aToG) (iso : s.graph ≃g J)
  | single (s : Solid) (model : s ∈ solidsFig2aToG) (iso : subdivision s.graph 1 ≃g J)
  | double (s : Solid) (model : s ∈ platonicSolids) (iso : subdivision s.graph 2 ≃g J)

/-- Enunciado bibliográfico del teorema 30, proyectado al grafo subyacente
y aplicado a una arista dada, con los colores de arcos del grafo de entrada. -/
def KieferNeuenTypeIII : Prop := ∀ {V : Type} [Fintype V] (G : Graph V),
  Planar G.graph → ThreeConnected G.graph → ∀ a b, G.graph.Adj a b →
    TypeIIIColor (skeleton G a b) → TypeIIIShape (activeSkeleton G a b)

private def subdivisionZeroIso {X : Type} (J : SimpleGraph X) : subdivision J 0 ≃g J where
  toFun := Sum.elim id (fun w => Fin.elim0 w.2)
  invFun := Sum.inl
  left_inv := by
    rintro (x|⟨_,i⟩)
    · rfl
    · exact i.elim0
  right_inv := fun _ => rfl
  map_rel_iff' := by
    rintro (x|⟨_,i⟩) (y|⟨_,j⟩)
    · exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
    all_goals first | exact i.elim0 | exact j.elim0

private theorem classified_of_shape (edge : G.graph.Adj a b) (shape : TypeIIIShape (activeSkeleton G a b)) :
    Classified G := by
  have occ {X : Type} {J : SimpleGraph X} (iso : J ≃g activeSkeleton G a b) : Occurs G J :=
    ⟨⟨a,b,edge,iso⟩⟩
  have original (s : Solid) (iso : s.graph ≃g activeSkeleton G a b) : Classified G :=
    .polyhedron s 0 (by cases s <;> simp [admissible]) (occ ((subdivisionZeroIso _).trans iso))
  cases shape with
  | poles m size iso => exact .poles m size (occ iso)
  | ring n size iso => exact .ring n size (occ iso)
  | originalBicolored s _ iso | originalUnicolored s _ iso => exact original s iso
  | single s model iso =>
    exact .polyhedron s 1 (by cases s <;> simp_all [admissible,solidsFig2aToG,platonicSolids]) (occ iso)
  | double s model iso =>
    exact .polyhedron s 2 (by cases s <;> simp_all [admissible,platonicSolids]) (occ iso)

/-- Resultado 6 tal como lo aplica el manuscrito. El corolario 26 aporta
la raíz del tipo I y el teorema 30 los soportes ramificados. La tricotomía,
el umbral de discreción y la familia completa del tipo II se deducen aquí. -/
theorem kieferNeuenClassification_of_edge_types (roots : KieferNeuenStarRoot)
    (shapes : KieferNeuenTypeIII) : KieferNeuenClassification := by
  classical
  intro V _ G planar three
  by_cases branched : ∃ a b, G.graph.Adj a b ∧ TypeIIIColor (skeleton G a b)
  · obtain ⟨a,b,ab,branch⟩ := branched
    exact classified_of_shape ab (shapes G planar three a b ab branch)
  by_cases cyclic : ∃ a b, G.graph.Adj a b ∧ ∃ C : ActiveComponent (skeleton G a b),
      ((skeleton G a b).induce C.val.supp).edgeFinset.card = Fintype.card C.val.supp
  · obtain ⟨a,b,ab,C,count⟩ := cyclic
    obtain ⟨d,_,_⟩ := typeII_of_two_faces ab C count
    exact .cycles d
  have stars : StarEdgeColors G := by
    intro a b ab
    let K := skeleton G a b
    have xy : K.Adj a b := ⟨ab,Or.inl rfl⟩
    have pa := (K.degree_pos_iff_exists_adj a).mpr ⟨b,xy⟩
    have pb := (K.degree_pos_iff_exists_adj b).mpr ⟨a,xy.symm⟩
    change K.degree a = 1 ∨ K.degree b = 1
    by_contra! neither
    have minA : 2 ≤ K.degree a := by omega
    have minB : 2 ≤ K.degree b := by omega
    have big : 2 < K.degree a ∨ 2 < K.degree b := by
      by_contra! small
      let C : ActiveComponent K := ⟨K.connectedComponentMk a,a,rfl,b,xy⟩
      exact cyclic ⟨a,b,ab,C,edges_eq_vertices_of_two ab (le_antisymm small.1 minA) (le_antisymm small.2 minB) C⟩
    exact branched ⟨a,b,ab,typeIII_of_degrees ab minA minB big⟩
  obtain ⟨a,fixed⟩ := roots G planar three stars
  exact .typeI ⟨a,(discreteAtRoot_iff_fixed G a).mpr fixed⟩

/-- El caso I se obtiene de las tres individualizaciones cofaciales y del
mapa facial del dibujo. El caso II se construye en Lean para todo soporte
de grado dos. El caso III usa la lista publicada de los seis modelos. -/
theorem kieferNeuenClassification_of_published (triple : KieferNeuenFacialTriple)
    (faces : Tutte.PlaneSubdivisionFaces) (shapes : KieferNeuenTypeIII) : KieferNeuenClassification :=
  kieferNeuenClassification_of_edge_types (starRoot_of_facial_triple triple faces) shapes

end PlanarWL.Article
