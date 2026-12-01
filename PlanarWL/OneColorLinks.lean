import PlanarWL.OneColorCatalogue

/-! Vecindades de los vértices en los lemas 12 a 14 de Kiefer y Neuen. -/

namespace PlanarWL.Article
open Core Tutte
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

namespace OneEdgeColor

/-- La observación 11 en forma numérica, incluidas las aristas invertidas. -/
theorem common_count (one : OneEdgeColor J) {a b c d : V} (ab : J.Adj a b) (cd : J.Adj c d) :
    Fintype.card (J.commonNeighbors a b) = Fintype.card (J.commonNeighbors c d) := by
  have count (i j : V) : Fintype.card (J.commonNeighbors i j) = Fintype.card {x // J.Adj i x ∧ J.Adj x j} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right fun _ => J.adj_comm j x)
  rcases one.compare cd ab with h|h
  · rw [count,count c]; exact Fintype.card_congr (commonEquiv h)
  · have flip : Fintype.card (J.commonNeighbors d c) = Fintype.card (J.commonNeighbors c d) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
    exact (count a b).trans ((Fintype.card_congr (commonEquiv h)).trans ((count d c).symm.trans flip))

theorem link_degree (a : V) (b : J.neighborSet a) :
    (J.induce (J.neighborSet a)).degree b = Fintype.card (J.commonNeighbors a b.val) := by
  let e : (J.induce (J.neighborSet a)).neighborSet b ≃ J.commonNeighbors a b.val :=
    ⟨fun c => ⟨c.val.val,c.val.property,c.property⟩,fun c => ⟨⟨c.val,c.property.1⟩,c.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

theorem link_handshake (one : OneEdgeColor J) {a b : V} (ab : J.Adj a b) :
    J.degree a * Fintype.card (J.commonNeighbors a b) =
      2 * (J.induce (J.neighborSet a)).edgeFinset.card := by
  let L := J.induce (J.neighborSet a)
  have deg (x : J.neighborSet a) : L.degree x = Fintype.card (J.commonNeighbors a b) :=
    (link_degree a x).trans (one.common_count x.property ab)
  simpa only [deg,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id,J.card_neighborSet_eq_degree] using
    L.sum_degrees_eq_twice_card_edges

end OneEdgeColor

/-- Todos los vértices de un grafo con grado n−1 son universalmente adyacentes. -/
private theorem full_at {a : V} (maximal : J.degree a + 1 = Fintype.card V) {x : V} (ne : a ≠ x) : J.Adj a x := by
  classical
  have included : J.neighborFinset a ⊆ Finset.univ.erase a := by
    intro z hz; exact Finset.mem_erase.mpr ⟨((J.mem_neighborFinset _ _).mp hz).ne.symm,Finset.mem_univ _⟩
  have equal := Finset.eq_of_subset_of_card_le included (by
    rw [J.card_neighborFinset_eq_degree,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]; omega)
  apply (J.mem_neighborFinset _ _).mp
  rw [equal]
  exact Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩

/-- Si todas las vecindades son cliques, la conexidad fuerza la adyacencia
de dos vértices distintos cualesquiera. -/
theorem complete_of_full_links (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    {a b : V} (ab : J.Adj a b) (full : Fintype.card (J.commonNeighbors a b) + 1 = J.degree a) :
    ∀ x y, x ≠ y → J.Adj x y := by
  have clique {x y z : V} (xy : J.Adj x y) (xz : J.Adj x z) (ne : y ≠ z) : J.Adj y z := by
    let L := J.induce (J.neighborSet x)
    let u : J.neighborSet x := ⟨y,xy⟩
    let v : J.neighborSet x := ⟨z,xz⟩
    have maximal : L.degree u + 1 = Fintype.card (J.neighborSet x) := by
      rw [J.card_neighborSet_eq_degree,OneEdgeColor.link_degree,one.common_count xy ab,full,hom.regular]
    exact full_at (J:=L) (a:=u) (x:=v) maximal (fun h => ne (congrArg Subtype.val h))
  intro x y ne
  have step {z : V} (h : Relation.ReflTransGen J.Adj x z) : x = z ∨ J.Adj x z := by
    induction h with
    | refl => exact Or.inl rfl
    | @tail u v _ uv ih =>
      by_cases eq : x = v
      · exact Or.inl eq
      · rcases ih with rfl|xu
        · exact Or.inr uv
        · exact Or.inr (clique xu.symm uv eq)
  exact (step ((J.reachable_iff_reflTransGen _ _).mp (con x y))).resolve_left ne

theorem card_of_complete {a : V} (all : ∀ x y, x ≠ y → J.Adj x y) : Fintype.card V = J.degree a + 1 := by
  classical
  have eq : J.neighborFinset a = Finset.univ.erase a := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨fun h => h.ne.symm,fun h => all a z h.symm⟩
  have card := congrArg Finset.card eq
  rw [J.card_neighborFinset_eq_degree,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ] at card
  have pos := J.degree_lt_card_verts a
  omega

/-- Fórmula de Euler y caras de longitud al menos tres en el grafo homogéneo. -/
theorem homogeneous_planar_edges (hom : OneVertexColor J) (pl : Planar J) (con : J.Connected)
    (dense : ∀ x, 3 ≤ J.degree x) :
    Fintype.card J.edgeSet + 6 ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨p,draw⟩ := pl
  have three := hom.threeConnected con dense
  have size := three.1
  have del (a : V) : (J.induce {v | v ≠ a}).Preconnected := by
    have h := three.2 {a} (by simp)
    rwa [show {v : V | v ∉ ({a} : Finset V)} = {v | v ≠ a} by ext; simp] at h
  obtain ⟨_,_,_,_,euler,⟨map⟩⟩ := midpoint_face_map planeSubdivisionFaces draw (by omega) del
    (two_distinct_neighbors (by omega) con.preconnected fun a => not_not.mpr (del a))
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => single_subdivision_face_long (map.face i))
  rw [map.sum_lengths] at count
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,Fintype.card_prod,mul_one] at count
  omega

theorem regular_handshake {k : ℕ} (reg : ∀ x, J.degree x = k) :
    Fintype.card V * k = 2 * Fintype.card J.edgeSet := by
  simpa only [reg,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id,SimpleGraph.edgeFinset_card] using
    J.sum_degrees_eq_twice_card_edges

omit [Fintype V] in
theorem triangle_of_face {f : SubdivisionBoundary (subdivision J 1)} (three : f.length = 3) :
    ∃ x y z, J.Adj x y ∧ J.Adj y z ∧ J.Adj z x := by
  letI : NeZero f.length := ⟨by omega⟩
  have step (i : ZMod f.length) : J.Adj (f.corner i) (f.corner (i+1)) :=
    (show s(f.corner i,f.corner (i+1)) ∈ J.edgeSet from boundary_edge_of_subdivision f i ▸ (f.middle i).1.property)
  have wrap : (2 : ZMod f.length) + 1 = 0 := by
    calc
      (2 : ZMod f.length) + 1 = ((3 : ℕ) : ZMod f.length) := by norm_num
      _ = 0 := three ▸ ZMod.natCast_self 3
  exact ⟨_,_,_,by simpa using step 0,by simpa only [one_add_one_eq_two] using step 1,by simpa only [wrap] using step 2⟩

/-- En grado cúbico, un triángulo fuerza un tetraedro (primera parte del lema 13). -/
theorem tetrahedron_of_cubic_triangle (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    (reg : ∀ x, J.degree x = 3) (tri : ∃ x y z, J.Adj x y ∧ J.Adj y z ∧ J.Adj z x) :
    Nonempty (Solid.tetrahedron.graph ≃g J) := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  have positive : 0 < Fintype.card (J.commonNeighbors a b) := Fintype.card_pos_iff.mpr ⟨c,ca.symm,bc⟩
  have parity := one.link_handshake ab
  have bound := ab.card_commonNeighbors_lt_degree
  rw [reg a] at parity bound
  have complete := complete_of_full_links one con hom ab (by rw [reg]; omega)
  have total : Fintype.card V = 4 := by rw [card_of_complete (a:=a) complete,reg]
  let e := (Fintype.equivFinOfCardEq total).symm
  have model : ∀ i j : Fin Solid.tetrahedron.order, Solid.tetrahedron.graph.Adj i j ↔ i ≠ j := by
    change ∀ i j : Fin Solid.tetrahedron.order, j ∈ Solid.tetrahedron.neighbors i ↔ i ≠ j
    decide
  exact ⟨⟨e,fun {i j} => (show J.Adj (e i) (e j) ↔ _ from ⟨fun h => h.ne,
    fun h => complete _ _ h⟩).trans (e.injective.ne_iff.trans (model i j).symm)⟩⟩

/-- En grados cuatro y cinco hay un triángulo. En grado cinco cada arista
está en dos triángulos. En grado cuatro puede estar en uno o en dos. -/
theorem common_count_four_five (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J) (pl : Planar J)
    {a b : V} (ab : J.Adj a b) {k : ℕ} (reg : ∀ x, J.degree x = k) (size : k = 4 ∨ k = 5) :
    Fintype.card (J.commonNeighbors a b) = 2 ∨ (k = 4 ∧ Fintype.card (J.commonNeighbors a b) = 1) := by
  have dense (x : V) : 3 ≤ J.degree x := by rw [reg]; omega
  obtain ⟨f,_,_,_,tri⟩ := hom.short_face pl con dense
  obtain ⟨u,v,w,uv,vw,wu⟩ := triangle_of_face (tri ⟨a,by rw [reg]; omega⟩)
  have pos : 0 < Fintype.card (J.commonNeighbors u v) := Fintype.card_pos_iff.mpr ⟨w,wu.symm,vw⟩
  rw [one.common_count uv ab] at pos
  have bound := ab.card_commonNeighbors_lt_degree
  have parity := one.link_handshake ab
  rw [reg a] at parity bound
  have notFull (eq : Fintype.card (J.commonNeighbors a b) + 1 = k) : False := by
    have complete := complete_of_full_links one con hom ab (eq.trans (reg a).symm)
    have n := card_of_complete (a:=a) complete
    rw [reg] at n
    have euler := homogeneous_planar_edges hom pl con dense
    have edges := regular_handshake reg
    rcases size with rfl|rfl <;> simp_all only [Nat.reduceAdd] <;> omega
  have arithmetic (l k e : ℕ) (pos : 0 < l) (lt : l < k) (parity : k*l = 2*e)
      (notFull : l + 1 ≠ k) (hk : k = 4 ∨ k = 5) : l = 2 ∨ (k = 4 ∧ l = 1) := by
    rcases hk with rfl|rfl <;> omega
  exact arithmetic _ k _ pos bound parity notFull size

end PlanarWL.Article
