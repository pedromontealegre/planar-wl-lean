import PlanarWL.BipartiteEulerFaces

/-! Paso de los bloques 2-conexos a grafos arbitrarios, incluidos los
desconectados. Si al borrar un vértice quedan dos componentes distintas,
se divide el grafo en dos inducidos que solo comparten ese vértice. -/

namespace PlanarWL.BipartiteEuler

open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Con al menos tres vértices, dos vértices cualesquiera sobreviven al
borrado de un tercero. -/
private theorem preconnected_of_deletions (size : 3 ≤ Fintype.card V)
    (del : ∀ a : V, (G.induce {v | v ≠ a}).Preconnected) : G.Preconnected := by
  classical
  intro u v
  have small : ({u,v} : Finset V).card < (Finset.univ : Finset V).card := by
    have h := Finset.card_insert_le u ({v} : Finset V)
    simp only [Finset.card_univ,Finset.card_singleton] at *
    omega
  obtain ⟨a,_,out⟩ := Finset.exists_mem_not_mem_of_card_lt_card small
  obtain ⟨au,av⟩ : a ≠ u ∧ a ≠ v := by simpa using out
  exact (del a ⟨u,au.symm⟩ ⟨v,av.symm⟩).map (SimpleGraph.Embedding.induce _).toHom

/-- Toda arista pertenece a uno de dos inducidos propios. La suma de sus
órdenes cuenta dos veces el único vértice común. -/
private theorem split_at_vertex (a : V) (cut : ¬(G.induce {v | v ≠ a}).Preconnected) :
    ∃ A B : Finset V, A.card < Fintype.card V ∧ B.card < Fintype.card V ∧
      A.card + B.card = Fintype.card V + 1 ∧
      ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  classical
  let H := G.induce {v | v ≠ a}
  obtain ⟨x,y,apart⟩ : ∃ x y, ¬H.Reachable x y := by
    simpa only [SimpleGraph.Preconnected,Classical.not_forall] using cut
  let C := Finset.univ.filter fun v => ∃ hv : v ≠ a, H.Reachable x ⟨v,hv⟩
  have mem (v : V) : v ∈ C ↔ ∃ hv : v ≠ a, H.Reachable x ⟨v,hv⟩ := by simp [C]
  have ha : a ∉ C := by simp [mem]
  have hx : x.val ∈ C := (mem _).mpr ⟨x.property,.refl _⟩
  have hy : y.val ∉ C := fun h => apart ((mem _).mp h).choose_spec
  have extend {u v : V} (hu : u ∈ C) (edge : G.Adj u v) : v ∈ insert a C := by
    by_cases va : v = a
    · simp [va]
    obtain ⟨ua,path⟩ := (mem _).mp hu
    have link : H.Adj ⟨u,ua⟩ ⟨v,va⟩ := edge
    exact Finset.mem_insert_of_mem ((mem _).mpr ⟨va,path.trans link.reachable⟩)
  have proper {S : Finset V} {z : V} (out : z ∉ S) : S.card < Fintype.card V := by
    simpa only [Fintype.card_coe] using Fintype.card_subtype_lt (p := fun v => v ∈ S) out
  refine ⟨insert a C,Cᶜ,proper (z := y.val) (fun h => (Finset.mem_insert.mp h).elim y.property hy),
    proper (z := x.val) (by simpa using hx),?_,?_⟩
  · rw [Finset.card_insert_of_not_mem ha,Finset.card_compl]
    have := C.card_le_univ
    omega
  · intro u v edge
    by_cases hu : u ∈ C
    · exact Or.inl ⟨Finset.mem_insert_of_mem hu,extend hu edge⟩
    by_cases hv : v ∈ C
    · exact Or.inl ⟨extend hv edge.symm,Finset.mem_insert_of_mem hv⟩
    exact Or.inr ⟨Finset.mem_compl.mpr hu,Finset.mem_compl.mpr hv⟩

private theorem edge_count_le (A B : Finset V)
    (cover : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    Fintype.card G.edgeSet ≤ Fintype.card (G.induce (A : Set V)).edgeSet +
      Fintype.card (G.induce (B : Set V)).edgeSet := by
  classical
  let edges (S : Finset V) := G.edgeFinset ∩ S.sym2
  have count (S : Finset V) : (edges S).card = Fintype.card (G.induce (S : Set V)).edgeSet := by
    have eq := congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (G := G) (s := (S : Set V)))
    simpa only [edges,Finset.toFinset_coe,Finset.card_map,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] using eq.symm
  have subset : G.edgeFinset ⊆ edges A ∪ edges B := by
    intro w
    induction w using Sym2.inductionOn with
    | _ u v =>
      intro e
      rcases cover u v (SimpleGraph.mem_edgeFinset.mp e) with both | both
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨e,Finset.mk_mem_sym2_iff.mpr both⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨e,Finset.mk_mem_sym2_iff.mpr both⟩)
  rw [← count,← count,← SimpleGraph.edgeFinset_card]
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

/-- Cota bipartita de Euler para cualquier dibujo finito con al menos tres
vértices. Una pieza con dos vértices aporta a lo sumo una arista. -/
theorem planar_edge_bound (faces : Tutte.PlaneSubdivisionFaces) (c : G.Coloring Bool)
    (planar : Planar G) (size : 3 ≤ Fintype.card V) :
    Fintype.card G.edgeSet + 4 ≤ 2 * Fintype.card V := by
  classical
  suffices all : ∀ n, ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      H.Coloring Bool → Planar H → 3 ≤ n → Fintype.card H.edgeSet + 4 ≤ 2*n by
    exact all _ V G rfl c planar size
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H card color drawing big
    by_cases del : ∀ a : W, (H.induce {v | v ≠ a}).Preconnected
    · have sizeW : 3 ≤ Fintype.card W := card ▸ big
      exact card ▸ of_two_connected faces color drawing sizeW (preconnected_of_deletions sizeW del) del
    obtain ⟨a,cut⟩ := Classical.not_forall.mp del
    obtain ⟨A,B,ltA,ltB,orders,cover⟩ := split_at_vertex a cut
    rw [card] at ltA ltB orders
    have bound (S : Finset W) (small : S.card < n) (two : 2 ≤ S.card) :
        Fintype.card (H.induce (S : Set W)).edgeSet + 3 ≤ 2 * S.card := by
      let J := H.induce (S : Set W)
      have order : Fintype.card (S : Set W) = S.card := by rw [← Set.toFinset_card,Finset.toFinset_coe]
      by_cases many : 3 ≤ S.card
      · let inc := SimpleGraph.Embedding.induce (G := H) (S : Set W)
        obtain ⟨p,draw⟩ := drawing
        have plane : Planar J := ⟨_,Tutte.restrict_drawing inc.toEmbedding (fun e => inc.toHom.map_rel e) draw⟩
        have strong := ih S.card small (S : Set W) J order (color.comp inc.toHom) plane many
        simp only [J,← Nat.card_eq_fintype_card] at strong ⊢
        omega
      · have eq : S.card = 2 := by omega
        have single := J.card_edgeFinset_le_card_choose_two
        rw [SimpleGraph.edgeFinset_card] at single
        simp only [J,← Nat.card_eq_fintype_card] at single order ⊢
        rw [order,eq,Nat.choose_self] at single
        omega
    have eA := bound A ltA (by omega)
    have eB := bound B ltB (by omega)
    have edges := edge_count_le A B cover
    omega

end PlanarWL.BipartiteEuler
