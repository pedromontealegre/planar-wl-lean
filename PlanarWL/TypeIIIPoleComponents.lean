import PlanarWL.TypeIIIComponentContacts
import PlanarWL.TypeIIIModels

/-! Caso de dos polos en el lema 28. Si una marca intermedia toca el
exterior, lo hacen todas y aparece un menor K₃,₃. Si ninguna lo toca,
los dos polos separan el exterior del resto del grafo. -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

theorem ComponentExterior.no_poles (d : ComponentExterior G a b) {m : ℕ}
    (iso : completeBipartiteGraph (Fin 2) (Fin m) ≃g (skeleton G a b).induce d.comp.val.supp)
    (excess : TypeIIIColor (skeleton G a b)) (planar : Planar G.graph) (three : ThreeConnected G.graph) : False := by
  let K := skeleton G a b
  let H := completeBipartiteGraph (Fin 2) (Fin m)
  let f := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype d.comp.val.supp)
  let pole (i : Fin 2) := f (.inl i)
  let mid : Fin m ↪ V := Function.Embedding.inr.trans f
  have inside (x) : f x ∈ d.comp.val.supp := (iso x).property
  have join (i j) : K.Adj (pole i) (mid j) :=
    iso.map_rel_iff.mpr (show H.Adj (.inl i) (.inr j) by simp [H,completeBipartiteGraph])
  have size := pole_size_of_branch (branch_of_edge_excess _ (excess d.comp)) iso
  have mark (i j : Fin m) := (d.transfer (inside (.inr i)) (inside (.inr j))
    (skeleton_two_steps (join 0 i).symm (join 0 j)))
  let P := (Finset.univ : Finset (Fin m)).map mid
  have root : d.root.val ∈ d.patch := ⟨d.root.property,.refl _⟩
  by_cases hit : ∃ i, mid i ∈ d.boundary
  · obtain ⟨i,hi⟩ := hit
    have singleton (x : V) : (G.graph.induce ({x} : Set V)).Connected :=
      (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨x,rfl⟩,fun v => (show v = ⟨x,rfl⟩ from Subtype.ext v.property) ▸ .refl _⟩
    have model : HasK33ContactModel G.graph := by
      refine ⟨{pole 0},{pole 1},d.patch,P,singleton _,singleton _,patchSet_connected _,
        Set.disjoint_singleton_left.mpr (fun eq => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj (f.injective eq))),
        Set.disjoint_singleton_left.mpr (fun mem => mem.choose (inside (.inl 0))),
        Set.disjoint_singleton_left.mpr (fun mem => mem.choose (inside (.inl 1))),by simpa [P] using size,?_⟩
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
      have hits (k : Fin 2) : mid j ∈ contacts G.graph {pole k} := ⟨
        fun eq => Sum.noConfusion (f.injective eq),pole k,rfl,(join k j).1⟩
      exact ⟨hits 0,hits 1,(mark i j).mp hi⟩
    exact forbidsK33_of_bipartiteMinorEdgeBound
      (bipartiteMinorEdgeBound_of_euler planarMinorClosure Tutte.planeSubdivisionFaces) G.graph planar (contact_minor model)
  · let j : Fin m := ⟨0,by omega⟩
    have none (i) : mid i ∉ d.boundary := fun h => hit ⟨i,h⟩
    have count := three_contacts three ⟨d.root.val,root⟩ (fun h => h.choose (inside (.inr j))) (none j)
    have bound : d.boundary.toFinite.toFinset ⊆ {pole 0,pole 1} := by
      intro x hx
      have touch : x ∈ d.boundary := (Set.Finite.mem_toFinset _).mp hx
      let v : d.comp.val.supp := ⟨x,patch_contacts_subset d.root touch⟩
      obtain ⟨i|i,hi⟩ := iso.surjective v
      · have eq : pole i = x := congrArg Subtype.val hi
        fin_cases i <;> simp [←eq]
      · have eq : mid i = x := congrArg Subtype.val hi
        exact (none i (eq ▸ touch)).elim
    have ub := Finset.card_le_card bound
    have pair := Finset.card_insert_le (pole 0) {pole 1}
    rw [Finset.card_singleton] at pair
    omega

end PlanarWL.Article
