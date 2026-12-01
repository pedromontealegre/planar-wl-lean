import PlanarWL.SingleBoundary

/-! Selección del ciclo de la sección 4 y reconstrucción uniforme para
una familia visible una vez construidos sus dibujos armónicos. -/

namespace PlanarWL

variable {V I : Type*} {J : SimpleGraph V}

private theorem reach_in_superset {A B : Set V} (sub : A ⊆ B) (component : (J.induce A).Preconnected)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (J.induce B).Reachable ⟨x,sub hx⟩ ⟨y,sub hy⟩ :=
  (component ⟨x,hx⟩ ⟨y,hy⟩).map (J.induceHomOfLE sub).toHom

private theorem exit_edge (connected : J.Preconnected) {A : Set V} {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, J.Adj u v := by
  by_contra none
  have inside (v : V) (p : Relation.ReflTransGen J.Adj x v) : v ∈ A := by
    induction p with
    | refl => exact hx
    | @tail u v _ adj ih => exact by_contra fun out => none ⟨u,ih,v,out,adj⟩
  exact hy (inside y ((J.reachable_iff_reflTransGen _ _).mp (connected x y)))

variable [Fintype V] [Fintype I]

/-- De una familia finita de conjuntos conexos y disjuntos siempre puede
suprimirse uno de modo que todos los otros queden en una componente.
Se maximiza el número de vértices todavía alcanzables desde una raíz. -/
theorem exists_leaf_boundary [Nontrivial I] (connected : J.Preconnected) (family : I → Set V)
    (pieces : ∀ i, (J.induce (family i)).Connected)
    (disjoint : ∀ i j, i ≠ j → Disjoint (family i) (family j)) :
    ∃ i, ∃ z : {v // v ∉ family i}, (∃ j, z.val ∈ family j) ∧
      ∀ t : {v // v ∉ family i}, (∃ j, t.val ∈ family j) → (J.induce (family i)ᶜ).Reachable z t := by
  classical
  obtain ⟨first,second,distinct⟩ := exists_pair_ne I
  obtain ⟨r⟩ := (pieces first).nonempty
  let Choice := {i // r.val ∉ family i}
  let root (i : Choice) : {v // v ∉ family i.val} := ⟨r,i.property⟩
  let comp (i : Choice) := patchSet J (family i.val) (root i)
  let card (i : Choice) := (comp i).toFinite.toFinset.card
  have secondOK : r.val ∉ family second := Set.disjoint_left.mp (disjoint _ _ distinct) r.property
  obtain ⟨i,_,largest⟩ := Finset.univ.exists_max_image card ⟨⟨second,secondOK⟩,Finset.mem_univ _⟩
  refine ⟨i.val,root i,⟨first,r.property⟩,?_⟩
  rintro t ⟨j,tj⟩
  by_contra separated
  have ij : i.val ≠ j := fun equal => t.property (equal ▸ tj)
  have sub : family j ⊆ (family i.val)ᶜ := fun _ hv h => Set.disjoint_left.mp (disjoint _ _ ij) h hv
  have avoid (v : V) (hv : v ∈ comp i) : v ∉ family j := by
    intro vj
    obtain ⟨_,path⟩ := hv
    exact separated (path.trans (reach_in_superset sub (pieces j).preconnected vj tj))
  have rootMem (k : Choice) : r.val ∈ comp k := ⟨k.property,.refl _⟩
  let k : Choice := ⟨j,avoid _ (rootMem i)⟩
  have smaller : comp i ⊆ comp k := by
    intro v hv
    have keep : comp i ⊆ (family j)ᶜ := fun u hu => avoid u hu
    exact ⟨avoid v hv,reach_in_superset keep (patchSet_connected (J := J) (root i)).preconnected (rootMem i) hv⟩
  obtain ⟨f⟩ := (pieces i.val).nonempty
  have fOut : f.val ∉ comp i := fun ⟨off,_⟩ => off f.property
  obtain ⟨u,hu,v,hv,edge⟩ := exit_edge connected (rootMem i) fOut
  have fi : v ∈ family i.val := patch_contacts_subset (root i) (show v ∈ contacts J (comp i) from ⟨hv,u,hu,edge⟩)
  have offJ : v ∉ family j := Set.disjoint_left.mp (disjoint _ _ ij) fi
  obtain ⟨offU,ru⟩ := smaller hu
  have bigger : v ∈ comp k := ⟨offJ,ru.trans (SimpleGraph.Adj.reachable
    (show (J.induce (family j)ᶜ).Adj ⟨u,offU⟩ ⟨v,offJ⟩ from edge))⟩
  have strict : (comp i).toFinite.toFinset ⊂ (comp k).toFinite.toFinset := by
    refine ⟨fun _ h => (Set.Finite.mem_toFinset _).mpr (smaller ((Set.Finite.mem_toFinset _).mp h)),?_⟩
    exact fun back => hv ((Set.Finite.mem_toFinset _).mp (back ((Set.Finite.mem_toFinset _).mpr bigger)))
  exact (not_le_of_gt (Finset.card_lt_card strict)) (largest k (Finset.mem_univ _))

/-- La parte de reconstrucción del tipo II, para una o varias fronteras.
Las hipótesis geométricas que quedan son la exclusión del modelo de menor
y el dibujo armónico en cada componente del complemento de un ciclo. -/
theorem cycle_family_cases [Nonempty I] {G : Graph V} {n : ℕ} [NeZero n]
    (c : I → ZMod n → V) (size : 3 ≤ n) (inj : ∀ i, Function.Injective (c i))
    (r : StableColor → Prop) (vis : ∀ i, VisibleCycle G r (fun k : ℤ => c i k))
    (con : ∀ i, (G.graph.induce (Set.range (c i))).Connected)
    (disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (mark : StableColor → Prop) (union : ∀ v, v ∈ markedSet G mark ↔ ∃ i, v ∈ Set.range (c i))
    (E : V → V → Prop) (coherent : Agrees G G E E) (classes : ∀ i j v, E v (c i j) ↔ v ∈ Set.range (c i))
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (drawing : ∀ i k, Drawing (G.graph.induce {v | v ∉ Set.range (c i) ∧ diskIndex G.graph (Set.range (c i)) v = k})
      (fun v => harmonicPolygon G (c i) v)) : HasDrawnWordCycle G ∨ HasMirrorRoot G ∨ HasPlaneAfterTwo G := by
  classical
  rcases subsingleton_or_nontrivial I with one | many
  · let i := Classical.choice (inferInstance : Nonempty I)
    have eq : Set.range (c i) = markedSet G mark := by
      ext v
      rw [union v]
      exact ⟨fun h => ⟨i,h⟩,fun ⟨j,h⟩ => one.elim j i ▸ h⟩
    exact single_cycle_cases (c i) size (inj i) r (vis i) mark eq three exclude (drawing i)
  · haveI := many
    have pre := three.2 ∅ (by simp)
    rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
    obtain ⟨i,z,marked,rest⟩ := exists_leaf_boundary (G.graph.induceUnivIso.preconnected_iff.mp pre)
      (fun j => Set.range (c j)) con disjoint
    left
    have diagonal : Agrees G G (fun _ u => u ∈ markedSet G mark) (fun _ u => u ∈ markedSet G mark) := by
      intro x y u v h
      exact congrArg mark (profile_right_endpoint h)
    exact drawn_cycle_of_leaf_family (c i) size r (vis i) (markedSet G mark) E diagonal coherent
      (fun j => (union _).mpr ⟨i,j,rfl⟩) (classes i) three exclude (drawing i)
      ⟨z,(union _).mpr marked,fun t ht => rest t ((union _).mp ht)⟩

end PlanarWL
