import PlanarWL.Reconstruction
import PlanarWL.Planarity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Data.Fintype.BigOperators

/-! Una equivalencia binaria empareja las componentes conexas con sus
multiplicidades. La prueba admite componentes repetidas y el grafo vacío. -/

namespace PlanarWL

open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

def Graph.induce (G : Graph V) (S : Set V) : Graph S :=
  ⟨G.graph.induce S, fun x => G.vertex x, fun x y => G.arc x y⟩

omit [Fintype V] in
private theorem induced_edge (G : Graph V) (S : Set V) (x y : S) :
    (G.induce S).edge x y = G.edge x y := by
  unfold Graph.edge Graph.induce
  rfl

omit [Fintype V] in
private theorem induced_atom (G : Graph V) (S : Set V) (i j : S) :
    atom (G.induce S) i j = atom G i j := by simp only [atom, induced_edge, Subtype.ext_iff]; rfl

omit [Fintype V] in
theorem planar_induce {K : SimpleGraph V} (planar : Planar K) (S : Set V) : Planar (K.induce S) := by
  obtain ⟨p,inj,vertex,edges⟩ := planar
  refine ⟨fun x => p x.val, inj.comp Subtype.val_injective, ?_, ?_⟩
  · intro u v x adj hu hv
    exact vertex u v x adj (fun h => hu (Subtype.ext h)) (fun h => hv (Subtype.ext h))
  · intro u v x y adj adj' h k
    exact edges u v x y adj adj' (fun ⟨a,b⟩ => h ⟨Subtype.ext a,Subtype.ext b⟩)
      (fun ⟨a,b⟩ => k ⟨Subtype.ext a,Subtype.ext b⟩)

private theorem reaches_of_profile {x y : V} {a b : W} (h : profile G x y = profile H a b)
    (reach : G.graph.Reachable x y) : H.graph.Reachable a b := by
  have path := (G.graph.reachable_iff_reflTransGen _ _).mp reach
  clear reach
  induction path generalizing a b with
  | refl => exact (profile_diagonal h).mp rfl ▸ SimpleGraph.Reachable.refl _
  | @tail i j _ edge ih =>
    obtain ⟨f,hf⟩ := match_witnesses h
    exact (ih (hf i).1).trans (((adj_of_atom (profile_atom (hf i).2)).mp edge).reachable)

theorem profile_reachable {x y : V} {a b : W} (h : profile G x y = profile H a b) :
    G.graph.Reachable x y ↔ H.graph.Reachable a b :=
  ⟨reaches_of_profile h, reaches_of_profile h.symm⟩

omit [Fintype V] in
private theorem mem_iff_reaches {K : SimpleGraph V} (C : K.ConnectedComponent) (x : C.supp) (v : V) :
    v ∈ C.supp ↔ K.Reachable x v := by
  rw [← SimpleGraph.ConnectedComponent.eq, C.mem_supp_iff, x.property]
  exact eq_comm

/-- Borrar una unión de clases diagonales conserva la comparabilidad de
los pares supervivientes, incluidos sus caminos en el subgrafo inducido. -/
theorem profile_induce_marked {S : Set V} {T : Set W}
    (mark : ∀ i j, profile G i i = profile H j j → (i ∈ S ↔ j ∈ T))
    {x y : S} {u v : T} (h : profile G x y = profile H u v) :
    profile (G.induce S) x y = profile (H.induce T) u v := by
  funext n
  change two _ n x y = two _ n u v
  induction n generalizing x y u v with
  | zero => exact (induced_atom _ _ _ _).trans ((profile_atom h).trans (induced_atom _ _ _ _).symm)
  | succ n ih =>
    obtain ⟨f,hf⟩ := match_witnesses h
    let e := f.subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T)) fun i => mark i (f i) (profile_right_endpoint (hf i).1)
    exact Prod.ext (ih h) (bag_congr e fun i => Prod.ext (ih (hf i).1) (ih (hf i).2))

theorem reachable_induce_marked {S : Set V} {T : Set W}
    (mark : ∀ i j, profile G i i = profile H j j → (i ∈ S ↔ j ∈ T))
    {x y : S} {u v : T} (h : profile G x y = profile H u v) :
    (G.graph.induce S).Reachable x y ↔ (H.graph.induce T).Reachable u v :=
  profile_reachable (profile_induce_marked (x := x) (y := y) (u := u) (v := v) mark h)

private theorem restrict_witnesses (C : G.graph.ConnectedComponent) (D : H.graph.ConnectedComponent)
    {x y : C.supp} {a b : D.supp} (h : profile G x y = profile H a b) :
    ∃ f : C.supp ≃ D.supp, ∀ v : C.supp,
      profile G x v = profile H a (f v) ∧ profile G v y = profile H (f v) b := by
  obtain ⟨e,he⟩ := match_witnesses h
  let inside (v : V) := (mem_iff_reaches C x v).trans
    ((profile_reachable (he v).1).trans (mem_iff_reaches D a (e v)).symm)
  exact ⟨e.subtypeEquiv inside, fun v => he v⟩

/-- Un color ambiente determina el color de la pareja dentro de su componente. -/
theorem component_profile (C : G.graph.ConnectedComponent) (D : H.graph.ConnectedComponent)
    {x y : C.supp} {a b : D.supp} (h : profile G x y = profile H a b) :
    profile (G.induce C.supp) x y = profile (H.induce D.supp) a b := by
  funext t
  change two _ t x y = two _ t a b
  induction t generalizing x y a b with
  | zero =>
    exact (induced_atom _ _ _ _).trans ((profile_atom h).trans (induced_atom _ _ _ _).symm)
  | succ t ih =>
    obtain ⟨f,hf⟩ := restrict_witnesses C D h
    exact Prod.ext (ih h) (bag_congr f fun v => Prod.ext (ih (hf v).1) (ih (hf v).2))

noncomputable def componentBag {I F : Type*} [Fintype I] (K : SimpleGraph I) (label : I → F)
    (C : K.ConnectedComponent) := bag fun x : C.supp => label x

theorem componentBag_eq_iff {I J F : Type*} [Fintype I] [Fintype J]
    (K : SimpleGraph I) (L : SimpleGraph J) (a : I → F) (b : J → F)
    (C : K.ConnectedComponent) (D : L.ConnectedComponent) :
    componentBag K a C = componentBag L b D ↔ ∃ e : C.supp ≃ D.supp, ∀ x, a x.val = b (e x).val :=
  bag_eq_iff _ _

private noncomputable abbrev signature (G : Graph V) := componentBag G.graph (fun x => profile G x x)

private theorem fiber_card {I F : Type*} [Fintype I] (K : SimpleGraph I) (label : I → F)
    (C : K.ConnectedComponent) :
    Fintype.card {x // K.connectedComponentMk x = C} = (componentBag K label C).card :=
  (Fintype.card_congr (show {x // K.connectedComponentMk x = C} ≃ C.supp from Equiv.refl _)).trans
    (Multiset.card_map _ _).symm

private theorem no_empty_signature {I F : Type*} [Fintype I] (K : SimpleGraph I) (label : I → F)
    (s : Multiset F) (hs : s.card = 0) : IsEmpty {c // componentBag K label c = s} := by
  constructor
  rintro ⟨c,h⟩
  have pos := Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr c.nonempty_supp)
  exact pos.ne' ((Multiset.card_map _ _).symm.trans ((congrArg Multiset.card h).trans hs))

private theorem signature_of_diagonal (C : G.graph.ConnectedComponent) (D : H.graph.ConnectedComponent)
    {x : C.supp} {y : D.supp} (h : profile G x x = profile H y y) : signature G C = signature H D := by
  obtain ⟨e,he⟩ := restrict_witnesses C D h
  exact bag_congr e fun i => profile_right_endpoint (he i).1

private theorem weighted_fiber {I C T : Type*} [Fintype I] [Fintype C]
    (cls : I → C) (f : C → Multiset T) (sized : ∀ c, Fintype.card {x // cls x = c} = (f c).card)
    (s : Multiset T) :
    Fintype.card {x // f (cls x) = s} = Fintype.card {c // f c = s} * s.card := by
  let e : (Σ c : {c // f c = s}, {x // cls x = c.val}) ≃ {x // f (cls x) = s} :=
    { toFun := fun t => ⟨t.2.val, (congrArg f t.2.property).trans t.1.property⟩
      invFun := fun x => ⟨⟨cls x,x.property⟩,⟨x,rfl⟩⟩
      left_inv := by rintro ⟨⟨c,hs⟩,⟨x,hx⟩⟩; change cls x = c at hx; subst c; rfl
      right_inv := by intro x; rfl }
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ = ∑ _c : {c // f c = s}, s.card := Finset.sum_congr rfl fun c _ => (sized _).trans (congrArg Multiset.card c.property)
    _ = _ := by simp

theorem diagonal_matching (eqv : TwoEquivalent G H) :
    ∃ e : V ≃ W, ∀ x, profile G x x = profile H (e x) (e x) := by
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  by_cases inhabited : Nonempty V
  · obtain ⟨a⟩ := inhabited
    obtain ⟨f,hf⟩ := match_witnesses (he (a,a))
    exact ⟨f,fun x => profile_right_endpoint (hf x).1⟩
  · haveI : IsEmpty V := not_nonempty_iff.mp inhabited
    haveI : IsEmpty W := ⟨fun w => isEmptyElim (e.symm (w,w)).1⟩
    exact ⟨Equiv.equivOfIsEmpty V W, fun x => isEmptyElim x⟩

/-- Un emparejamiento de vértices que conserva la bolsa de su componente
induce un emparejamiento de componentes con todas sus multiplicidades. -/
theorem match_component_bags {I J F : Type*} [Fintype I] [Fintype J]
    (K : SimpleGraph I) (L : SimpleGraph J) (left : I → F) (right : J → F) (f : I ≃ J)
    (labels : ∀ x, componentBag K left (K.connectedComponentMk x) = componentBag L right (L.connectedComponentMk (f x))) :
    ∃ e : K.ConnectedComponent ≃ L.ConnectedComponent, ∀ c, componentBag K left c = componentBag L right (e c) := by
  have multiplicity (s) : Fintype.card {c // componentBag K left c = s} = Fintype.card {c // componentBag L right c = s} := by
    by_cases hs : s.card = 0
    · haveI := no_empty_signature K left s hs
      haveI := no_empty_signature L right s hs
      simp
    · have total := Fintype.card_congr (f.subtypeEquiv (p := fun x => componentBag K left (K.connectedComponentMk x) = s)
          (q := fun y => componentBag L right (L.connectedComponentMk y) = s) fun x => (labels x).congr_left)
      rw [weighted_fiber _ _ (fiber_card K left),weighted_fiber _ _ (fiber_card L right)] at total
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs) total
  let fibers := fun s => Fintype.equivOfCardEq (multiplicity s)
  exact ⟨Equiv.ofFiberEquiv fibers,fun c => (Equiv.ofFiberEquiv_map fibers c).symm⟩

/-- La equivalencia global proporciona una biyección de componentes.
Cada par emparejado es indistinguible al ejecutar 2-WL dentro de él. -/
theorem match_components (eqv : TwoEquivalent G H) :
    ∃ e : G.graph.ConnectedComponent ≃ H.graph.ConnectedComponent, ∀ C,
      TwoEquivalent (G.induce C.supp) (H.induce (e C).supp) := by
  obtain ⟨f,hf⟩ := diagonal_matching eqv
  obtain ⟨e,bags⟩ := match_component_bags G.graph H.graph (fun x => profile G x x) (fun u => profile H u u) f
    (fun x => signature_of_diagonal _ _ (x := ⟨x,rfl⟩) (y := ⟨f x,rfl⟩) (hf x))
  refine ⟨e,fun c => ?_⟩
  have same := bags c
  obtain ⟨k,hk⟩ := (bag_eq_iff _ _).mp same
  obtain ⟨x,hx⟩ := c.nonempty_supp
  exact twoEquivalent_of_diagonal (component_profile c (e c) (hk ⟨x,hx⟩))

omit [Fintype V] [Fintype W] in
private theorem assemble (e : G.graph.ConnectedComponent ≃ H.graph.ConnectedComponent)
    (f : ∀ c : G.graph.ConnectedComponent, Iso (G.induce c.supp) (H.induce (e c).supp)) : Nonempty (Iso G H) := by
  let splitG := Equiv.sigmaFiberEquiv G.graph.connectedComponentMk
  let splitH := Equiv.sigmaFiberEquiv H.graph.connectedComponentMk
  let k : V ≃ W := splitG.symm.trans ((Equiv.sigmaCongr e (fun c => (f c).bij)).trans splitH)
  have act (c : G.graph.ConnectedComponent) (x : c.supp) : k x = ((f c).bij x).val := by
    rcases x with ⟨x,rfl⟩
    rfl
  have component (x : V) : H.graph.connectedComponentMk (k x) = e (G.graph.connectedComponentMk x) := by
    rw [act (G.graph.connectedComponentMk x) ⟨x,rfl⟩]
    exact ((f _).bij ⟨x,rfl⟩).property
  refine ⟨⟨k, fun x => ?_, fun x y => ?_⟩⟩
  · rw [act (G.graph.connectedComponentMk x) ⟨x,rfl⟩]
    exact (f _).vertex ⟨x,rfl⟩
  · by_cases together : G.graph.connectedComponentMk x = G.graph.connectedComponentMk y
    · let c := G.graph.connectedComponentMk x
      let u : c.supp := ⟨x,rfl⟩
      let v : c.supp := ⟨y,together.symm⟩
      have edges := (f c).edge u v
      rw [induced_edge, induced_edge, ← act c u, ← act c v] at edges
      exact edges
    · have noG : ¬ G.graph.Adj x y := fun h => together (SimpleGraph.ConnectedComponent.sound h.reachable)
      have noH : ¬ H.graph.Adj (k x) (k y) := by
        intro h
        have same := SimpleGraph.ConnectedComponent.sound h.reachable
        rw [component, component] at same
        exact together (e.injective same)
      simp only [Graph.edge, if_neg noG, if_neg noH]

theorem identifies_of_components (eqv : TwoEquivalent G H)
    (pieces : ∀ (c : G.graph.ConnectedComponent) (d : H.graph.ConnectedComponent),
      ∀ [Fintype c.supp] [Fintype d.supp],
      TwoEquivalent (G.induce c.supp) (H.induce d.supp) → Nonempty (Iso (G.induce c.supp) (H.induce d.supp))) :
    Nonempty (Iso G H) := by
  obtain ⟨e,he⟩ := match_components eqv
  exact assemble e fun c => (pieces c (e c) (he c)).some

end PlanarWL
