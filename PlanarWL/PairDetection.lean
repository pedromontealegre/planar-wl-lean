import PlanarWL.ContactTorso
import PlanarWL.CycleFamily

/-! Torsos y ciclos visibles en el estudio de los separadores de dos vértices.
La detección incondicional se demuestra en `PairSeparatorTheorem`. -/

namespace PlanarWL
namespace PairDetection
open scoped Classical
open PairGluing

variable {V W : Type*} {K : SimpleGraph V}

def Separates (K : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ (K.induce ({a,b} : Set V)ᶜ).Preconnected

theorem Separates.symm {a b : V} (s : Separates K a b) : Separates K b a := by
  refine ⟨s.1.symm,?_⟩
  rw [Set.pair_comm b a]
  exact s.2

private theorem pair_mem {a b : V} {c d : W} (e : V ≃ W) (ea : e a = c) (eb : e b = d) (x : V) :
    x ∈ ({a,b} : Set V) ↔ e x ∈ ({c,d} : Set W) := by
  rw [← ea,← eb]
  simp

private theorem residual_trace {S : Set V} {a b : S} :
    ((ContactTorso.graph K S).induce ({a,b} : Set S)ᶜ).Preconnected ↔
    ∀ x y : {v : V // v ∉ ({a.val,b.val} : Set V)}, x.val ∈ S → y.val ∈ S →
      (K.induce ({a.val,b.val} : Set V)ᶜ).Reachable x y := by
  let D : Set V := {a.val,b.val}
  have sub : D ⊆ S := by
    intro t ht
    rcases ht with h | h
    · exact h ▸ a.property
    · exact (Set.mem_singleton_iff.mp h) ▸ b.property
  have sets : ({a,b} : Set S)ᶜ = {x : S | x.val ∉ D} := by
    ext x
    simp [D,Subtype.ext_iff]
  rw [sets]
  constructor
  · intro pre x y hx hy
    exact (ContactTorso.reachable_iff sub ⟨⟨x,hx⟩,x.property⟩ ⟨⟨y,hy⟩,y.property⟩).mp (pre _ _)
  · intro pre x y
    exact (ContactTorso.reachable_iff sub x y).mpr (pre ⟨_,x.property⟩ ⟨_,y.property⟩ x.val.property y.val.property)

private theorem trace_preconnected {S : Set V} (pre : K.Preconnected) : (ContactTorso.graph K S).Preconnected := by
  let C := ContactTorso.graph K S
  intro a b
  have reach : (K.induce (∅ : Set V)ᶜ).Reachable ⟨a.val,by simp⟩ ⟨b.val,by simp⟩ := by
    let f : K →g K.induce (∅ : Set V)ᶜ := ⟨fun x => ⟨x,by simp⟩,fun e => e⟩
    exact (pre a b).map f
  have compressed := (ContactTorso.reachable_iff (K := K) (S := S) (D := ∅) (Set.empty_subset _)
    ⟨a,by simp⟩ ⟨b,by simp⟩).mpr reach
  exact compressed.map (SimpleGraph.Embedding.induce _).toHom

private theorem trace_no_cut {S : Set V} (noCut : ∀ z, (K.induce {v | v ≠ z}).Preconnected) (a : S) :
    ((ContactTorso.graph K S).induce {x | x ≠ a}).Preconnected := by
  have sets : {x : S | x ≠ a} = ({a,a} : Set S)ᶜ := by ext; simp
  rw [sets,residual_trace]
  intro x y _ _
  have eq : ({a.val,a.val} : Set V)ᶜ = {v | v ≠ a.val} := by ext; simp
  have pre : (K.induce ({a.val,a.val} : Set V)ᶜ).Preconnected := eq ▸ noCut a
  exact pre x y

private theorem preconnected_of_iso_at_pair {A : Graph V} {B : Graph W} (k : Iso A B)
    {a b : V} {c d : W} (ka : k.bij a = c) (kb : k.bij b = d)
    (pre : (B.graph.induce ({c,d} : Set W)ᶜ).Preconnected) :
    (A.graph.induce ({a,b} : Set V)ᶜ).Preconnected := by
  let e := k.bij.subtypeEquiv (p := fun x => x ∉ ({a,b} : Set V)) (q := fun y => y ∉ ({c,d} : Set W))
    (fun x => (pair_mem k.bij ka kb x).not)
  let back : B.graph.induce ({c,d} : Set W)ᶜ →g A.graph.induce ({a,b} : Set V)ᶜ :=
    ⟨e.symm,fun {u v} h => (k.adj (e.symm u) (e.symm v)).mpr (by
      simpa only [show k.bij (e.symm u).val = u.val from congrArg Subtype.val (e.apply_symm_apply u),
        show k.bij (e.symm v).val = v.val from congrArg Subtype.val (e.apply_symm_apply v)] using h)⟩
  intro x y
  have reach := (pre (e x) (e y)).map back
  change (A.graph.induce _).Reachable (e.symm (e x)) (e.symm (e y)) at reach
  simpa only [e.symm_apply_apply] using reach

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- Tras fijar la fila, dos columnas de nombres prescritos pueden emparejarse
simultáneamente. Las demás columnas conservan sus multiplicidades. -/
theorem match_row_at_two {x a b : V} {u c d : W} (ab : a ≠ b) (cd : c ≠ d)
    (ac : profile G x a = profile H u c) (bd : profile G x b = profile H u d) :
    ∃ g : V ≃ W, g a = c ∧ g b = d ∧ ∀ t, profile G x t = profile H u (g t) := by
  classical
  obtain ⟨f,fa,hf⟩ := match_witnesses_at (profile_right_endpoint (profile_reverse ac)) ac (profile_reverse ac)
  let g := f.trans (Equiv.swap (f b) d)
  have cfb : c ≠ f b := fa ▸ f.injective.ne ab
  refine ⟨g,?_,Equiv.swap_apply_left ..,?_⟩
  · change Equiv.swap (f b) d (f a) = c
    rw [fa,Equiv.swap_apply_of_ne_of_ne cfb cd]
  · intro t
    exact (hf t).1.trans (Equiv.apply_swap_eq_self (v := fun i => profile H u i) ((hf b).1.symm.trans bd) (f t)).symm

theorem firstHit_agrees {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {x a : V} {u c : W} (h : profile G x a = profile H u c) :
    HitWalk G.graph (· ∈ S) a x ↔ HitWalk H.graph (· ∈ T) c u := by
  rw [← hitLimit_pos_iff G,← hitLimit_pos_iff H]
  have eq := hitLimit_agrees (transition_agrees G H)
    (S := (· ∈ S)) (S' := (· ∈ T)) (E := fun v _ => v ∈ S) (E' := fun w _ => w ∈ T)
    (fun {_ _ _ _} h => propext (mark (profile_right_endpoint h)))
    (fun {_ _ _ _} h => propext (mark (profile_right_endpoint (profile_reverse h)))) h
  rw [eq]

/-- Las tres parejas del triángulo deciden si, tras el borrado, la
componente de x contiene algún otro vértice de los colores marcados. -/
theorem reaches_other_agrees {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {a b : V} {c d : W} (ab : a ≠ b) (cd : c ≠ d)
    (sub : ({a,b} : Set V) ⊆ S) (sub' : ({c,d} : Set W) ⊆ T)
    {x : {i : V // i ∉ ({a,b} : Set V)}} {u : {i : W // i ∉ ({c,d} : Set W)}}
    (ac : profile G x a = profile H u c) (bd : profile G x b = profile H u d) :
    ReachesOther G.graph {a,b} S x ↔ ReachesOther H.graph {c,d} T u := by
  rw [← hit_other_iff sub,← hit_other_iff sub']
  obtain ⟨g,ga,gb,hg⟩ := match_row_at_two ab cd ac bd
  constructor
  · rintro ⟨t,ht,hit⟩
    exact ⟨g t,(pair_mem g ga gb t).not.mp ht,(firstHit_agrees mark (hg t)).mp hit⟩
  · rintro ⟨z,hz,hit⟩
    obtain ⟨t,rfl⟩ := g.surjective z
    exact ⟨t,(pair_mem g ga gb t).not.mpr hz,(firstHit_agrees mark (hg t)).mpr hit⟩

private theorem preconnected_marked {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (eqv : TwoEquivalent G H) (pre : (H.graph.induce T).Preconnected) : (G.graph.induce S).Preconnected := by
  obtain ⟨e,he⟩ := twoEquivalent_iff.mp eqv
  intro x y
  let u := (e (x.val,y.val)).1
  let v := (e (x.val,y.val)).2
  have pair : profile G x y = profile H u v := he (x.val,y.val)
  exact (reachable_induce_marked (x := x) (y := y)
    (u := ⟨u,(mark (profile_right_endpoint (profile_reverse pair))).mp x.property⟩)
    (v := ⟨v,(mark (profile_right_endpoint pair)).mp y.property⟩) (fun _ _ h => mark h) pair).mpr (pre _ _)

/-- Si el torso queda separado, basta que tenga un ciclo visible que lo
recorra. La prueba cubre también todos los casos en que el torso permanece
conexo, incluidas las componentes sin ningún clavo superviviente. -/
theorem detects_at_trace {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (a b : S) (c d : T) (pair : profile G a b = profile H c d) (sep : Separates G.graph a.val b.val)
    (cycle : Separates (ContactTorso.graph G.graph S) a b →
      ∃ r p, VisibleCycle (uncolored (ContactTorso.graph G.graph S)) r p ∧ Function.Surjective p) :
    Separates H.graph c.val d.val := by
  classical
  let D : Set V := {a.val,b.val}
  let E : Set W := {c.val,d.val}
  have sub : D ⊆ S := Set.insert_subset a.property (Set.singleton_subset_iff.mpr b.property)
  have sub' : E ⊆ T := Set.insert_subset c.property (Set.singleton_subset_iff.mpr d.property)
  have ne : c.val ≠ d.val := (profile_diagonal pair).not.mp sep.1
  refine ⟨ne,fun pre => ?_⟩
  obtain ⟨f,hf⟩ := match_witnesses pair
  have fa : f a = c.val := ((profile_diagonal (hf a).1).mp rfl).symm
  have fb : f b = d.val := (profile_diagonal (hf b).2).mp rfl
  have inPair (x : V) : x ∈ D ↔ f x ∈ E := pair_mem f fa fb x
  by_cases extra : ∃ z : {x // x ∉ D}, z.val ∈ S
  · obtain ⟨z,hz⟩ := extra
    have fz : f z ∈ T := (mark (profile_right_endpoint (hf z).1)).mp hz
    have fz' : f z ∉ E := (inPair z).not.mp z.property
    have access (x : {i // i ∉ D}) : ReachesOther G.graph D S x := by
      let u : {j // j ∉ E} := ⟨f x,(inPair x).not.mp x.property⟩
      exact (reaches_other_agrees mark sep.1 ne sub sub' (x := x) (u := u)
        (profile_reverse (hf x).1) (hf x).2).mpr ⟨⟨f z,fz'⟩,fz,pre _ _⟩
    have traceCut : Separates (ContactTorso.graph G.graph S) a b := by
      refine ⟨fun eq => sep.1 (congrArg Subtype.val eq),fun tr => sep.2 (fun x y => ?_)⟩
      obtain ⟨i,hi,xi⟩ := access x
      obtain ⟨j,hj,yj⟩ := access y
      exact xi.trans (((residual_trace.mp tr) i j hi hj).trans yj.symm)
    obtain ⟨r,p,order,onto⟩ := cycle traceCut
    obtain ⟨k,ka,kb⟩ := order.iso_at_pair onto (ContactTorso.profile_agrees mark pair)
    have target : ((ContactTorso.graph H.graph T).induce ({c,d} : Set T)ᶜ).Preconnected :=
      residual_trace.mpr (fun x y _ _ => pre x y)
    exact traceCut.2 (preconnected_of_iso_at_pair k ka kb target)
  · have small (x : V) : x ∈ S ↔ x ∈ D :=
      ⟨fun hx => by_contra fun outside => extra ⟨⟨x,outside⟩,hx⟩,fun h => sub h⟩
    have small' (u : W) : u ∈ T ↔ u ∈ E := by
      obtain ⟨x,rfl⟩ := f.surjective u
      exact (mark (profile_right_endpoint (hf x).1)).symm.trans ((small x).trans (inPair x))
    have off : MarkedTogether G H Dᶜ Eᶜ := fun {x u} h => ((small x).symm.trans ((mark h).trans (small' u))).not
    exact sep.2 (preconnected_marked off (twoEquivalent_of_diagonal (profile_right_endpoint pair)) pre)

/-- Una numeración cíclica del grafo subyacente, con sus dos vecinos distintos. -/
def CycleOrder (K : SimpleGraph V) : Prop :=
  ∃ p : ℤ → V, Function.Surjective p ∧ (∀ i, p (i-1) ≠ p (i+1)) ∧
    ∀ i x, K.Adj x (p i) ↔ x = p (i-1) ∨ x = p (i+1)

theorem visible_of_cycle_order (G : Graph V) (order : CycleOrder G.graph) :
    ∃ r p, VisibleCycle G r p ∧ Function.Surjective p := by
  obtain ⟨p,onto,dist,adj⟩ := order
  refine ⟨fun t => (t 0).edge.isSome,p,⟨dist,?_⟩,onto⟩
  intro i x
  exact (G.adj_iff_edge x (p i)).symm.trans (adj i x)

theorem cycle_order_orbits (G : Graph V) (H : Graph W) (order : CycleOrder G.graph) : LiftsOrbits G H := by
  obtain ⟨r,p,cycle,onto⟩ := visible_of_cycle_order G order
  intro z w diag
  obtain ⟨f,at_z,_⟩ := cycle.iso_at_pair onto diag
  exact ⟨f,at_z⟩

/-- Enunciado de rigidez para los colores de los extremos de un separador.
El grafo de `TwoColorCounterexample` refuta esta formulación. -/
def TwoColorCycleRigidity : Prop :=
  ∀ {I : Type} [Fintype I] (K : SimpleGraph I) (a b : I),
    K.Preconnected → (∀ z, (K.induce {v | v ≠ z}).Preconnected) →
    (∀ x, profile (uncolored K) x x = profile (uncolored K) a a ∨
      profile (uncolored K) x x = profile (uncolored K) b b) →
    Separates K a b → CycleOrder K

/-- Teorema 30 de Kiefer y Neuen, deducido del resultado de estructura de
uno o dos colores. El candidato es arbitrario y los grafos pueden llevar
colores iniciales de vértices y de arcos. -/
theorem detects_of_rigidity (rigid : TwoColorCycleRigidity) {I J : Type} [Fintype I] [Fintype J]
    {A : Graph I} {B : Graph J} (pre : A.graph.Preconnected) (cut : ∀ z, (A.graph.induce {v | v ≠ z}).Preconnected)
    {a b : I} {c d : J} (pair : profile A a b = profile B c d) (sep : Separates A.graph a b) :
    Separates B.graph c d := by
  classical
  let S : Set I := {x | profile A x x = profile A a a ∨ profile A x x = profile A b b}
  let T : Set J := {x | profile B x x = profile B c c ∨ profile B x x = profile B d d}
  have mark : MarkedTogether A B S T := by
    intro x y h
    change (_ = _ ∨ _ = _) ↔ (_ = _ ∨ _ = _)
    rw [h,profile_right_endpoint pair,profile_right_endpoint (profile_reverse pair)]
  letI : Fintype S := @Subtype.fintype I (· ∈ S) (fun i => Classical.propDecidable (i ∈ S)) _
  let a' : S := ⟨a,Or.inl rfl⟩
  let b' : S := ⟨b,Or.inr rfl⟩
  apply detects_at_trace mark a' b' ⟨c,Or.inl rfl⟩ ⟨d,Or.inr rfl⟩ pair sep
  intro splits
  have self : MarkedTogether A A S S := fun {_ _} h => or_congr (h.congr_left) (h.congr_left)
  refine visible_of_cycle_order (uncolored (ContactTorso.graph A.graph S)) (rigid _ a' b' (trace_preconnected pre) (trace_no_cut cut) ?_ splits)
  intro x
  rcases x.property with h | h
  · exact Or.inl (ContactTorso.profile_agrees (a := x) (b := x) (c := a') (d := a') self h)
  · exact Or.inr (ContactTorso.profile_agrees (a := x) (b := x) (c := b') (d := b') self h)

def separatorVertices (K : SimpleGraph V) : Set V := {x | ∃ y, Separates K x y}

theorem separator_vertices_marked (rigid : TwoColorCycleRigidity) {I : Type} [Fintype I] (A : Graph I)
    (pre : A.graph.Preconnected) (cut : ∀ z, (A.graph.induce {v | v ≠ z}).Preconnected) :
    MarkedTogether A A (separatorVertices A.graph) (separatorVertices A.graph) := by
  have forward {x u : I} (h : profile A x x = profile A u u) : x ∈ separatorVertices A.graph → u ∈ separatorVertices A.graph := by
    rintro ⟨y,sep⟩
    obtain ⟨f,hf⟩ := match_witnesses h
    exact ⟨f y,detects_of_rigidity rigid pre cut (hf y).1 sep⟩
  exact fun {_ _} h => ⟨forward h,forward h.symm⟩

end PairDetection
end PlanarWL
