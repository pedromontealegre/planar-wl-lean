import PlanarWL.ContactSeparation

/-! Elección de un ciclo de frontera cuando hay otros ciclos marcados.
El indicador de acceso a otro ciclo es una función del color de una
pareja. Distingue los dos discos de soporte completo. -/

namespace PlanarWL

variable {V : Type*} {J : SimpleGraph V}

def ReachesOther (J : SimpleGraph V) (F S : Set V) (x : {v // v ∉ F}) : Prop :=
  ∃ t : {v // v ∉ F}, t.val ∈ S ∧ (J.induce Fᶜ).Reachable x t

theorem hit_other_iff {F S : Set V} (sub : F ⊆ S) (x : {v // v ∉ F}) :
    (∃ u ∉ F, HitWalk J (· ∈ S) u x) ↔ ReachesOther J F S x := by
  let K := J.induce Fᶜ
  constructor
  · rintro ⟨u,hu,walk⟩
    have reach {v : V} (p : HitWalk J (· ∈ S) u v) (hv : v ∉ F) :
        K.Reachable ⟨v,hv⟩ ⟨u,hu⟩ := by
      induction p with
      | finish => exact .refl _
      | @step v w outside edge tail ih =>
        have hw : w ∉ F := by
          cases tail with
          | finish => exact hu
          | step notS _ _ => exact fun h => notS (sub h)
        exact (SimpleGraph.Adj.reachable (show K.Adj ⟨v,hv⟩ ⟨w,hw⟩ from edge)).trans (ih hw)
    exact ⟨⟨u,hu⟩,walk.target_mem,reach walk x.property⟩
  · rintro ⟨t,marked,path⟩
    have go (v : {i // i ∉ F}) (walk : Relation.ReflTransGen K.Adj t v) :
        ∃ u ∉ F, HitWalk J (· ∈ S) u v := by
      induction walk with
      | refl => exact ⟨t,t.property,.finish marked⟩
      | @tail a b _ edge ih =>
        by_cases h : b.val ∈ S
        · exact ⟨b,b.property,.finish h⟩
        · obtain ⟨u,off,tail⟩ := ih
          exact ⟨u,off,.step h (J.symm edge) tail⟩
    exact go x ((K.reachable_iff_reflTransGen _ _).mp path.symm)

variable [Fintype V] {G : Graph V}

/-- El primer impacto en otra clase antes de llegar a F se puede leer
en (x,a). Las clases pueden tener el mismo color diagonal. -/
theorem access_by_letter (F S : Set V) (sub : F ⊆ S) (E : V → V → Prop) (a : V)
    (marked : Agrees G G (fun _ u => u ∈ S) (fun _ u => u ∈ S))
    (stops : Agrees G G E E) (classOf : ∀ u, E u a ↔ u ∈ F) :
    ∃ flag : StableColor → Prop, ∀ x : {v // v ∉ F}, flag (profile G x a) ↔ ReachesOther G.graph F S x := by
  let T := hitLimit (transition G) (· ∈ S) (fun v _ => v ∈ S)
  have ht : Agrees G G T T := hitLimit_agrees (transition_agrees G G) marked (by
    intro x v y w h
    exact marked (profile_reverse h))
  let seen (x v : V) := ∃ u, 0 < T x u ∧ ¬ E u v
  have transport {x v y w : V} (h : profile G x v = profile G y w) (s : seen x v) : seen y w := by
    obtain ⟨u,pos,out⟩ := s
    obtain ⟨f,hf⟩ := match_witnesses h
    exact ⟨f u,(ht (hf u).1) ▸ pos,fun k => out ((stops (hf u).2).mpr k)⟩
  let color (t : V × V) := profile G t.1 t.2
  let value (t : V × V) := seen t.1 t.2
  have factors : value.FactorsThrough color := fun _ _ h => propext ⟨transport h,transport h.symm⟩
  refine ⟨Function.extend color value (fun _ => False),fun x => ?_⟩
  apply (Iff.of_eq (factors.extend_apply _ (x.val,a))).trans
  apply Iff.trans _ (hit_other_iff sub x)
  constructor
  · rintro ⟨u,pos,out⟩
    exact ⟨u,(classOf u).not.mp out,(hitLimit_pos_iff G (· ∈ S) _ _).mp pos⟩
  · rintro ⟨u,out,path⟩
    exact ⟨u,(hitLimit_pos_iff G (· ∈ S) _ _).mpr path,(classOf u).not.mpr out⟩

/-- Si todos los demás vértices marcados quedan en una sola componente
del complemento de F, los soportes y el indicador de acceso identifican
las regiones de los dibujos armónicos. -/
theorem drawn_cycle_of_leaf_family {n : ℕ} [NeZero n] (c : ZMod n → V) (size : 3 ≤ n)
    (r : StableColor → Prop) (visible : VisibleCycle G r (fun i : ℤ => c i))
    (S : Set V) (E : V → V → Prop) (marked : Agrees G G (fun _ u => u ∈ S) (fun _ u => u ∈ S))
    (stops : Agrees G G E E) (on : ∀ j, c j ∈ S) (classOf : ∀ j v, E v (c j) ↔ v ∈ Set.range c)
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (drawing : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range c ∧ diskIndex G.graph (Set.range c) x = k})
      (fun v => harmonicPolygon G c v))
    (other : ∃ z : {v // v ∉ Set.range c}, z.val ∈ S ∧ ∀ t : {v // v ∉ Set.range c}, t.val ∈ S →
      (G.graph.induce (Set.range c)ᶜ).Reachable z t) : HasDrawnWordCycle G := by
  let F := Set.range c
  let K := G.graph.induce Fᶜ
  have sub : F ⊆ S := fun _ ⟨i,h⟩ => h ▸ on i
  obtain ⟨flag,reads⟩ := access_by_letter F S sub E (c 0) marked stops (classOf 0)
  obtain ⟨z,hz,others⟩ := other
  apply drawn_cycle_of_component_disks c size r visible ⟨S,E,marked,stops,on,classOf⟩ three exclude drawing flag
  · intro x y reach
    apply propext
    rw [reads x,reads y]
    exact ⟨fun ⟨u,s,p⟩ => ⟨u,s,reach.symm.trans p⟩,fun ⟨u,s,p⟩ => ⟨u,s,reach.trans p⟩⟩
  · intro x y fullX fullY equal
    have both := (reads x).symm.trans ((Iff.of_eq equal).trans (reads y))
    by_cases hx : ReachesOther G.graph F S x
    · obtain ⟨u,s,p⟩ := hx
      obtain ⟨v,t,q⟩ := both.mp ⟨u,s,p⟩
      exact p.trans ((others u s).symm.trans ((others v t).trans q.symm))
    · by_cases same : K.Reachable x y
      · exact same
      · have whole (w : {v // v ∉ F}) (h : ∀ j, 0 < cycleHit G c w j) : F ⊆ contacts G.graph (patchSet G.graph F w) := by
          rintro _ ⟨j,rfl⟩
          exact (hit_pos_iff_patch_contact G w (c j)).mp (h j)
        rcases two_full_patches_cover three exclude same (whole x fullX) (whole y fullY) z with p | q
        · exact (hx ⟨z,hz,p⟩).elim
        · exact (hx (both.mpr ⟨z,hz,q⟩)).elim

end PlanarWL
