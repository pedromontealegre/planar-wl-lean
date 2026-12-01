import PlanarWL.HarmonicDisks
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! Separación por los soportes de las medidas de primer impacto (§3).
La obstrucción se expresa mediante tres conjuntos conexos disjuntos y
tres clavos exteriores adyacentes a todos ellos. -/

namespace PlanarWL

variable {V : Type*} {G : Graph V} {J : SimpleGraph V}

def ThreeConnected [Fintype V] (J : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ D : Finset V, D.card ≤ 2 → (J.induce {v | v ∉ D}).Preconnected

def contacts (J : SimpleGraph V) (A : Set V) : Set V :=
  {t | t ∉ A ∧ ∃ x ∈ A, J.Adj x t}

/-- Un modelo de menor con los tres conjuntos de una orilla conexos y
los de la otra orilla unitarios. Se pueden elegir tres clavos de P. -/
def HasK33ContactModel (J : SimpleGraph V) : Prop :=
  ∃ (A B C : Set V) (P : Finset V), (J.induce A).Connected ∧ (J.induce B).Connected ∧
    (J.induce C).Connected ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    3 ≤ P.card ∧ ∀ t ∈ P, t ∈ contacts J A ∧ t ∈ contacts J B ∧ t ∈ contacts J C

/-- Componente de x fuera de F, vista como conjunto de vértices de J. -/
def patchSet (J : SimpleGraph V) (F : Set V) (x : {v // v ∉ F}) : Set V :=
  {v | ∃ hv : v ∉ F, (J.induce Fᶜ).Reachable x ⟨v,hv⟩}

private theorem patch_self {F : Set V} (x : {v // v ∉ F}) : x.val ∈ patchSet J F x := ⟨x.property,.refl _⟩

private theorem patch_outside {F : Set V} {x : {v // v ∉ F}} {v : V} (h : v ∈ patchSet J F x) : v ∉ F :=
  h.choose

theorem patchSet_connected {F : Set V} (x : {v // v ∉ F}) : (J.induce (patchSet J F x)).Connected := by
  let K := J.induce Fᶜ
  let A := patchSet J F x
  let root : A := ⟨x,patch_self x⟩
  have path (v : {v // v ∉ F}) (h : Relation.ReflTransGen K.Adj x v) :
      (J.induce A).Reachable root ⟨v,v.property,(K.reachable_iff_reflTransGen _ _).mpr h⟩ := by
    induction h with
    | refl => exact .refl _
    | @tail a b ha edge ih =>
      apply ih.trans
      exact SimpleGraph.Adj.reachable (show (J.induce A).Adj _ _ from edge)
  have reaches (v : A) : (J.induce A).Reachable root v := by
    obtain ⟨off,reach⟩ := v.property
    exact path ⟨v,off⟩ ((K.reachable_iff_reflTransGen _ _).mp reach)
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root,reaches⟩

theorem patch_contacts_subset {F : Set V} (x : {v // v ∉ F}) : contacts J (patchSet J F x) ⊆ F := by
  rintro t ⟨outside,v,⟨hv,path⟩,edge⟩
  by_contra ht
  exact outside ⟨ht,path.trans (SimpleGraph.Adj.reachable
    (show (J.induce Fᶜ).Adj ⟨v,hv⟩ ⟨t,ht⟩ from edge))⟩

private theorem patch_disjoint {F : Set V} {x y : {v // v ∉ F}} (apart : ¬ (J.induce Fᶜ).Reachable x y) :
    Disjoint (patchSet J F x) (patchSet J F y) :=
  Set.disjoint_left.mpr fun _ ⟨_,p⟩ ⟨_,q⟩ => apart (p.trans q.symm)

theorem patch_of_reachable {F : Set V} {x y : {v // v ∉ F}} (h : (J.induce Fᶜ).Reachable x y) :
    patchSet J F x = patchSet J F y := by
  ext v
  exact ⟨fun ⟨hv,p⟩ => ⟨hv,h.symm.trans p⟩,fun ⟨hv,p⟩ => ⟨hv,h.trans p⟩⟩

private theorem stays_inside {A U : Set V} (allContacts : contacts J A ⊆ U) {x y : {v // v ∉ U}}
    (path : (J.induce Uᶜ).Reachable x y) (hx : x.val ∈ A) : y.val ∈ A := by
  have step (v : {v // v ∉ U}) (reach : Relation.ReflTransGen (J.induce Uᶜ).Adj x v) : v.val ∈ A := by
    induction reach with
    | refl => exact hx
    | @tail u v _ adj ih => exact by_contra fun outside => v.property (allContacts ⟨outside,u,ih,adj⟩)
  exact step y ((SimpleGraph.reachable_iff_reflTransGen _ _).mp path)

variable [Fintype V]

theorem three_contacts (three : ThreeConnected J) {A : Set V} (ha : A.Nonempty)
    {y : V} (hy : y ∉ A) (away : y ∉ contacts J A) : 3 ≤ (contacts J A).toFinite.toFinset.card := by
  classical
  let T := contacts J A
  let D := T.toFinite.toFinset
  have inside (v : V) : v ∈ D ↔ v ∈ T := Set.Finite.mem_toFinset _
  by_contra! small
  change D.card < 3 at small
  obtain ⟨x,hx⟩ := ha
  have xx : x ∉ D := fun h => ((inside x).mp h).1 hx
  have yy : y ∉ D := fun h => away ((inside y).mp h)
  have walk := three.2 D (by omega) (⟨x,xx⟩ : {v : V | v ∉ D}) ⟨y,yy⟩
  exact hy (stays_inside (U := (↑D : Set V)) (fun _ h => (inside _).mpr h) walk hx)

/-- Si dos componentes distintas tienen los mismos contactos y omiten un
vértice de la frontera, sus conjuntos de ramas producen el menor. -/
theorem contact_model_of_repeated_support (three : ThreeConnected J) {F : Set V} {x y : {v // v ∉ F}}
    (apart : ¬ (J.induce Fᶜ).Reachable x y)
    (same : contacts J (patchSet J F x) = contacts J (patchSet J F y))
    {u : V} (marked : u ∈ F) (omitted : u ∉ contacts J (patchSet J F x)) : HasK33ContactModel J := by
  classical
  let A := patchSet J F x
  let B := patchSet J F y
  let T := contacts J A
  let z : {v // v ∉ T} := ⟨u,omitted⟩
  let C := patchSet J T z
  have sides (S : Set V) (boundary : contacts J S ⊆ T) (outside : u ∉ S) : Disjoint S C := by
    apply Set.disjoint_left.mpr
    rintro v hv ⟨off,path⟩
    exact outside (stays_inside boundary path.symm hv)
  have left := sides A (fun _ h => h) (fun h => patch_outside h marked)
  have eqT : T = contacts J B := same
  have right := sides B (fun _ h => eqT.symm ▸ h) (fun h => patch_outside h marked)
  have onT : contacts J C ⊆ T := patch_contacts_subset z
  have outside := Set.disjoint_left.mp left (patch_self (J := J) x)
  have avoids : x.val ∉ contacts J C := fun h => x.property (patch_contacts_subset x (onT h))
  have count := three_contacts three (show C.Nonempty from ⟨u,patch_self z⟩) outside avoids
  refine ⟨A,B,C,(contacts J C).toFinite.toFinset,patchSet_connected x,patchSet_connected y,patchSet_connected z,
    patch_disjoint apart,left,right,count,?_⟩
  intro t ht
  have hc : t ∈ contacts J C := (Set.Finite.mem_toFinset _).mp ht
  exact ⟨onT hc,eqT ▸ onT hc,hc⟩

theorem hit_pos_iff_patch_contact (G : Graph V) {F : Set V} (x : {v // v ∉ F}) (u : V) :
    0 < hitLimit (transition G) (· ∈ F) (fun v _ => v ∈ F) x u ↔ u ∈ contacts G.graph (patchSet G.graph F x) := by
  rw [hitLimit_pos_iff,hitWalk_iff_contact x.property]
  constructor
  · rintro ⟨hu,v,path,edge⟩
    exact ⟨fun h => patch_outside h hu,v.val,⟨v.property,path⟩,edge⟩
  · intro h
    have hu := patch_contacts_subset x h
    obtain ⟨_,v,⟨off,path⟩,edge⟩ := h
    exact ⟨hu,⟨v,off⟩,path,edge⟩

/-- Los pesos de una frontera fija, extendidos por cero fuera de sus columnas. -/
noncomputable abbrev boundaryWeights (G : Graph V) (F : Set V) : Matrix V V ℝ :=
  hitLimit (transition G) (· ∈ F) (fun v _ => v ∈ F)

/-- Posición determinada por las coordenadas de los clavos y los pesos de primer impacto. -/
noncomputable def harmonicPlacement {M : Type*} [AddCommGroup M] [Module ℝ M]
    (G : Graph V) (F : Set V) (pins : V → M) (x : V) : M :=
  ∑ u, boundaryWeights G F x u • pins u

/-- Primera afirmación del lema de separación por los soportes (§3). El disco de Tutte
proporciona los clavos y la inyectividad dentro de cada componente. -/
theorem boundaryWeights_injective (three : ThreeConnected G.graph)
    (exclude : ¬ HasK33ContactModel G.graph) {F : Set V}
    (omitted : ∀ x : {v // v ∉ F}, ∃ u ∈ F, u ∉ contacts G.graph (patchSet G.graph F x))
    (disks : ∀ x : {v // v ∉ F}, ∃ pins : V → ℝ × ℝ, Function.Injective
      (fun v : patchSet G.graph F x => harmonicPlacement G F pins v.val)) :
    Function.Injective (boundaryWeights G F) := by
  classical
  have boundary {a b : V} (ha : a ∈ F) (same : boundaryWeights G F a = boundaryWeights G F b) : a = b := by
    by_cases hb : b ∈ F
    · by_contra ne
      have eq := congrFun same a
      change hitLimit _ _ _ a a = hitLimit _ _ _ b a at eq
      rw [hitLimit_boundary_value G _ a a (Or.inl ha),hitLimit_boundary_value G _ b a (Or.inl hb)] at eq
      simp [indicator,ha,Ne.symm ne] at eq
    · let y : {v // v ∉ F} := ⟨b,hb⟩
      let T := contacts G.graph (patchSet G.graph F y)
      obtain ⟨u,hu,miss⟩ := omitted y
      have count := three_contacts three ⟨b,patch_self y⟩ (fun h => patch_outside h hu) miss
      have only (t : V) (ht : t ∈ T) : t = a := by
        have pos := (hit_pos_iff_patch_contact G y t).mpr ht
        change 0 < boundaryWeights G F b t at pos
        rw [← congrFun same t, boundaryWeights, hitLimit_boundary_value G _ a t (Or.inl ha)] at pos
        by_contra ne
        simp [indicator,Ne.symm ne] at pos
      have small : T.toFinite.toFinset.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
        (only i ((Set.Finite.mem_toFinset _).mp hi)).trans (only j ((Set.Finite.mem_toFinset _).mp hj)).symm
      change 3 ≤ T.toFinite.toFinset.card at count
      omega
  intro a b same
  by_cases ha : a ∈ F
  · exact boundary ha same
  by_cases hb : b ∈ F
  · exact (boundary hb same.symm).symm
  let x : {v // v ∉ F} := ⟨a,ha⟩
  let y : {v // v ∉ F} := ⟨b,hb⟩
  have support : contacts G.graph (patchSet G.graph F x) = contacts G.graph (patchSet G.graph F y) := by
    ext t
    rw [← hit_pos_iff_patch_contact G x, ← hit_pos_iff_patch_contact G y]
    exact Iff.of_eq (congrArg (0 < ·) (congrFun same t))
  by_cases joined : (G.graph.induce Fᶜ).Reachable x y
  · obtain ⟨p,inject⟩ := disks x
    have drawn : harmonicPlacement G F p a = harmonicPlacement G F p b :=
      congrArg (fun row : V → ℝ => ∑ u, row u • p u) same
    exact congrArg Subtype.val (inject (a₁ := ⟨a,patch_self x⟩) (a₂ := ⟨b,hb,joined⟩) drawn)
  · obtain ⟨t,ht,miss⟩ := omitted x
    exact (exclude (contact_model_of_repeated_support three joined support ht miss)).elim

theorem sum_restrict_to_pins {N : Type*} [AddCommMonoid N] (A : Set V)
    [DecidablePred (· ∈ A)] (f : V → N) (off : ∀ u ∉ A, f u = 0) : (∑ u : A, f u) = ∑ u, f u := by
  classical
  have zero : (∑ u : {v // v ∉ A}, f u) = 0 := Finset.sum_eq_zero fun u _ => off u u.property
  calc
    _ = (∑ u : A, f u) + ∑ u : {v // v ∉ A}, f u := by rw [zero,add_zero]
    _ = _ := Fintype.sum_subtype_add_sum_subtype (· ∈ A) f

/-- Segunda afirmación del mismo lema. La unión de los soportes puede ser
menor que la frontera y los demás clavos pueden ser afínmente dependientes. -/
theorem harmonicPlacement_separates {M : Type*} [AddCommGroup M] [Module ℝ M]
    {F A : Set V} (pins : V → M) (indep : AffineIndependent ℝ (fun u : A => pins u))
    (reaches : ∀ v, ∃ u, u ∈ F ∧ G.graph.Reachable v u)
    (rows : Function.Injective (boundaryWeights G F)) {x y : V}
    (support : ∀ u, 0 < boundaryWeights G F x u ∨ 0 < boundaryWeights G F y u → u ∈ A)
    (equal : harmonicPlacement G F pins x = harmonicPlacement G F pins y) : x = y := by
  classical
  let W := boundaryWeights G F
  have vanish (u : V) (hu : u ∉ A) : W x u = 0 ∧ W y u = 0 := by
    have nn (v : V) := hitLimit_nonneg (transition_stochastic G) (· ∈ F) (fun t _ => t ∈ F) v u
    exact ⟨le_antisymm (le_of_not_gt fun h => hu (support u (Or.inl h))) (nn x),
      le_antisymm (le_of_not_gt fun h => hu (support u (Or.inr h))) (nn y)⟩
  have wx := sum_restrict_to_pins A (W x) fun u hu => (vanish u hu).1
  have wy := sum_restrict_to_pins A (W y) fun u hu => (vanish u hu).2
  have mass : (∑ u : A, W x u) = ∑ u : A, W y u := by
    rw [wx,wy]
    exact (hitLimit_row_sum G _ reaches x).trans (hitLimit_row_sum G _ reaches y).symm
  have drawn : (∑ u : A, W x u • pins u) = ∑ u : A, W y u • pins u := by
    rw [sum_restrict_to_pins A (fun u => W x u • pins u) (fun u hu => by simp [(vanish u hu).1]),
      sum_restrict_to_pins A (fun u => W y u • pins u) (fun u hu => by simp [(vanish u hu).2])]
    exact equal
  apply rows
  funext u
  by_cases hu : u ∈ A
  · exact indep.eq_of_sum_eq_sum mass drawn (⟨u,hu⟩ : A) (Finset.mem_univ _)
  · exact (vanish u hu).1.trans (vanish u hu).2.symm

/-- Dos componentes de soporte completo agotan el exterior de la frontera. -/
theorem two_full_patches_cover (three : ThreeConnected J) (exclude : ¬ HasK33ContactModel J)
    {F : Set V} {x y : {v // v ∉ F}} (apart : ¬ (J.induce Fᶜ).Reachable x y)
    (fullX : F ⊆ contacts J (patchSet J F x)) (fullY : F ⊆ contacts J (patchSet J F y))
    (z : {v // v ∉ F}) : (J.induce Fᶜ).Reachable x z ∨ (J.induce Fᶜ).Reachable y z := by
  classical
  by_contra! neither
  let C := patchSet J F z
  have xz := patch_disjoint neither.1
  have outside : x.val ∉ C := Set.disjoint_left.mp xz (patch_self x)
  have away : x.val ∉ contacts J C := fun h => x.property (patch_contacts_subset z h)
  apply exclude
  refine ⟨_,_,C,(contacts J C).toFinite.toFinset,patchSet_connected x,patchSet_connected y,patchSet_connected z,
    patch_disjoint apart,xz,patch_disjoint neither.2,three_contacts three ⟨z,patch_self z⟩ outside away,?_⟩
  intro t ht
  have hc : t ∈ contacts J C := (Set.Finite.mem_toFinset _).mp ht
  exact ⟨fullX (patch_contacts_subset z hc),fullY (patch_contacts_subset z hc),hc⟩

noncomputable def diskIndex (J : SimpleGraph V) (F : Set V) (x : V) : ℕ := by
  classical
  let K := J.induce Fᶜ
  letI : Finite K.ConnectedComponent := Finite.of_surjective K.connectedComponentMk (fun c => c.exists_rep)
  letI : Fintype K.ConnectedComponent := Fintype.ofFinite _
  exact if h : x ∈ F then 0 else ((Fintype.equivFin K.ConnectedComponent) (K.connectedComponentMk ⟨x,h⟩)).val

theorem diskIndex_iff_reachable {F : Set V} (x y : {v // v ∉ F}) :
    diskIndex J F x = diskIndex J F y ↔ (J.induce Fᶜ).Reachable x y := by
  classical
  simp only [diskIndex,dif_neg x.property,dif_neg y.property,Fin.val_inj,Equiv.apply_eq_iff_eq,
    SimpleGraph.ConnectedComponent.eq]
  exact Iff.rfl

variable {n : ℕ}

private theorem cycle_contact (c : ZMod n → V) (x : {v // v ∉ Set.range c}) (j : ZMod n) :
    0 < cycleHit G c x j ↔ c j ∈ contacts G.graph (patchSet G.graph (Set.range c) x) :=
  hit_pos_iff_patch_contact G x (c j)

/-- En un grafo 3-conexo que excluye el modelo, la única ambigüedad entre
componentes con los mismos soportes armónicos es el soporte completo. -/
theorem full_of_equal_support (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (c : ZMod n → V) (x y : {v // v ∉ Set.range c}) (apart : ¬ (G.graph.induce (Set.range c)ᶜ).Reachable x y)
    (same : ∀ j, 0 < cycleHit G c x j ↔ 0 < cycleHit G c y j) : ∀ j, 0 < cycleHit G c x j := by
  have eq : contacts G.graph (patchSet G.graph (Set.range c) x) =
      contacts G.graph (patchSet G.graph (Set.range c) y) := by
    ext v
    by_cases hv : v ∈ Set.range c
    · obtain ⟨j,rfl⟩ := hv
      exact (cycle_contact c x j).symm.trans ((same j).trans (cycle_contact c y j))
    · exact iff_of_false (fun h => hv (patch_contacts_subset x h)) (fun h => hv (patch_contacts_subset y h))
  intro j
  by_contra zero
  exact exclude (contact_model_of_repeated_support three apart eq ⟨j,rfl⟩ ((cycle_contact c x j).not.mp zero))

variable [NeZero n]

/-- Criterio para los discos de un ciclo visible. La marca solo necesita
distinguir componentes en el caso de dos soportes completos. -/
theorem drawn_cycle_of_component_disks {K : Type*} (c : ZMod n → V) (size : 3 ≤ n)
    (r : StableColor → Prop) (visible : VisibleCycle G r (fun i : ℤ => c i))
    (boundary : CoherentCycleBoundary G c) (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (drawing : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range c ∧ diskIndex G.graph (Set.range c) x = k})
      (fun v => harmonicPolygon G c v))
    (flag : StableColor → K)
    (constant : ∀ x y : {v // v ∉ Set.range c}, (G.graph.induce (Set.range c)ᶜ).Reachable x y →
      flag (profile G x (c 0)) = flag (profile G y (c 0)))
    (distinguishes : ∀ x y : {v // v ∉ Set.range c}, (∀ j, 0 < cycleHit G c x j) →
      (∀ j, 0 < cycleHit G c y j) → flag (profile G x (c 0)) = flag (profile G y (c 0)) →
      (G.graph.induce (Set.range c)ᶜ).Reachable x y) : HasDrawnWordCycle G := by
  have ranges : Set.range (fun i : ℤ => c i) = Set.range c := by
    ext v
    exact ⟨fun ⟨i,h⟩ => ⟨i,h⟩,fun ⟨j,h⟩ => by obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j; exact ⟨i,h⟩⟩
  apply drawn_cycle_of_harmonic_disks c size r visible boundary (diskIndex G.graph (Set.range c)) flag
  · intro k
    have sets := congrArg (fun F : Set V => {x | x ∉ F ∧ diskIndex G.graph (Set.range c) x = k}) ranges
    exact (congrArg (fun S : Set V => Drawing (G.graph.induce S) (fun v => harmonicPolygon G c v)) sets).mpr
      (drawing k)
  · rw [ranges]
    intro x y hx hy edge
    exact (diskIndex_iff_reachable (⟨x,hx⟩ : {v // v ∉ Set.range c}) ⟨y,hy⟩).mpr
      (SimpleGraph.Adj.reachable (show (G.graph.induce (Set.range c)ᶜ).Adj _ _ from edge))
  · rw [ranges]
    intro x y hx hy
    let a : {v // v ∉ Set.range c} := ⟨x,hx⟩
    let b : {v // v ∉ Set.range c} := ⟨y,hy⟩
    rw [diskIndex_iff_reachable (J := G.graph) a b]
    constructor
    · intro reach
      refine ⟨fun j => ?_,constant a b reach⟩
      exact (cycle_contact c a j).trans ((patch_of_reachable reach) ▸ (cycle_contact c b j).symm)
    · rintro ⟨same,tag⟩
      by_cases reach : (G.graph.induce (Set.range c)ᶜ).Reachable a b
      · exact reach
      · have full := full_of_equal_support three exclude c a b reach same
        exact distinguishes a b full (fun j => (same j).mp (full j)) tag

end PlanarWL
