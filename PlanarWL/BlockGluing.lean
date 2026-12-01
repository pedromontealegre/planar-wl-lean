import PlanarWL.PairSuppression
import PlanarWL.Palette

/-! Pegado por vértices de corte en grafos finitos con colores en vértices y
arcos. Se colorea cada pieza con los colores diagonales del grafo original. -/

namespace PlanarWL
namespace CutBlocks
open scoped Classical

variable {V W : Type*}

def core (K : SimpleGraph V) : Set V := {x | ¬∃ a, LeafAt K x a}
def limb (K : SimpleGraph V) (a : V) : Set V := {x | LeafAt K x a}

private theorem cut_core {K : SimpleGraph V} {a : V} (cut : Cut K a) : a ∈ core K :=
  fun ⟨_,h⟩ => leaf_not_cut h cut

private theorem limb_not_core {K : SimpleGraph V} {a x : V} (hx : x ∈ limb K a) : x ∉ core K :=
  fun h => h ⟨a,hx⟩

private def unpack (K : SimpleGraph V) : core K ⊕ (Σ a : core K, limb K a.val) → V
  | .inl a => a.val
  | .inr ⟨_,x⟩ => x.val

private noncomputable def partition (K : SimpleGraph V) (connected : K.Preconnected) :
    core K ⊕ (Σ a : core K, limb K a.val) ≃ V := Equiv.ofBijective (unpack K) <| by
  classical
  constructor
  · rintro (a | ⟨a,x⟩) (b | ⟨b,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change a.val = y.val at h
      exact (limb_not_core y.property (h ▸ a.property)).elim
    · change x.val = b.val at h
      exact (limb_not_core x.property (h.symm ▸ b.property)).elim
    · change x.val = y.val at h
      obtain rfl : a = b := Subtype.ext (leaf_unique connected x.property (h.symm ▸ y.property))
      obtain rfl : x = y := Subtype.ext h
      rfl
  · intro x
    by_cases hx : x ∈ core K
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · obtain ⟨a,ha⟩ : ∃ a, LeafAt K x a := not_not.mp hx
      exact ⟨.inr ⟨⟨a,cut_core ha.2.1⟩,⟨x,ha⟩⟩,rfl⟩

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

private theorem core_profile {x : V} {u : W} (h : profile G x x = profile H u u) :
    x ∈ core G.graph ↔ u ∈ core H.graph := by
  obtain ⟨f,hf⟩ := match_witnesses h
  apply not_congr
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨f a,(leaf_profile (hf a).1).mp ha⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := f.surjective b
    exact ⟨a,(leaf_profile (hf a).1).mpr hb⟩

private theorem anchor_profile (conH : H.graph.Preconnected) {x a : V} {u b : W}
    (hx : LeafAt G.graph x a) (hu : LeafAt H.graph u b) (diag : profile G x x = profile H u u) :
    profile G x a = profile H u b := by
  obtain ⟨f,hf⟩ := match_witnesses diag
  have eq := leaf_unique conH ((leaf_profile (hf a).1).mp hx) hu
  exact eq ▸ (hf a).1

private theorem limb_profile (conH : H.graph.Preconnected) {x a : V} {u b : W}
    (hx : x ∈ limb G.graph a) (hu : u ∈ limb H.graph b) {y : V} {v : W}
    (h : profile G x y = profile H u v) : y ∈ limb G.graph a ↔ v ∈ limb H.graph b := by
  obtain ⟨f,hf⟩ := match_witnesses h
  have eq := leaf_unique conH ((leaf_profile (hf a).1).mp hx) hu
  exact eq ▸ leaf_profile (profile_reverse (hf a).2)

private noncomputable def partGraph (G : Graph V) (S : Set V) (code : StableColor → ℕ) : Graph S :=
  {G.induce S with vertex := fun x => code (profile G x x)}

private theorem part_edge (G : Graph V) (S : Set V) (code : StableColor → ℕ) (x y : S) :
    (partGraph G S code).edge x y = G.edge x y := by unfold Graph.edge partGraph Graph.induce; rfl

private theorem part_profile {S : Set V} {T : Set W} (code : StableColor → ℕ)
    (closed : ∀ (x : S) (u : T) (i : V) (j : W), profile G x i = profile H u j → (i ∈ S ↔ j ∈ T))
    {x y : S} {u v : T} (h : profile G x y = profile H u v) :
    profile (partGraph G S code) x y = profile (partGraph H T code) u v := by
  funext n
  change two _ n x y = two _ n u v
  induction n generalizing x y u v with
  | zero =>
    have d : x = y ↔ u = v := by simpa only [Subtype.ext_iff] using profile_diagonal h
    simp only [two,atom,part_edge,d]
    simp only [partGraph,profile_right_endpoint h,profile_right_endpoint (profile_reverse h),
      show G.edge x y = H.edge u v from congrArg Atom.edge (profile_atom h)]
    by_cases uv : u = v <;> simp [uv]
  | succ n ih =>
    obtain ⟨f,hf⟩ := match_witnesses h
    let e := f.subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T)) (fun i => closed x u i (f i) (hf i).1)
    exact Prod.ext (ih h) (bag_congr e (fun i => Prod.ext (ih (hf i).1) (ih (hf i).2)))

private theorem part_equivalent {S : Set V} {T : Set W} (code : StableColor → ℕ)
    (closed : ∀ (x : S) (u : T) (i : V) (j : W), profile G x i = profile H u j → (i ∈ S ↔ j ∈ T))
    (f : S ≃ T) (hf : ∀ x : S, profile G x x = profile H (f x) (f x)) :
    TwoEquivalent (partGraph G S code) (partGraph H T code) := by
  choose k hk using fun x => match_witnesses (hf x)
  let r (x : S) := (k x).subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T))
    (fun i => closed x (f x) i _ (hk x i).1)
  exact twoEquivalent_iff.mpr ⟨Equiv.prodShear f r,fun p => part_profile code closed (hk p.1 p.2).1⟩

private theorem core_equivalent (eqv : TwoEquivalent G H) (code : StableColor → ℕ) :
    TwoEquivalent (partGraph G (core G.graph) code) (partGraph H (core H.graph) code) := by
  obtain ⟨f,hf⟩ := diagonal_matching eqv
  exact part_equivalent code (fun _ _ _ _ h => core_profile (profile_right_endpoint h))
    (f.subtypeEquiv (fun i => core_profile (hf i))) (fun i => hf i)

private theorem limb_equivalent (conH : H.graph.Preconnected) (code : StableColor → ℕ)
    {a : V} {b : W} (diag : profile G a a = profile H b b) :
    TwoEquivalent (partGraph G (limb G.graph a) code) (partGraph H (limb H.graph b) code) := by
  obtain ⟨f,hf⟩ := match_witnesses diag
  exact part_equivalent code (fun x u _ _ h => limb_profile conH x.property u.property h)
    (f.subtypeEquiv (fun i => leaf_profile (hf i).2)) (fun i => profile_right_endpoint (hf i).1)

private theorem glue (conG : G.graph.Preconnected) (conH : H.graph.Preconnected)
    {code : StableColor → ℕ} (decode : Set.InjOn code (palette G H))
    (k : Iso (partGraph G (core G.graph) code) (partGraph H (core H.graph) code))
    (f : ∀ a : core G.graph, Iso (partGraph G (limb G.graph a) code) (partGraph H (limb H.graph (k.bij a)) code)) :
    Nonempty (Iso G H) := by
  classical
  let g := Equiv.sumCongr k.bij (Equiv.sigmaCongr (β₁ := fun a : core G.graph => limb G.graph a.val)
    (β₂ := fun b : core H.graph => limb H.graph b.val) k.bij (fun a => (f a).bij))
  let e := (partition G.graph conG).symm.trans (g.trans (partition H.graph conH))
  have act (t) : e (partition G.graph conG t) = partition H.graph conH (g t) := by simp [e]
  have root (a : core G.graph) : e a = (k.bij a).val := act (.inl a)
  have leaf (a : core G.graph) (x : limb G.graph a) : e x = ((f a).bij x).val := act (.inr ⟨a,x⟩)
  have belongs (a : core G.graph) (v : V) : v ∈ limb G.graph a ↔ e v ∈ limb H.graph (k.bij a) := by
    constructor
    · intro h
      rw [leaf a ⟨v,h⟩]
      exact ((f a).bij ⟨v,h⟩).property
    · intro h
      obtain ⟨u,hu⟩ := (f a).bij.surjective ⟨e v,h⟩
      have eq : u.val = v := e.injective ((leaf a u).trans (congrArg Subtype.val hu))
      exact eq ▸ u.property
  have diag (x : V) : profile G x x = profile H (e x) (e x) := by
    apply decode (source_in_palette G H _ _) (target_in_palette G H _ _)
    by_cases hx : x ∈ core G.graph
    · rw [root ⟨x,hx⟩]
      exact k.vertex ⟨x,hx⟩
    · obtain ⟨a,ha⟩ : ∃ a, LeafAt G.graph x a := not_not.mp hx
      let r : core G.graph := ⟨a,cut_core ha.2.1⟩
      rw [leaf r ⟨x,ha⟩]
      exact (f r).vertex ⟨x,ha⟩
  have boundary (a : core G.graph) (x : limb G.graph a) (y : V) :
      G.edge x y = H.edge (e x) (e y) ∧ G.edge y x = H.edge (e y) (e x) := by
    by_cases hy : y ∈ limb G.graph a
    · rw [leaf a x,leaf a ⟨y,hy⟩]
      exact ⟨(f a).edge x ⟨y,hy⟩,(f a).edge ⟨y,hy⟩ x⟩
    have hx' := (belongs a x).mp x.property
    by_cases ya : y = a.val
    · subst y
      rw [root a]
      have paired := anchor_profile conH x.property hx' (diag x)
      exact ⟨congrArg Atom.edge (profile_atom paired),congrArg Atom.edge (profile_atom (profile_reverse paired))⟩
    · have ya' : e y ≠ (k.bij a).val := fun h => ya (e.injective (h.trans (root a).symm))
      have noG : ¬ G.graph.Adj x y := fun h => hy (neighbor_leaf x.property h ya)
      have noH : ¬ H.graph.Adj (e x) (e y) := fun h => hy ((belongs a y).mpr (neighbor_leaf hx' h ya'))
      exact ⟨by simp [Graph.edge,noG,noH],by simp [Graph.edge,G.graph.adj_comm y x,H.graph.adj_comm (e y) (e x),noG,noH]⟩
  refine ⟨⟨e,fun x => congrArg Atom.source (profile_atom (diag x)),fun x y => ?_⟩⟩
  by_cases hx : x ∈ core G.graph
  · by_cases hy : y ∈ core G.graph
    · rw [root ⟨x,hx⟩,root ⟨y,hy⟩]
      exact k.edge ⟨x,hx⟩ ⟨y,hy⟩
    · obtain ⟨a,ha⟩ : ∃ a, LeafAt G.graph y a := not_not.mp hy
      exact (boundary ⟨a,cut_core ha.2.1⟩ ⟨y,ha⟩ x).2
  · obtain ⟨a,ha⟩ : ∃ a, LeafAt G.graph x a := not_not.mp hx
    exact (boundary ⟨a,cut_core ha.2.1⟩ ⟨x,ha⟩ y).1

/-- Hipótesis de identificación sobre los grafos conexos sin vértices de
corte, incluidos los órdenes pequeños. El candidato es arbitrario. -/
def IdentifiesCutFreePlanars : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W),
    Planar G.graph → G.graph.Connected → (∀ a, ¬ Cut G.graph a) → TwoEquivalent G H → Nonempty (Iso G H)

private theorem preconnected_of_equivalent (pre : G.graph.Preconnected) (eqv : TwoEquivalent G H) :
    H.graph.Preconnected := by
  obtain ⟨f,hf⟩ := twoEquivalent_iff.mp eqv
  intro u v
  obtain ⟨⟨x,y⟩,h⟩ := f.surjective (u,v)
  have pair := hf (x,y)
  rw [h] at pair
  exact (profile_reachable pair).mp (pre x y)

def SingletonDiagonal (G : Graph V) (a : V) : Prop :=
  ∀ x, profile G x x = profile G a a → x = a

private theorem change_enumeration {I J : Type*} {f f' : Fintype I} {g g' : Fintype J}
    {A : Graph I} {B : Graph J} (eqv : @TwoEquivalent I J f g A B) : @TwoEquivalent I J f' g' A B := by
  obtain rfl : f = f' := Subsingleton.elim _ _
  obtain rfl : g = g' := Subsingleton.elim _ _
  exact eqv

set_option maxHeartbeats 800000 in
private theorem delete_singleton {a : V} (single : SingletonDiagonal G a) (eqv : TwoEquivalent G H)
    (smaller : ∀ (b : W) (code : StableColor → ℕ),
      TwoEquivalent (partGraph G {x | x ≠ a} code) (partGraph H {u | u ≠ b} code) →
      Nonempty (Iso (partGraph G {x | x ≠ a} code) (partGraph H {u | u ≠ b} code))) : Nonempty (Iso G H) := by
  classical
  obtain ⟨k,hk⟩ := diagonal_matching eqv
  let b := k a
  let S : Set V := {x | x ≠ a}
  let T : Set W := {u | u ≠ b}
  have uniqueH : SingletonDiagonal H b := by
    intro v same
    obtain ⟨x,rfl⟩ := k.surjective v
    exact congrArg k (single x ((hk x).trans (same.trans (hk a).symm)))
  have member {x : V} {v : W} (diag : profile G x x = profile H v v) : x ∈ S ↔ v ∈ T := by
    apply not_congr
    constructor
    · intro xa
      rw [xa] at diag
      exact uniqueH v (diag.symm.trans (hk a))
    · intro vb
      rw [vb] at diag
      exact single x (diag.trans (hk a).symm)
  obtain ⟨code,decode⟩ := exists_profile_code G H
  obtain ⟨g⟩ := smaller b code (change_enumeration (part_equivalent (G := G) (H := H) (S := S) (T := T) code
    (fun _ _ _ _ h => member (profile_right_endpoint h))
    (k.subtypeEquiv (p := (· ∈ S)) (q := (· ∈ T)) (fun x => member (hk x))) (fun x => hk x)))
  let outside := k.subtypeEquiv (p := fun x => x ∉ S) (q := fun v => v ∉ T) fun x => (member (hk x)).not
  let e := (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr g.bij outside).trans (Equiv.sumCompl (· ∈ T)))
  have on (x : V) (hx : x ≠ a) : e x = (g.bij ⟨x,hx⟩).val := by
    simp [e,Equiv.sumCompl_apply_symm_of_pos _ _ (show x ∈ S from hx)]
    rfl
  have ea : e a = b := by
    simp [e,Equiv.sumCompl_apply_symm_of_neg _ _ (show a ∉ S from fun h => h rfl),outside,b]
    rfl
  have diag (x) : profile G x x = profile H (e x) (e x) := by
    by_cases hx : x = a
    · subst x; rw [ea]; exact hk a
    · rw [on x hx]
      exact decode (source_in_palette G H _ _) (target_in_palette G H _ _) (g.vertex ⟨x,hx⟩)
  have anchor (x) : profile G x a = profile H (e x) (e a) := by
    obtain ⟨f,hf⟩ := match_witnesses (diag x)
    have fa := uniqueH (f a) ((profile_right_endpoint (hf a).1).symm.trans (hk a))
    rw [ea,← fa]
    exact (hf a).1
  refine ⟨⟨e,fun x => congrArg Atom.source (profile_atom (diag x)),fun x y => ?_⟩⟩
  by_cases hx : x = a
  · subst x; exact congrArg Atom.edge (profile_atom (profile_reverse (anchor y)))
  by_cases hy : y = a
  · subst y; exact congrArg Atom.edge (profile_atom (anchor x))
  rw [on x hx,on y hy]
  exact g.edge ⟨x,hx⟩ ⟨y,hy⟩

def IdentifiesCutFreeWithoutSingletons : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), Planar G.graph →
    G.graph.Connected → (∀ a, ¬ Cut G.graph a) → (∀ a, ¬ SingletonDiagonal G a) →
    TwoEquivalent G H → Nonempty (Iso G H)

def IdentifiesReducedFor (P : {I : Type} → SimpleGraph I → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), P G.graph →
    G.graph.Connected → (∀ a, ¬ Cut G.graph a) → (∀ a, ¬ SingletonDiagonal G a) →
    ¬ PairGluing.SuppressibleIn P G → TwoEquivalent G H → Nonempty (Iso G H)

def IdentifiesBelow (P : {I : Type} → SimpleGraph I → Prop) (n : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Graph I) (B : Graph J),
    Fintype.card I < n → P A.graph → TwoEquivalent A B → Nonempty (Iso A B)

def ReducedStepFor (P : {I : Type} → SimpleGraph I → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W), P G.graph →
    G.graph.Connected → (∀ a, ¬ Cut G.graph a) → (∀ a, ¬ SingletonDiagonal G a) →
    ¬ PairGluing.SuppressibleIn P G → IdentifiesBelow P (Fintype.card V) → TwoEquivalent G H → Nonempty (Iso G H)

/-- Inducción en el número de vértices mediante separación por cortes y
componentes conexas. Cada ensamblaje conserva los colores de arcos. -/
theorem identifies_of_reduced_step_finite (P : {I : Type} → SimpleGraph I → Prop)
    (induced : ∀ {I : Type} [Fintype I] (J : SimpleGraph I) (R : Set I), P J → P (J.induce R))
    (base : ReducedStepFor P)
    {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (source : P G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) := by
  classical
  generalize size : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    by_cases nonempty : Nonempty V
    · haveI := nonempty
      by_cases connected : G.graph.Connected
      · by_cases cuts : ∃ a, Cut G.graph a
        · obtain ⟨a,x,hx⟩ := exists_leaf connected.preconnected cuts
          obtain ⟨code,decode⟩ := exists_profile_code G H
          have conH := preconnected_of_equivalent connected.preconnected eqv
          have core_lt : Fintype.card (core G.graph) < n := size ▸ Fintype.card_subtype_lt (limb_not_core hx)
          obtain ⟨k⟩ := ih _ core_lt (partGraph G (core G.graph) code) (partGraph H (core H.graph) code)
            (induced _ _ source) (core_equivalent eqv code) rfl
          apply glue connected.preconnected conH decode k
          intro b
          have small : Fintype.card (limb G.graph b) < n :=
            size ▸ Fintype.card_subtype_lt (x := b.val) (fun h : LeafAt G.graph b.val b.val => h.1 rfl)
          have bd : profile G b b = profile H (k.bij b) (k.bij b) :=
            decode (source_in_palette G H _ _) (target_in_palette G H _ _) (k.vertex b)
          exact (ih _ small (partGraph G (limb G.graph b) code) (partGraph H (limb H.graph (k.bij b)) code)
            (induced _ _ source) (limb_equivalent conH code bd) rfl).some
        · by_cases singleton : ∃ a, SingletonDiagonal G a
          · obtain ⟨a,ha⟩ := singleton
            apply delete_singleton ha eqv
            intro b code ep
            exact ih _ (size ▸ Fintype.card_subtype_lt (x := a) (not_not.mpr rfl : ¬a ≠ a))
              _ _ (induced _ _ source) ep rfl
          · by_cases step : PairGluing.SuppressibleIn P G
            · apply PairGluing.identifies_of_suppression P step eqv
              intro S T code lt pl same
              exact ih _ (lt.trans_eq size) _ _ pl same rfl
            · apply base G H source connected (fun a c => cuts ⟨a,c⟩) (fun a s => singleton ⟨a,s⟩) step _ eqv
              intro I J _ _ A B lt hp h
              exact ih _ (lt.trans_eq size) A B hp h rfl
      · apply identifies_of_components eqv
        intro c d fc fd ec
        have outside : ∃ x, x ∉ c.supp := by
          by_contra! all
          apply connected
          constructor
          intro x y
          exact SimpleGraph.ConnectedComponent.exact (((c.mem_supp_iff _).mp (all x)).trans
            ((c.mem_supp_iff _).mp (all y)).symm)
        obtain ⟨v,hv⟩ := outside
        exact ih _ (size ▸ Fintype.card_subtype_lt hv) (G.induce c.supp) (H.induce d.supp)
          (induced _ _ source) ec rfl
    · haveI : IsEmpty V := not_nonempty_iff.mp nonempty
      exact LiftsOrbits.identifies (fun x => isEmptyElim x) eqv

theorem identifies_of_reduced_step (P : {I : Type} → SimpleGraph I → Prop)
    (induced : ∀ {I : Type} (J : SimpleGraph I) (R : Set I), P J → P (J.induce R))
    (base : ReducedStepFor P) {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (source : P G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_reduced_step_finite P (fun J R h => induced J R h) base G H source eqv

theorem identifies_of_reduced_for (P : {I : Type} → SimpleGraph I → Prop)
    (induced : ∀ {I : Type} (J : SimpleGraph I) (R : Set I), P J → P (J.induce R))
    (base : IdentifiesReducedFor P) {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (source : P G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_reduced_step P induced (fun A B hp con cut single step _ => base A B hp con cut single step)
    G H source eqv

abbrev IdentifiesReducedPlanars : Prop := IdentifiesReducedFor (@Planar)

theorem identifies_of_reduced (base : IdentifiesReducedPlanars) {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (planar : Planar G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_reduced_for (@Planar) (fun _ S h => planar_induce h S) base G H planar eqv

theorem identifies_of_cut_free_without_singletons (base : IdentifiesCutFreeWithoutSingletons)
    {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (planar : Planar G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_reduced (fun A B pl con cut single _ => base A B pl con cut single) G H planar eqv

theorem identifies_of_cut_free (base : IdentifiesCutFreePlanars) {V W : Type} [Fintype V] [Fintype W]
    (G : Graph V) (H : Graph W) (planar : Planar G.graph) (eqv : TwoEquivalent G H) : Nonempty (Iso G H) :=
  identifies_of_cut_free_without_singletons (fun A B pl co cuts _ => base A B pl co cuts) G H planar eqv

end CutBlocks
end PlanarWL
