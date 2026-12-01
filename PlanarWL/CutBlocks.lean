import PlanarWL.Separators
import Mathlib.Data.Set.Finite.Lemmas

/-! Separación simultánea de las componentes que se unen al resto del
grafo por un único vértice de corte. La elección es invariante por 2-WL. -/

namespace PlanarWL
open scoped Classical

namespace CutBlocks
variable {V W : Type*}

def Cut (K : SimpleGraph V) (a : V) : Prop := ¬(K.induce {v | v ≠ a}).Preconnected

def Away (K : SimpleGraph V) (a x y : V) : Prop :=
  ∃ (hx : x ≠ a) (hy : y ≠ a), (K.induce {v | v ≠ a}).Reachable ⟨x,hx⟩ ⟨y,hy⟩

private theorem away_refl {K : SimpleGraph V} {a x : V} (hx : x ≠ a) : Away K a x x :=
  ⟨hx,hx,SimpleGraph.Reachable.refl _⟩

private theorem away_symm {K : SimpleGraph V} {a x y : V} (h : Away K a x y) : Away K a y x :=
  let ⟨hx,hy,path⟩ := h; ⟨hy,hx,path.symm⟩

private theorem away_trans {K : SimpleGraph V} {a x y z : V} (h : Away K a x y)
    (k : Away K a y z) : Away K a x z :=
  let ⟨hx,_,path⟩ := h; let ⟨_,hz,tail⟩ := k; ⟨hx,hz,path.trans tail⟩

private theorem away_edge {K : SimpleGraph V} {a x y : V} (hx : x ≠ a) (hy : y ≠ a) (adj : K.Adj x y) :
    Away K a x y := ⟨hx,hy,SimpleGraph.Adj.reachable (show (K.induce {v | v ≠ a}).Adj ⟨x,hx⟩ ⟨y,hy⟩ from adj)⟩

private theorem avoids_outside {K : SimpleGraph V} {a b x y : V}
    (path : Away K a x y) (outside : ¬ Away K a x b) : Away K b x y := by
  obtain ⟨hx,hy,reach⟩ := path
  have aux (v : {i : V // i ≠ a}) (h : Relation.ReflTransGen (K.induce {i | i ≠ a}).Adj ⟨x,hx⟩ v) :
      Away K b x v := by
    have last (u : {i : V // i ≠ a}) (hu : Relation.ReflTransGen (K.induce {i | i ≠ a}).Adj ⟨x,hx⟩ u) :
        u.val ≠ b := fun eq => outside (eq ▸ ⟨hx,u.property,(SimpleGraph.reachable_iff_reflTransGen _ _).mpr hu⟩)
    induction h with
    | refl => exact away_refl (last _ .refl)
    | tail prior adj ih =>
      exact away_trans ih (away_edge (last _ prior) (last _ (prior.tail adj)) adj)
  exact aux ⟨y,hy⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp reach)

private theorem reach_boundary {K : SimpleGraph V} (connected : K.Preconnected) {a b x : V}
    (xa : x ≠ a) (ab : a ≠ b) (outside : ¬ Away K a x b) : Away K b x a := by
  have aux (y : V) (h : Relation.ReflTransGen K.Adj x y) : Away K a x y ∨ Away K b x a := by
    induction h with
    | refl => exact Or.inl (away_refl xa)
    | @tail u v _ adj ih =>
      rcases ih with old | done
      · by_cases va : v = a
        · subst v
          have before := avoids_outside old outside
          exact Or.inr (away_trans before (away_edge before.choose_spec.choose ab adj))
        · exact Or.inl (away_trans old (away_edge old.choose_spec.choose va adj))
      · exact Or.inr done
  exact (aux a ((K.reachable_iff_reflTransGen x a).mp (connected x a))).resolve_left
    (fun h => h.choose_spec.choose rfl)

/-- Un extremo pertenece a una componente de (G-a) libre de otros
vértices de corte. El propio punto de unión (a) queda fuera de esa componente. -/
def LeafAt (K : SimpleGraph V) (x a : V) : Prop :=
  x ≠ a ∧ Cut K a ∧ ∀ b, Cut K b → ¬ Away K a x b

theorem leaf_unique {K : SimpleGraph V} (connected : K.Preconnected) {x a b : V}
    (ha : LeafAt K x a) (hb : LeafAt K x b) : a = b :=
  by_contra fun ne => hb.2.2 a ha.2.1 (reach_boundary connected ha.1 ne (ha.2.2 b hb.2.1))

theorem leaf_not_cut {K : SimpleGraph V} {x a : V} (h : LeafAt K x a) : ¬ Cut K x :=
  fun cut => h.2.2 x cut (away_refl h.1)

theorem neighbor_leaf {K : SimpleGraph V} {x a y : V} (h : LeafAt K x a)
    (adj : K.Adj x y) (ne : y ≠ a) : LeafAt K y a :=
  ⟨ne,h.2.1,fun b cut reach => h.2.2 b cut (away_trans (away_edge h.1 ne adj) reach)⟩

private theorem other_side {K : SimpleGraph V} {a b : V} (cut : Cut K b) :
    ∃ y, y ≠ b ∧ ¬ Away K b y a := by
  by_contra! none
  apply cut
  intro x y
  obtain ⟨_,_,left⟩ := none x.val x.property
  obtain ⟨_,_,right⟩ := none y.val y.property
  exact left.trans right.symm

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- En todo grafo conexo con corte existe una componente terminal. Se
minimiza el cardinal de una componente después de borrar un corte. -/
theorem exists_leaf {K : SimpleGraph V} (connected : K.Preconnected) (cuts : ∃ a, Cut K a) :
    ∃ a x, LeafAt K x a := by
  classical
  let choices : Set (V × V) := {t | Cut K t.1 ∧ t.2 ≠ t.1}
  let comp (a x : V) := Finset.univ.filter (Away K a x)
  have exists_choice : choices.Nonempty := by
    obtain ⟨a,ha⟩ := cuts
    by_contra none
    apply ha
    intro v
    exact (none ⟨(a,v.val),ha,v.property⟩).elim
  obtain ⟨⟨a,x⟩,⟨cut,xa⟩,minimal⟩ := Set.exists_min_image choices (fun t => (comp t.1 t.2).card)
    choices.toFinite exists_choice
  refine ⟨a,x,xa,cut,fun b cb reaches => ?_⟩
  have ba := reaches.choose_spec.choose
  obtain ⟨y,yb,outside⟩ := other_side (a := a) cb
  have y_to_b := reach_boundary connected yb ba outside
  have subset : comp b y ⊆ comp a x := by
    intro t ht
    have yt : Away K b y t := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away_trans reaches
      (away_trans (away_symm y_to_b) (avoids_outside yt outside))⟩
  have strict : comp b y ⊂ comp a x := by
    refine ⟨subset,fun back => ?_⟩
    have at_b : b ∈ comp b y := back (Finset.mem_filter.mpr ⟨Finset.mem_univ b,reaches⟩)
    exact (Finset.mem_filter.mp at_b).2.choose_spec.choose rfl
  exact (not_le_of_gt (Finset.card_lt_card strict)) (minimal (b,y) ⟨cb,yb⟩)

private theorem away_of_profile {a x y : V} {b u v : W}
    (xy : profile G x y = profile H u v) (xa : profile G x a = profile H u b)
    (ay : profile G a y = profile H b v) : Away G.graph a x y → Away H.graph b u v := by
  rintro ⟨hx,hy,reach⟩
  have hu : u ≠ b := (profile_diagonal xa).not.mp hx
  have hv : v ≠ b := (profile_diagonal (profile_reverse ay)).not.mp hy
  exact ⟨hu,hv,(profile_reachable_delete (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) (u := ⟨u,hu⟩) (v := ⟨v,hv⟩)
    xy xa ay).mp reach⟩

private theorem leaf_of_profile {x a : V} {u b : W} (pair : profile G x a = profile H u b)
    (h : LeafAt G.graph x a) : LeafAt H.graph u b := by
  refine ⟨(profile_diagonal pair).not.mp h.1,(profile_preconnected_delete (profile_right_endpoint pair)).not.mp h.2.1,?_⟩
  intro v cut reach
  obtain ⟨e,he⟩ := match_witnesses pair.symm
  exact h.2.2 (e v) ((profile_preconnected_delete (profile_right_endpoint (he v).1)).not.mp cut)
    (away_of_profile (he v).1 pair.symm (profile_reverse (he v).2) reach)

theorem leaf_profile {x a : V} {u b : W} (pair : profile G x a = profile H u b) :
    LeafAt G.graph x a ↔ LeafAt H.graph u b := ⟨leaf_of_profile pair,leaf_of_profile pair.symm⟩

end CutBlocks
end PlanarWL
