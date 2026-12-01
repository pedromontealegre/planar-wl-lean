import PlanarWL.PairGluing
import PlanarWL.CycleWords

/-! Grafo sobre una unión de clases diagonales. Dos clavos se enlazan si
hay un camino del grafo original sin otro clavo en su interior. -/

namespace PlanarWL
namespace ContactTorso
open scoped Classical
open PairGluing

variable {V W : Type*} {K : SimpleGraph V}

def Link (K : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  K.Adj a b ∨ ∃ x y : {v // v ∉ S}, K.Adj a x ∧ (K.induce Sᶜ).Reachable x y ∧ K.Adj y b

def graph (K : SimpleGraph V) (S : Set V) : SimpleGraph S where
  Adj a b := a ≠ b ∧ Link K S a b
  symm := by
    rintro a b ⟨ne,edge | ⟨x,y,ax,path,yb⟩⟩
    · exact ⟨ne.symm,Or.inl edge.symm⟩
    · exact ⟨ne.symm,Or.inr ⟨y,x,yb.symm,path.symm,ax.symm⟩⟩
  loopless := fun _ h => h.1 rfl

private theorem lift_edge {S D : Set V} (sub : D ⊆ S) {x y : S} (hx : x.val ∉ D) (hy : y.val ∉ D)
    (link : Link K S x y) : (K.induce Dᶜ).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  rcases link with adj | ⟨u,v,xu,reach,vy⟩
  · exact SimpleGraph.Adj.reachable (show (K.induce Dᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from adj)
  · let inc : (K.induce Sᶜ) →g (K.induce Dᶜ) :=
      ⟨fun t => ⟨t.val,fun h => t.property (sub h)⟩,fun h => h⟩
    exact (SimpleGraph.Adj.reachable (show (K.induce Dᶜ).Adj ⟨x,hx⟩ (inc u) from xu)).trans
      ((reach.map inc).trans (SimpleGraph.Adj.reachable (show (K.induce Dᶜ).Adj (inc v) ⟨y,hy⟩ from vy)))

/-- Comprimir los tramos que no tocan clavos conserva exactamente la
alcanzabilidad entre clavos después de borrar cualquier subconjunto de ellos. -/
theorem reachable_iff {S D : Set V} (sub : D ⊆ S) (a b : {v : S // v.val ∉ D}) :
    ((graph K S).induce {v : S | v.val ∉ D}).Reachable a b ↔
    (K.induce Dᶜ).Reachable ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩ := by
  let C := (graph K S).induce {v : S | v.val ∉ D}
  let A := K.induce Dᶜ
  constructor
  · intro path
    have lift (v : {i : S // i.val ∉ D}) (p : Relation.ReflTransGen C.Adj a v) :
        A.Reachable ⟨a.val.val,a.property⟩ ⟨v.val.val,v.property⟩ := by
      induction p with
      | refl => exact .refl _
      | @tail u v _ edge ih => exact ih.trans (lift_edge sub u.property v.property edge.2)
    exact lift b ((C.reachable_iff_reflTransGen _ _).mp path)
  · intro path
    let start : {i : V // i ∉ D} := ⟨a.val.val,a.property⟩
    have compress (v : {i : V // i ∉ D}) (p : Relation.ReflTransGen A.Adj start v) :
        (∃ hv : v.val ∈ S, C.Reachable a ⟨⟨v.val,hv⟩,v.property⟩) ∨
        ∃ (j : {i : S // i.val ∉ D}) (t : {i // i ∉ S}) (hv : v.val ∉ S),
          C.Reachable a j ∧ K.Adj j.val.val t ∧ (K.induce Sᶜ).Reachable t ⟨v.val,hv⟩ := by
      induction p with
      | refl => exact Or.inl ⟨a.val.property,.refl _⟩
      | @tail u v _ edge ih =>
        have uv : K.Adj u.val v.val := edge
        rcases ih with ⟨hu,prior⟩ | ⟨j,t,hu,prior,jt,tail⟩
        · by_cases hv : v.val ∈ S
          · left
            exact ⟨hv,prior.trans (SimpleGraph.Adj.reachable
              (show C.Adj ⟨⟨u.val,hu⟩,u.property⟩ ⟨⟨v.val,hv⟩,v.property⟩ from
                ⟨fun h => (show u.val ≠ v.val from uv.ne) (congrArg (fun t : S => t.val) h),Or.inl uv⟩))⟩
          · exact Or.inr ⟨⟨⟨u.val,hu⟩,u.property⟩,⟨v.val,hv⟩,hv,prior,uv,.refl _⟩
        · by_cases hv : v.val ∈ S
          · let k : {i : S // i.val ∉ D} := ⟨⟨v.val,hv⟩,v.property⟩
            refine Or.inl ⟨hv,?_⟩
            by_cases eq : j = k
            · change C.Reachable a k
              simpa only [← eq] using prior
            · exact prior.trans (SimpleGraph.Adj.reachable (show C.Adj j k from
                ⟨fun h => eq (Subtype.ext h),Or.inr ⟨t,⟨u.val,hu⟩,jt,tail,uv⟩⟩))
          · exact Or.inr ⟨j,t,hv,prior,jt,tail.trans (SimpleGraph.Adj.reachable
              (show (K.induce Sᶜ).Adj ⟨u.val,hu⟩ ⟨v.val,hv⟩ from uv))⟩
    rcases compress _ ((A.reachable_iff_reflTransGen _ _).mp path) with ⟨_,h⟩ | ⟨_,_,h,_⟩
    · exact h
    · exact (h b.val.property).elim

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

private theorem link_forward {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {a b : V} {c d : W} (pair : profile G a b = profile H c d) (link : Link G.graph S a b) :
    Link H.graph T c d := by
  rcases link with adj | ⟨x,y,ax,reach,yb⟩
  · exact Or.inl ((adj_of_atom (profile_atom pair)).mp adj)
  · obtain ⟨f,hf⟩ := match_witnesses pair
    obtain ⟨g,hg⟩ := match_witnesses (hf x).2
    let u : {v // v ∉ T} := ⟨f x,(mark (profile_right_endpoint (hf x).1)).not.mp x.property⟩
    let v : {v // v ∉ T} := ⟨g y,(mark (profile_right_endpoint (hg y).1)).not.mp y.property⟩
    exact Or.inr ⟨u,v,(adj_of_atom (profile_atom (hf x).1)).mp ax,
      (reachable_induce_marked (S := Sᶜ) (T := Tᶜ) (x := x) (y := y) (u := u) (v := v)
        (fun _ _ h => (mark h).not) (hg y).1).mp reach,(adj_of_atom (profile_atom (hg y).2)).mp yb⟩

theorem link_agrees {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {a b : V} {c d : W} (pair : profile G a b = profile H c d) :
    Link G.graph S a b ↔ Link H.graph T c d :=
  ⟨link_forward mark pair,link_forward (fun {_ _} h => (mark h.symm).symm) pair.symm⟩

noncomputable abbrev colored (G : Graph V) (S : Set V) (code : StableColor → ℕ) : Graph S :=
  codedGraph G S (graph G.graph S) code

theorem colored_equivalent {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    (code : StableColor → ℕ) (eqv : TwoEquivalent G H) :
    TwoEquivalent (colored G S code) (colored H T code) := by
  apply coded_equivalent mark _ code eqv
  intro a b c d h
  have diag : a = b ↔ c = d := by simpa only [Subtype.ext_iff] using profile_diagonal h
  exact and_congr diag.not (link_agrees mark h)

/-- Lema 29 de Kiefer y Neuen, también para colores de parejas de dos entradas. -/
theorem profile_agrees {S : Set V} {T : Set W} (mark : MarkedTogether G H S T)
    {a b : S} {c d : T} (pair : profile G a b = profile H c d) :
    profile (uncolored (graph G.graph S)) a b = profile (uncolored (graph H.graph T)) c d := by
  refine marked_profile mark _ _ (fun {a b c d} h => ?_) pair
  have diag : a = b ↔ c = d := by simpa only [Subtype.ext_iff] using profile_diagonal h
  have edge : (graph G.graph S).Adj a b ↔ (graph H.graph T).Adj c d := and_congr diag.not (link_agrees mark h)
  simp only [atom,uncolored,Graph.edge,diag,edge]
  by_cases eq : c = d <;> by_cases adj : (graph H.graph T).Adj c d <;> simp [eq,adj]

end ContactTorso
end PlanarWL
