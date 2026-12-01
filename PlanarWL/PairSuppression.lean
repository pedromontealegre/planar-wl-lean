import PlanarWL.PairGluing
import PlanarWL.CutBlocks

namespace PlanarWL
namespace PairGluing
open scoped Classical

universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- Paso de inducción determinado en la fuente. Se quita una unión no vacía
de clases diagonales. Se exige planaridad solo del torso en la fuente. -/
def SuppressibleIn (P : {I : Type u} → SimpleGraph I → Prop) (G : Graph V) : Prop :=
  ∃ keep : StableColor → Prop, (∃ x, ¬ keep (profile G x x)) ∧
    Attachments G.graph {x | keep (profile G x x)} ∧ P (Torso G.graph {x | keep (profile G x x)})

abbrev Suppressible (G : Graph V) : Prop := SuppressibleIn (@Planar) G

theorem identifies_of_suppression (P : {I : Type u} → SimpleGraph I → Prop) (step : SuppressibleIn P G) (eqv : TwoEquivalent G H)
    (smaller : ∀ (S : Set V) (T : Set W) (code : StableColor → ℕ), Fintype.card S < Fintype.card V →
      P (Torso G.graph S) → TwoEquivalent (torsoGraph G S code) (torsoGraph H T code) →
        Nonempty (Iso (torsoGraph G S code) (torsoGraph H T code))) : Nonempty (Iso G H) := by
  classical
  obtain ⟨keep,⟨x,hx⟩,data,pl⟩ := step
  let S : Set V := {a | keep (profile G a a)}
  let T : Set W := {b | keep (profile H b b)}
  have mark : MarkedTogether G H S T := fun {_ _} h => Iff.of_eq (congrArg keep h)
  obtain ⟨code,decode⟩ := exists_profile_code G H
  obtain ⟨k⟩ := smaller S T code (Fintype.card_subtype_lt (x := x) hx) pl (torso_equivalent mark code eqv)
  exact ⟨(restore eqv mark data decode k).choose⟩

/-- Un vértice simplicial de grado dos, con sus dos vecinos dados. -/
def TriangleEar (K : SimpleGraph V) (x : V) : Prop :=
  ∃ a b, TwoNeighbors K x a b ∧ K.Adj a b

private theorem ear_transfer {x : V} {u : W} (diag : profile G x x = profile H u u)
    (ear : TriangleEar G.graph x) : TriangleEar H.graph u := by
  obtain ⟨a,b,nb,adj⟩ := ear
  obtain ⟨f,hf⟩ := match_witnesses diag
  obtain ⟨g,hg⟩ := match_witnesses (hf a).1
  have ba := (hg b).2
  have ne : f a ≠ g b := fun h => nb.1 ((profile_diagonal ba).mpr h.symm).symm
  have ua := (adj_of_atom (profile_atom (hf a).1)).mp ((nb.2 _).mpr (Or.inl rfl))
  have ub := (adj_of_atom (profile_atom (hg b).1)).mp ((nb.2 _).mpr (Or.inr rfl))
  exact ⟨f a,g b,two_neighbors_transport nb diag ne ua ub,
    ((adj_of_atom (profile_atom ba)).mp adj.symm).symm⟩

theorem triangle_ear_agrees {x : V} {u : W} (diag : profile G x x = profile H u u) :
    TriangleEar G.graph x ↔ TriangleEar H.graph u := ⟨ear_transfer diag,ear_transfer diag.symm⟩

private theorem cut_at_triangle_tip {K : SimpleGraph V} (size : 4 ≤ Fintype.card V) {x a b : V}
    (hx : TwoNeighbors K x a b) (ha : TwoNeighbors K a x b) : CutBlocks.Cut K b := by
  classical
  have xb := ((hx.2 b).mpr (Or.inr rfl)).ne
  have ab := hx.1
  have small : ({x,a,b} : Finset V).card < (Finset.univ : Finset V).card := by
    have h₁ := Finset.card_insert_le x ({a,b} : Finset V)
    have h₂ := Finset.card_insert_le a ({b} : Finset V)
    simp only [Finset.card_univ,Finset.card_singleton] at *
    omega
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_not_mem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  intro pre
  let D := K.induce {i | i ≠ b}
  let start : {i : V // i ≠ b} := ⟨x,xb⟩
  have reaches (v : {i : V // i ≠ b}) (p : Relation.ReflTransGen D.Adj start v) : v.val = x ∨ v.val = a := by
    induction p with
    | refl => exact Or.inl rfl
    | @tail z v _ edge ih =>
      have adj : K.Adj z.val v.val := edge
      rcases ih with h | h <;> rw [h] at adj
      · exact Or.inr (((hx.2 _).mp adj).resolve_right v.property)
      · exact Or.inl (((ha.2 _).mp adj).resolve_right v.property)
  let target : {i : V // i ≠ b} := ⟨y,fun h => hy (Or.inr (Or.inr h))⟩
  exact (reaches target ((D.reachable_iff_reflTransGen _ _).mp (pre start target))).elim
    (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl h)))

private theorem ear_neighbor_not_ear {K : SimpleGraph V} (size : 4 ≤ Fintype.card V)
    (cut : ∀ v, ¬ CutBlocks.Cut K v) {x a b : V} (hx : TwoNeighbors K x a b) (ab : K.Adj a b) :
    ¬ TriangleEar K a := by
  rintro ⟨c,d,ha,_⟩
  have ax := ((hx.2 a).mpr (Or.inl rfl)).symm
  have xb := ((hx.2 b).mpr (Or.inr rfl)).ne
  exact cut b (cut_at_triangle_tip size hx (ha.from_incident xb ax ab))

/-- En un grafo sin vértices de corte de orden al menos cuatro, cualquier
oreja triangular activa la reducción. El torso es el subgrafo inducido
obtenido al borrar todas esas orejas. -/
theorem suppressible_of_triangle_ear_in (P : {I : Type u} → SimpleGraph I → Prop)
    (induced : ∀ {I : Type u} (J : SimpleGraph I) (R : Set I), P J → P (J.induce R)) (hp : P G.graph) (size : 4 ≤ Fintype.card V)
    (cut : ∀ v, ¬ CutBlocks.Cut G.graph v) {x : V} (ear : TriangleEar G.graph x) :
    SuppressibleIn P G := by
  classical
  let keep (t : StableColor) := ¬ ∃ v, profile G v v = t ∧ TriangleEar G.graph v
  let S : Set V := {v | keep (profile G v v)}
  have mem (v : V) : v ∈ S ↔ ¬ TriangleEar G.graph v := by
    refine not_congr ⟨?_,fun e => ⟨v,rfl,e⟩⟩
    rintro ⟨z,hz,he⟩
    exact (triangle_ear_agrees hz).mp he
  have ears (v : V) (hv : v ∉ S) : ∃ a b : S, TwoNeighbors G.graph v a b ∧ G.graph.Adj a b := by
    obtain ⟨a,b,h,ab⟩ := not_not.mp ((mem v).not.mp hv)
    have swap : TwoNeighbors G.graph v b a := ⟨h.1.symm,fun i => (h.2 i).trans or_comm⟩
    exact ⟨⟨a,(mem a).mpr (ear_neighbor_not_ear size cut h ab)⟩,
      ⟨b,(mem b).mpr (ear_neighbor_not_ear size cut swap ab.symm)⟩,h,ab⟩
  refine ⟨keep,⟨x,fun hx => (mem x).mp hx ear⟩,?_,?_⟩
  · intro v hv
    obtain ⟨a,b,h,_⟩ := ears v hv
    exact ⟨a,b,h⟩
  · have eq : Torso G.graph S = G.graph.induce S := by
      ext a b
      constructor
      · rintro ⟨ne,ab | ⟨v,hv,av,vb⟩⟩
        · exact ab
        · change G.graph.Adj a.val b.val
          obtain ⟨c,d,nb,cd⟩ := ears v hv
          rcases (nb.2 a).mp av.symm with h | h <;> rcases (nb.2 b).mp vb with j | j
          all_goals first | exact (ne (h.trans j.symm)).elim | simpa only [h,j] using cd | simpa only [h,j] using cd.symm
      · intro h
        exact ⟨(show G.graph.Adj a b from h).ne,Or.inl h⟩
    change P (Torso G.graph S)
    rw [eq]
    exact induced _ S hp

theorem suppressible_of_triangle_ear (pl : Planar G.graph) (size : 4 ≤ Fintype.card V)
    (cut : ∀ v, ¬ CutBlocks.Cut G.graph v) {x : V} (ear : TriangleEar G.graph x) : Suppressible G :=
  suppressible_of_triangle_ear_in (@Planar) (fun _ S h => planar_induce h S) pl size cut ear

end PairGluing
end PlanarWL
