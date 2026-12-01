import PlanarWL.TypeIIIClassification
import PlanarWL.PairSeparatorTheorem
import PlanarWL.PlanarMinorClosure

/-! Reducciones de la sección 3 de Kiefer y Neuen para un grafo simple.
Los dos extremos de una arista fijan todos los colores diagonales posibles. -/

namespace PlanarWL.Article

open scoped Classical

/-- Todas las aristas tienen el mismo color estable, hasta inversión. -/
def OneEdgeColor {V : Type} [Fintype V] (J : SimpleGraph V) : Prop :=
  ∃ a b, J.Adj a b ∧ ∀ x y, J.Adj x y → edgeNames (uncolored J) a b (profile (uncolored J) x y)

namespace OneEdgeColor

variable {V : Type} [Fintype V] {J : SimpleGraph V}

theorem compare (one : OneEdgeColor J) {a b x y : V} (ab : J.Adj a b) (xy : J.Adj x y) :
    edgeNames (uncolored J) a b (profile (uncolored J) x y) := by
  obtain ⟨p,q,_,all⟩ := one
  rcases all a b ab with h | h
  · simpa only [edgeNames,h,profile_reverse h] using all x y xy
  · rcases all x y xy with l | r
    · exact Or.inr (l.trans (profile_reverse h).symm)
    · exact Or.inl (r.trans h.symm)

theorem degree_agrees {u v : V} (same : profile (uncolored J) u u = profile (uncolored J) v v) :
    J.degree u = J.degree v := by
  obtain ⟨σ,hσ⟩ := match_witnesses same
  rw [← J.card_neighborSet_eq_degree,← J.card_neighborSet_eq_degree]
  exact Fintype.card_congr (σ.subtypeEquiv fun x => adj_of_atom (profile_atom (hσ x).1))

theorem incident (conn : J.Connected) (one : OneEdgeColor J) (x : V) : ∃ y, J.Adj x y := by
  obtain ⟨a,b,ab,_⟩ := one
  obtain ⟨p⟩ := conn.preconnected x a
  cases p with
  | nil => exact ⟨_,ab⟩
  | cons h _ => exact ⟨_,h⟩

theorem endpoint_diagonals (one : OneEdgeColor J) (conn : J.Connected) {a b : V} (ab : J.Adj a b) (v : V) :
    profile (uncolored J) v v = profile (uncolored J) a a ∨
    profile (uncolored J) v v = profile (uncolored J) b b := by
  obtain ⟨w,vw⟩ := incident conn one v
  rcases one.compare ab vw with h | h
  · exact Or.inl (profile_right_endpoint (profile_reverse h))
  · exact Or.inr (profile_right_endpoint (profile_reverse h))

theorem endpoint_degrees (one : OneEdgeColor J) {a b x y : V} (ab : J.Adj a b) (xy : J.Adj x y) :
    (J.degree x = J.degree a ∧ J.degree y = J.degree b) ∨
      (J.degree x = J.degree b ∧ J.degree y = J.degree a) := by
  rcases one.compare ab xy with h | h
  · exact Or.inl ⟨degree_agrees (profile_right_endpoint (profile_reverse h)),degree_agrees (profile_right_endpoint h)⟩
  · exact Or.inr ⟨degree_agrees (profile_right_endpoint (profile_reverse h)),degree_agrees (profile_right_endpoint h)⟩

/-- Un ciclo proporciona una arista con ambos extremos de grado al menos dos.
La desigualdad estricta en Euler proporciona además un vértice de grado mayor. -/
theorem degree_bounds (one : OneEdgeColor J) (conn : J.Connected) (many : Fintype.card V < J.edgeFinset.card) :
    (∀ x, 2 ≤ J.degree x) ∧ ∃ x, 2 < J.degree x := by
  classical
  have cyclic : ∃ v, ∃ p : J.Walk v v, p.IsCycle := by
    by_contra! acyclic
    have tree : J.IsTree := ⟨conn,fun {_} p => acyclic _ p⟩
    have size := tree.card_edgeFinset
    omega
  obtain ⟨v,p,hp⟩ := cyclic
  have lower (i : ℕ) : 2 ≤ J.degree (p.getVert i) := by
    have sub := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset (p.getVert i))
    rw [hp.ncard_neighborSet_toSubgraph_eq_two (p.getVert_mem_support i),Set.ncard_eq_toFinset_card'] at sub
    exact sub
  have ab := p.adj_getVert_succ (i:=0) (by have := hp.three_le_length; omega)
  constructor
  · intro x
    obtain ⟨y,xy⟩ := incident conn one x
    rcases one.endpoint_degrees ab xy with h | h
    · exact h.1 ▸ lower 0
    · exact h.1 ▸ lower 1
  · by_contra! small
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => small x)
    rw [J.sum_degrees_eq_twice_card_edges] at total
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
    omega

/-- Para dos pares con el mismo color, la biyección de testigos empareja
sus vecinos comunes. Es la observación 11 del artículo. -/
noncomputable def commonEquiv {x y a b : V}
    (same : profile (uncolored J) x y = profile (uncolored J) a b) :
    {z // J.Adj x z ∧ J.Adj z y} ≃ {z // J.Adj a z ∧ J.Adj z b} :=
  let σ := (match_witnesses same).choose
  let cert := (match_witnesses same).choose_spec
  σ.subtypeEquiv fun z => and_congr (adj_of_atom (profile_atom (cert z).1)) (adj_of_atom (profile_atom (cert z).2))

theorem all_diagonals_of_equal_endpoints (one : OneEdgeColor J) (conn : J.Connected) {a b : V} (ab : J.Adj a b)
    (same : profile (uncolored J) a a = profile (uncolored J) b b) :
    ∀ x, profile (uncolored J) x x = profile (uncolored J) a a := by
  intro x
  rcases one.endpoint_diagonals conn ab x with h|h
  · exact h
  · exact h.trans same.symm

end OneEdgeColor
end PlanarWL.Article
