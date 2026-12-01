import PlanarWL.DegreeTwoCycles
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Distancias de los colores binarios. En un lado pequeño de un separador
de dos vértices, un paso de longitud k entre vértices del mismo color no
puede acercarse k a ambos extremos. Lemas 6 y 19 de Kiefer y Neuen. -/

namespace PlanarWL.PairDetection

open Set
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

private theorem transport_walk_length {x y : V} (walk : G.graph.Walk x y) {u v : W}
    (pair : profile G x y = profile H u v) : ∃ p : H.graph.Walk u v, p.length = walk.length := by
  induction walk generalizing u v with
  | nil =>
    obtain rfl := (profile_diagonal pair).mp rfl
    exact ⟨.nil,rfl⟩
  | @cons x z y adj tail ih =>
    obtain ⟨e,matchColor⟩ := match_witnesses pair
    obtain ⟨p,length⟩ := ih (matchColor z).2
    exact ⟨.cons ((adj_of_atom (profile_atom (matchColor z).1)).mp adj) p,by simp [length]⟩

theorem distance_of_profile {x y : V} {u v : W} (pair : profile G x y = profile H u v) :
    G.graph.dist x y = H.graph.dist u v := by
  rw [SimpleGraph.dist_eq_sInf,SimpleGraph.dist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨p,rfl⟩
    exact transport_walk_length p pair
  · rintro ⟨p,rfl⟩
    exact transport_walk_length p pair.symm

theorem sum_distances_of_diagonal {x : V} {u : W} (col : profile G x x = profile H u u) :
    ∑ y, G.graph.dist x y = ∑ v, H.graph.dist u v := by
  obtain ⟨e,matchColor⟩ := match_witnesses col
  exact Fintype.sum_equiv e _ _ fun y => distance_of_profile (matchColor y).1

variable {K : SimpleGraph V}

omit [Fintype V] in
private theorem walk_meets_boundary (C : Finset V) {a b : V}
    (border : ∀ {x y}, x ∈ C → y ∉ C → K.Adj x y → y=a ∨ y=b)
    {x y : V} (p : K.Walk x y) (hx : x ∈ C) (hy : y ∉ C) :
    a ∈ p.support ∨ b ∈ p.support := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons s t y adj tail ih =>
    by_cases inside : t ∈ C
    · exact (ih inside hy).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · rcases border hx inside adj with rfl|rfl
      · exact Or.inl (List.mem_cons_of_mem _ tail.start_mem_support)
      · exact Or.inr (List.mem_cons_of_mem _ tail.start_mem_support)

omit [Fintype V] in
private theorem dist_through_vertex {x y s : V} (p : K.Walk x y) (short : p.length = K.dist x y)
    (hit : s ∈ p.support) : K.dist x s + K.dist s y ≤ K.dist x y := by
  calc
    _ ≤ (p.takeUntil s hit).length + (p.dropUntil s hit).length :=
      Nat.add_le_add (K.dist_le _) (K.dist_le _)
    _ = _ := by rw [←SimpleGraph.Walk.length_append,p.take_spec hit,short]

/-- En el lado pequeño de un par separador, se excluye cualquier paso
positivo de longitud a lo sumo k que acerque k unidades a los dos extremos
sin cambiar el color diagonal. El caso k = 1 da el lema 6 y k = 2 el lema 19. -/
theorem no_shortcut_in_small_side (conn : K.Connected) (C : Finset V) {a b u v : V}
    (border : ∀ {x y}, x ∈ C → y ∉ C → K.Adj x y → y=a ∨ y=b)
    (small : 2 * C.card < Fintype.card V) (vin : v ∈ C)
    (col : profile (uncolored K) u u = profile (uncolored K) v v)
    {k : ℕ} (pos : 0 < k) (near : K.dist u v ≤ k)
    (left : K.dist u a + k ≤ K.dist v a) (right : K.dist u b + k ≤ K.dist v b) : False := by
  classical
  have exterior (t : V) (ht : t ∉ C) : K.dist u t + k ≤ K.dist v t := by
    obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist v t
    rcases walk_meets_boundary C border p vin ht with ha|hb
    · have sum := dist_through_vertex p len ha
      have tri := conn.dist_triangle (u:=u) (v:=a) (w:=t)
      omega
    · have sum := dist_through_vertex p len hb
      have tri := conn.dist_triangle (u:=u) (v:=b) (w:=t)
      omega
  have over : (∑ x ∈ C, K.dist u x) ≤ (∑ x ∈ C, K.dist v x) + C.card * k := by
    calc
      _ ≤ ∑ x ∈ C, (K.dist v x + k) := Finset.sum_le_sum (fun x _ => by
        have tri := conn.dist_triangle (u:=u) (v:=v) (w:=x)
        omega)
      _ = _ := by simp [Finset.sum_add_distrib]
  have under : (∑ x ∈ Cᶜ, K.dist u x) + Cᶜ.card * k ≤ ∑ x ∈ Cᶜ, K.dist v x := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Cᶜ) (f:=fun x => K.dist u x + k)
      (g:=fun x => K.dist v x) (fun x hx => exterior x (Finset.mem_compl.mp hx))
  have equal : ∑ x, K.dist u x = ∑ x, K.dist v x := sum_distances_of_diagonal col
  have totalU := Finset.sum_add_sum_compl C (fun x => K.dist u x)
  have totalV := Finset.sum_add_sum_compl C (fun x => K.dist v x)
  have more : C.card * k < Cᶜ.card * k := Nat.mul_lt_mul_of_pos_right (by rw [Finset.card_compl]; omega) pos
  omega

end
end PlanarWL.PairDetection
