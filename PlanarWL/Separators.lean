import PlanarWL.Components

/-! Alcanzabilidad después de borrar un vértice. Las tres parejas de un
triángulo determinan cuántos caminos de longitud dada evitan el vértice
marcado. La primera visita al vértice da la descomposición del conteo. -/

namespace PlanarWL
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

noncomputable def stepWeight (G : Graph V) (x y : V) : ℕ :=
  if G.graph.Adj x y then 1 else 0

noncomputable def walks (G : Graph V) : ℕ → V → V → ℕ
  | 0,x,y => if x = y then 1 else 0
  | n+1,x,y => ∑ v, walks G n x v * stepWeight G v y

/-- Permite la marca en el último vértice y la excluye en cada posición
anterior. En la columna de la marca cuenta las primeras visitas. -/
noncomputable def avoiding (G : Graph V) (a : V) : ℕ → V → V → ℕ
  | 0,x,y => if x = y then 1 else 0
  | n+1,x,y => ∑ v, if v = a then 0 else avoiding G a n x v * stepWeight G v y

private theorem one_walk (G : Graph V) (x y : V) : walks G 1 x y = stepWeight G x y := by
  simp [walks,ite_mul]

private theorem first_visit (G : Graph V) (a x y : V) (n : ℕ) :
    walks G n x y = avoiding G a n x y +
      ∑ i ∈ Finset.range n, avoiding G a i x a * walks G (n-i) a y := by
  induction n generalizing y with
  | zero => simp [walks,avoiding]
  | succ n ih =>
    have split : (∑ v, avoiding G a n x v * stepWeight G v y) =
        avoiding G a (n+1) x y + avoiding G a n x a * stepWeight G a y := by
      change _ = (∑ v, if v = a then 0 else avoiding G a n x v * stepWeight G v y) + _
      have at_a : avoiding G a n x a * stepWeight G a y =
          ∑ v : V, if v = a then avoiding G a n x a * stepWeight G a y else 0 := by simp
      rw [at_a]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by by_cases h : v = a <;> simp [h]
    have tail : (∑ v, (∑ i ∈ Finset.range n, avoiding G a i x a * walks G (n-i) a v) *
        stepWeight G v y) = ∑ i ∈ Finset.range n, avoiding G a i x a * walks G (n+1-i) a y := by
      simp only [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show n+1-i = (n-i)+1 by have := Finset.mem_range.mp hi; omega,walks,Finset.mul_sum]
    calc
      walks G (n+1) x y = ∑ v, (avoiding G a n x v +
          ∑ i ∈ Finset.range n, avoiding G a i x a * walks G (n-i) a v) * stepWeight G v y :=
        Finset.sum_congr rfl fun v _ => congrArg (· * stepWeight G v y) (ih v)
      _ = _ := by
        simp only [add_mul,Finset.sum_add_distrib,split,tail,Finset.sum_range_succ,
          Nat.add_sub_cancel_left,one_walk]
        omega

private theorem step_agrees {x y : V} {u v : W} (h : profile G x y = profile H u v) :
    stepWeight G x y = stepWeight H u v := by simp [stepWeight,adj_of_atom (profile_atom h)]

private theorem walk_agrees {x y : V} {u v : W} (h : profile G x y = profile H u v) (n : ℕ) :
    walks G n x y = walks H n u v := by
  induction n generalizing x y u v with
  | zero => simp [walks,profile_diagonal h]
  | succ n ih =>
    obtain ⟨e,he⟩ := match_witnesses h
    exact Fintype.sum_equiv e _ _ fun i => congrArg₂ (· * ·) (ih (he i).1) (step_agrees (he i).2)

/-- La descomposición por primera visita solo necesita cuatro sucesiones de conteos. -/
theorem avoiding_agrees_of_walks {x y a : V} {u v b : W}
    (xy : ∀ n, walks G n x y = walks H n u v) (xa : ∀ n, walks G n x a = walks H n u b)
    (ay : ∀ n, walks G n a y = walks H n b v) (aa : ∀ n, walks G n a a = walks H n b b)
    (n : ℕ) : avoiding G a n x y = avoiding H b n u v := by
  induction n using Nat.strong_induction_on generalizing y v with
  | h n ih =>
    have sums : (∑ i ∈ Finset.range n, avoiding G a i x a * walks G (n-i) a y) =
        ∑ i ∈ Finset.range n, avoiding H b i u b * walks H (n-i) b v :=
      Finset.sum_congr rfl fun i hi => congrArg₂ (· * ·)
        (ih i (Finset.mem_range.mp hi) xa aa) (ay _)
    have h := xy n
    rw [first_visit G a,first_visit H b,sums] at h
    exact Nat.add_right_cancel h

theorem avoiding_agrees {x y a : V} {u v b : W}
    (xy : profile G x y = profile H u v) (xa : profile G x a = profile H u b)
    (ay : profile G a y = profile H b v) (n : ℕ) : avoiding G a n x y = avoiding H b n u v := by
  exact avoiding_agrees_of_walks (walk_agrees xy) (walk_agrees xa) (walk_agrees ay)
    (walk_agrees (profile_right_endpoint xa)) n

private theorem avoiding_reachable (G : Graph V) (a : V) (x y : {v : V // v ≠ a}) :
    (G.graph.induce {v | v ≠ a}).Reachable x y ↔ ∃ n, 0 < avoiding G a n x y := by
  constructor
  · intro reach
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp reach
    clear reach
    induction path with
    | refl => exact ⟨0,by simp [avoiding]⟩
    | @tail u v _ edge ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i =>
        if i = a then 0 else avoiding G a n x i * stepWeight G i v.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u.val))
      have adj : G.graph.Adj u.val v.val := edge
      simpa [u.property,stepWeight,adj] using hn
  · rintro ⟨n,h⟩
    induction n generalizing y with
    | zero =>
      by_cases same : x = y
      · subst y; exact SimpleGraph.Reachable.refl _
      · simp [avoiding,Subtype.coe_ne_coe.mpr same] at h
    | succ n ih =>
      change 0 < ∑ v, (if v = a then 0 else avoiding G a n x v * stepWeight G v y) at h
      obtain ⟨u,hu⟩ : ∃ u : V, 0 < (if u = a then 0 else avoiding G a n x u * stepWeight G u y) := by
        by_contra! none
        exact (not_le_of_gt h) (Finset.sum_nonpos fun v _ => none v)
      by_cases ua : u = a
      · simp [ua] at hu
      by_cases adj : G.graph.Adj u y
      · have prior : 0 < avoiding G a n x u := by simpa [ua,stepWeight,adj] using hu
        exact (ih ⟨u,ua⟩ prior).trans (SimpleGraph.Adj.reachable
          (show (G.graph.induce {v | v ≠ a}).Adj ⟨u,ua⟩ y from adj))
      · simp [ua,stepWeight,adj] at hu

/-- Se usan las tres etiquetas de parejas en el grafo antes del borrado. -/
theorem profile_reachable_delete {a : V} {b : W} {x y : {v : V // v ≠ a}}
    {u v : {i : W // i ≠ b}} (xy : profile G x y = profile H u v)
    (xa : profile G x a = profile H u b) (ay : profile G a y = profile H b v) :
    (G.graph.induce {i | i ≠ a}).Reachable x y ↔ (H.graph.induce {i | i ≠ b}).Reachable u v := by
  rw [avoiding_reachable,avoiding_reachable]
  exact exists_congr fun n => by rw [avoiding_agrees xy xa ay n]

private theorem connected_delete_of_diagonal {a : V} {b : W} (diag : profile G a a = profile H b b)
    (connected : (G.graph.induce {i | i ≠ a}).Preconnected) :
    (H.graph.induce {i | i ≠ b}).Preconnected := by
  intro u v
  obtain ⟨f,hf⟩ := match_witnesses diag.symm
  obtain ⟨g,hg⟩ := match_witnesses (hf u.val).2
  have xu : f u.val ≠ a := fun h => u.property ((profile_diagonal (hf u.val).2).mpr h)
  have yv : g v.val ≠ a := fun h => v.property ((profile_diagonal (hg v.val).2).mpr h)
  exact (profile_reachable_delete (x := u) (y := v) (u := ⟨f u.val,xu⟩) (v := ⟨g v.val,yv⟩)
    (hg v.val).1 (hf u.val).2 (profile_reverse (hg v.val).2)).mpr (connected _ _)

/-- El color diagonal decide si el grafo sigue preconexo al borrar la raíz.
En un grafo conexo distingue exactamente los vértices de corte. -/
theorem profile_preconnected_delete {a : V} {b : W} (diag : profile G a a = profile H b b) :
    (G.graph.induce {i | i ≠ a}).Preconnected ↔ (H.graph.induce {i | i ≠ b}).Preconnected :=
  ⟨connected_delete_of_diagonal diag,connected_delete_of_diagonal diag.symm⟩

end PlanarWL
