import PlanarWL.FacialTripleDisk
import PlanarWL.KieferNeuenStar

/-! Teorema 23 de Kiefer y Neuen. El refinamiento ordinario determina
cada iteración del promedio de los vecinos entre vértices del mismo color.
En el límite determina las posiciones del dibujo de Tutte. -/

namespace PlanarWL.Article

open Tutte
open scoped Classical
variable {V : Type} [Fintype V]

private theorem one_truncate {G : Graph V} {x y : V} {r t : ℕ} (le : r ≤ t) :
    one G t x = one G t y → one G r x = one G r y := by
  induction t, le using Nat.le_induction with
  | base => exact id
  | succ t _ ih => exact fun h => ih (congrArg Prod.fst h)

private theorem one_comparison_round (G : Graph V) :
    ∃ r, ∀ x y, one G r x = one G r y → ∀ t, one G t x = one G t y := by
  classical
  let first (p : V × V) := if h : ∃ t, one G t p.1 ≠ one G t p.2 then Nat.find h else 0
  refine ⟨Finset.univ.sup first,fun x y same t => ?_⟩
  by_contra diff
  have bad : ∃ k, one G k x ≠ one G k y := ⟨t,diff⟩
  have bound := Finset.le_sup (f := first) (Finset.mem_univ (x,y))
  exact Nat.find_spec bad (one_truncate (by simpa [first,bad] using bound) same)

/-- La fila de transición toma el promedio sobre el conjunto de vecinos. -/
private theorem transition_average (G : Graph V) (x : V) (f : V → ℝ) :
    ∑ y, transition G x y * f y = if G.graph.degree x = 0 then f x
      else (∑ y : G.graph.neighborSet x, f y) / G.graph.degree x := by
  classical
  have val : valency G x = (G.graph.degree x : ℝ) := by
    simp [valency,indicator,← G.graph.card_neighborFinset_eq_degree,G.graph.neighborFinset_eq_filter]
  by_cases zero : G.graph.degree x = 0
  · simp [transition,val,zero,indicator,ite_mul]
  · have nz : (G.graph.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr zero
    have sumN : (∑ y ∈ G.graph.neighborFinset x, f y) = ∑ y : G.graph.neighborSet x, f y :=
      Finset.sum_subtype _ (p := fun y => y ∈ G.graph.neighborSet x) (fun y => G.graph.mem_neighborFinset x y) f
    rw [if_neg zero, ← sumN,
      G.graph.neighborFinset_eq_filter,Finset.sum_filter,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    by_cases edge : G.graph.Adj x y <;> simp [transition,val,nz,indicator,edge,div_eq_mul_inv,mul_comm]

private theorem transition_sum_congr {W : Type} [Fintype W] (G : Graph V) (H : Graph W)
    {x : V} {y : W} (e : G.graph.neighborSet x ≃ H.graph.neighborSet y)
    (f : V → ℝ) (g : W → ℝ) (self : f x = g y) (neighbors : ∀ z : G.graph.neighborSet x, f z = g (e z)) :
    ∑ z, transition G x z * f z = ∑ z, transition H y z * g z := by
  have degree : G.graph.degree x = H.graph.degree y := by
    rw [← G.graph.card_neighborSet_eq_degree,← H.graph.card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  have sums := Fintype.sum_equiv e (fun z : G.graph.neighborSet x => f z.val)
    (fun z : H.graph.neighborSet y => g z.val) neighbors
  rw [transition_average,transition_average,degree,self,sums]

private def oldNeighbors {n : ℕ} [NeZero n] (J : SimpleGraph V) (c : ZMod n ↪ V)
    (F : Finset V) {x : V} (off : x ∉ F) :
    J.neighborSet x ≃ (facialPinGraph J c F).neighborSet (.inl x) where
  toFun y := ⟨.inl y,y.property⟩
  invFun
    | ⟨.inl y,edge⟩ => ⟨y,edge⟩
    | ⟨.inr _,edge⟩ => (off edge.2).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y|i,edge⟩
    · rfl
    · exact (off edge.2).elim

private theorem triple_singleton (J : SimpleGraph V) (u v w : V) {x y : V}
    (marked : x ∈ ({u,v,w} : Finset V))
    (same : one (individualizeThree J u v w) 0 x = one (individualizeThree J u v w) 0 y) : x = y := by
  classical
  change (if x=u then 1 else if x=v then 2 else if x=w then 3 else 0 : ℕ) =
    (if y=u then 1 else if y=v then 2 else if y=w then 3 else 0) at same
  simp only [Finset.mem_insert,Finset.mem_singleton] at marked
  split_ifs at same <;> simp_all

/-- Cada ronda de 1-WL determina una iteración de la ecuación de resortes
con las tres marcas fijas. Se calcula en el grafo original. -/
private theorem triple_hit_round (J : SimpleGraph V) (u v w a : V) (t : ℕ) {x y : V}
    (same : one (individualizeThree J u v w) t x = one (individualizeThree J u v w) t y) :
    let F : Finset V := {u,v,w}
    let T := hit (transition (uncolored J)) (· ∈ F) (fun z _ => z ∈ F)
    T t x a = T t y a := by
  classical
  let F : Finset V := {u,v,w}
  let G := uncolored J
  let T := hit (transition G) (· ∈ F) (fun z _ => z ∈ F)
  change T t x a = T t y a
  induction t generalizing x y with
  | zero =>
    by_cases target : a ∈ F
    · have eq : x = a ↔ y = a := by
        constructor
        · rintro rfl
          exact (triple_singleton J u v w target same).symm
        · rintro rfl
          exact (triple_singleton J u v w target same.symm).symm
      simp only [T,hit,eq]
    · simp [T,hit,target]
  | succ t ih =>
    have labels := one_truncate (Nat.zero_le (t+1)) same
    by_cases hx : x ∈ F
    · exact congrArg (fun v => T (t+1) v a) (triple_singleton J u v w hx labels)
    by_cases hy : y ∈ F
    · exact congrArg (fun v => T (t+1) v a) (triple_singleton J u v w hy labels.symm).symm
    by_cases target : a ∈ F
    · obtain ⟨e,colors⟩ := (bag_eq_iff _ _).mp (congrArg Prod.snd same)
      have eq := transition_sum_congr G G e (fun v => T t v a) (fun v => T t v a)
        (ih (congrArg Prod.fst same)) (fun z => ih (congrArg Prod.fst (colors z)))
      simpa only [T,hit,if_pos (And.intro target hx),if_pos (And.intro target hy),Matrix.mul_apply] using eq
    · simp [T,hit,target]

/-- Al fijar las posiciones de las marcas, toda coordenada armónica del
grafo original es constante entre vértices de igual color estable. -/
private theorem triple_harmonic_coord (J : SimpleGraph V) (u v w : V) (conn : J.Preconnected)
    (p : V → ℝ) (mean : ∀ x ∉ ({u,v,w} : Finset V), p x = ∑ y, transition (uncolored J) x y * p y)
    {x y : V} (same : ∀ t, one (individualizeThree J u v w) t x = one (individualizeThree J u v w) t y) :
    p x = p y := by
  classical
  let F : Finset V := {u,v,w}
  have reaches (x : V) : ∃ a ∈ (F : Set V), J.Reachable x a := ⟨u,by simp [F],conn x u⟩
  have solution := harmonicPlacement_unique (uncolored J) (F : Set V) p reaches p (fun _ _ => rfl) mean
  have weights (a : V) : boundaryWeights (uncolored J) (F : Set V) x a =
      boundaryWeights (uncolored J) (F : Set V) y a :=
    iSup_congr (fun t => triple_hit_round J u v w a t (same t))
  exact (congrFun solution x).trans ((Finset.sum_congr rfl (fun a _ => congrArg (· • p a) (weights a))).trans
    (congrFun solution y).symm)

/-- Teorema 23 de Kiefer y Neuen. Las coordenadas de los tres vértices
del dibujo de Tutte son los datos de frontera de la ecuación en J. -/
theorem kieferNeuenFacialTriple_of_barycentric (tutte : BarycentricEmbedding) : KieferNeuenFacialTriple := by
  classical
  intro V _ J three p draw z off u v w uv uw vw face
  let F : Finset V := {u,v,w}
  have card : F.card = 3 := by simp [F,uv,uw,vw]
  obtain ⟨c,drawing⟩ := facialPins_harmonicDrawing tutte three draw off F (by omega)
    (fun x hx => face x (by simpa [F] using hx))
  let K := facialPinGraph J c.corner F
  let pin := (Sum.inr : ZMod c.length → V ⊕ ZMod c.length)
  let P := harmonicPolygon (uncolored K) pin
  have orig := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext; simp] at orig
  have conn := J.induceUnivIso.preconnected_iff.mp orig
  obtain ⟨r,all⟩ := one_comparison_round (individualizeThree J u v w)
  refine ⟨r,fun {x y} same => Sum.inl.inj (drawing.1 ?_)⟩
  have coord (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) : L (P (.inl x)) = L (P (.inl y)) := by
    apply triple_harmonic_coord J u v w conn (fun v => L (P (.inl v))) _ (all x y same)
    intro a ha
    have interior : Sum.inl a ∉ Set.range pin := by
      rintro ⟨i,eq⟩
      exact Sum.inr_ne_inl eq
    have harmonic := congrArg L (harmonicPolygon_mean (uncolored K) pin (.inl a) interior)
    simp only [map_sum,map_smul,smul_eq_mul] at harmonic
    exact harmonic.trans (transition_sum_congr (uncolored J) (uncolored K) (oldNeighbors J c.corner F ha)
      (fun v => L (P (.inl v))) (fun v => L (P v)) rfl (fun _ => rfl)).symm
  exact Prod.ext (coord (LinearMap.fst ℝ ℝ ℝ)) (coord (LinearMap.snd ℝ ℝ ℝ))

end PlanarWL.Article
