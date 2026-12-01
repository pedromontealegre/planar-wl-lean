import PlanarWL.OneColorFlagMap
import PlanarWL.OneColorTriangleFlags

/-! Las transiciones de las aristas orientadas identifican el grafo a partir
de las relaciones locales y de la cota inferior de Euler. -/

namespace PlanarWL.Article.FlagMap
open Core
open scoped Classical

structure VertexFlags {V : Type} (J : SimpleGraph V) (q p : ℕ) where
  Flag : Type
  step : Bool → Flag → Flag
  rel : Relations step q p
  vertex : Flag → V
  turn_vertex : ∀ i, vertex (step false i) = vertex i
  adjacent : ∀ i, J.Adj (vertex i) (vertex (step true i))
  neighbors : ∀ i x, J.Adj (vertex i) x → ∃ j : ℕ, vertex (step true ((step false)^[j] i)) = x
  seed : Flag

structure Atlas (s : Solid) (q p n : ℕ) where
  table : Table n
  corner : Fin n → Fin s.order
  base : Fin s.order → Fin n
  at_base : ∀ x, corner (base x) = x
  turn_corner : ∀ i, corner (table.next false i) = corner i
  spins : ∀ i, ∃ j : Fin q, (table.next false)^[j.val] (base (corner i)) = i
  adjacency : ∀ a b, b ∈ s.neighbors a ↔ ∃ i, corner i = a ∧ corner (table.next true i) = b
  certified : ∃ instructions, check table q p instructions = true

variable {V : Type} [Fintype V] {J : SimpleGraph V}

theorem iso_of_atlas {s : Solid} {q p n : ℕ} (A : Atlas s q p n) (F : VertexFlags J q p)
    (conn : J.Connected) (size : s.order ≤ Fintype.card V) : Nonempty (s.graph ≃g J) := by
  classical
  obtain ⟨code,checked⟩ := A.certified
  obtain ⟨flag,step⟩ := realized _ code checked F.step F.rel F.seed
  let f (v : Fin s.order) := F.vertex (flag (A.base v))
  have spin (i : Fin n) (j : ℕ) : (F.step false)^[j] (flag i) = flag ((A.table.next false)^[j] i) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step]
  have flat (i : Fin n) (j : ℕ) : A.corner ((A.table.next false)^[j] i) = A.corner i := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',A.turn_corner,ih]
  have label (i : Fin n) : F.vertex (flag i) = f (A.corner i) := by
    obtain ⟨j,hj⟩ := A.spins i
    have all (t : ℕ) : F.vertex ((F.step false)^[t] (flag (A.base (A.corner i)))) = f (A.corner i) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply',F.turn_vertex,ih]
    simpa only [spin,hj] using all j.val
  have lift {x : Fin s.order} {y : V} (adj : J.Adj (f x) y) : ∃ z, s.graph.Adj x z ∧ f z = y := by
    obtain ⟨j,hj⟩ := F.neighbors (flag (A.base x)) y adj
    let i := (A.table.next false)^[j] (A.base x)
    have corner : A.corner i = x := (flat _ _).trans (A.at_base x)
    refine ⟨A.corner (A.table.next true i),(A.adjacency ..).mpr ⟨i,corner,rfl⟩,?_⟩
    simpa only [spin,step,label] using hj
  have onto : Function.Surjective f := by
    intro y
    have path := (J.reachable_iff_reflTransGen _ _).mp (conn (f 0) y)
    induction path with
    | refl => exact ⟨0,rfl⟩
    | tail _ edge ih =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨z,_,hz⟩ := lift edge
      exact ⟨z,hz⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto,le_antisymm (by simpa only [Fintype.card_fin] using size) (Fintype.card_le_of_surjective f onto)⟩
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro x y
  change J.Adj (f x) (f y) ↔ s.graph.Adj x y
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := lift h
    exact bij.1 eq ▸ hz
  · intro h
    obtain ⟨i,rfl,rfl⟩ := (A.adjacency x y).mp h
    simpa only [step,label] using F.adjacent (flag i)

omit [Fintype V] in
noncomputable def triangularFlags {q : ℕ} (links : CyclicLinks J q) (seed : TriangleFlag J) : VertexFlags J q 3 where
  Flag := TriangleFlag J
  step b := if b then TriangleFlag.cross links else TriangleFlag.turn links
  rel := by
    refine ⟨TriangleFlag.turn_period links,TriangleFlag.cross_cross links,?_⟩
    intro b f
    cases b with
    | true =>
      change (TriangleFlag.turn links ∘ TriangleFlag.cross links)^[3] f = f
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Function.comp_apply,TriangleFlag.turn_cross]
      rfl
    | false =>
      change (TriangleFlag.cross links ∘ TriangleFlag.turn links)^[3] f = f
      let c := TriangleFlag.cross links
      let t := TriangleFlag.turn links
      have face (u : TriangleFlag J) : t (c (t (c (t (c u))))) = u := by
        dsimp only [t,c]; rw [TriangleFlag.turn_cross,TriangleFlag.turn_cross,TriangleFlag.turn_cross]; rfl
      have eq := congrArg c (face (c f))
      change c (t (c (t (c (t f))))) = f
      simpa only [c,TriangleFlag.cross_cross] using eq
  vertex := TriangleFlag.a
  turn_vertex _ := rfl
  adjacent f := f.ab
  neighbors i _ h := TriangleFlag.turn_neighbors links i h
  seed := seed

end PlanarWL.Article.FlagMap
