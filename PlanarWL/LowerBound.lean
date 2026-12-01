import PlanarWL.Planarity
import PlanarWL.Reconstruction
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace PlanarWL

/-- En dos grafos regulares del mismo grado todas las filas unarias reciben
el mismo color en cada ronda de 1-WL si el color inicial es constante. -/
theorem one_regular {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (deg : ∀ x y, G.degree x = H.degree y) (t : ℕ) (x : V) (y : W) :
    one (uncolored G) t x = one (uncolored H) t y := by
  classical
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    have cards : Fintype.card (G.neighborSet x) = Fintype.card (H.neighborSet y) := by
      simpa only [SimpleGraph.card_neighborSet_eq_degree] using deg x y
    let e := Fintype.equivOfCardEq cards
    exact Prod.ext (ih x y) (bag_congr e fun z => Prod.ext (ih z (e z)) rfl)

abbrev hexagon := SimpleGraph.cycleGraph 6

def twoTriangles : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ x.val / 3 = y.val / 3
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance : DecidableRel twoTriangles.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def index (x : Fin 6) : ℤ := x.val
private theorem index_injective : Function.Injective index := by
  intro x y h
  exact Fin.ext (Int.ofNat_injective h)

set_option maxRecDepth 16384 in
theorem planar_hexagon : Planar hexagon :=
  planar_of_chords _ index index_injective (by decide)

set_option maxRecDepth 16384 in
theorem planar_twoTriangles : Planar twoTriangles :=
  planar_of_chords _ index index_injective (by decide)

theorem oneEquivalent_hexagon_triangles :
    OneEquivalent (uncolored hexagon) (uncolored twoTriangles) := by
  have hdeg : ∀ y, twoTriangles.degree y = 2 := by decide
  exact fun t => bag_congr (Equiv.refl _) fun x =>
    one_regular _ _ (fun i j => (SimpleGraph.cycleGraph_degree_three_le (v := i)).trans (hdeg j).symm)
      t x x

/-- La primera ronda binaria ya distingue una arista que pertenece a un
triángulo de cualquier arista del hexágono. -/
theorem two_separates_hexagon_triangles :
    bag (fun p : Fin 6 × Fin 6 => two (uncolored hexagon) 1 p.1 p.2) ≠
    bag (fun p : Fin 6 × Fin 6 => two (uncolored twoTriangles) 1 p.1 p.2) := by
  intro h
  obtain ⟨e, he⟩ := (bag_eq_iff _ _).mp h.symm
  have pair := he (0,1)
  have h01 : twoTriangles.Adj 0 1 := by decide
  have h02 : twoTriangles.Adj 0 2 := by decide
  have h21 : twoTriangles.Adj 2 1 := by decide
  have edge := (adj_of_atom (congrArg Prod.fst pair)).mp h01
  have counts : bag (fun z => (atom (uncolored twoTriangles) 0 z, atom (uncolored twoTriangles) z 1)) =
      bag (fun z => (atom (uncolored hexagon) (e (0,1)).1 z, atom (uncolored hexagon) z (e (0,1)).2)) :=
    congrArg Prod.snd pair
  obtain ⟨k, hk⟩ := (bag_eq_iff _ _).mp counts
  have left := (adj_of_atom (congrArg Prod.fst (hk 2))).mp h02
  have right := (adj_of_atom (congrArg Prod.snd (hk 2))).mp h21
  have triangleFree : ∀ u v w, hexagon.Adj u v → hexagon.Adj u w → ¬ hexagon.Adj w v := by decide
  exact triangleFree _ _ _ edge left right

theorem hexagon_not_iso_triangles : ¬ Nonempty (Iso (uncolored hexagon) (uncolored twoTriangles)) :=
  fun ⟨f⟩ => two_separates_hexagon_triangles (f.twoEquivalent 1)

/-- El testigo explícito certifica la cota inferior aun con ambos grafos
planares y sin colores auxiliares. -/
theorem planar_lower_bound :
    ∃ G H : SimpleGraph (Fin 6), Planar G ∧ Planar H ∧
      OneEquivalent (uncolored G) (uncolored H) ∧ ¬ Nonempty (Iso (uncolored G) (uncolored H)) :=
  ⟨hexagon, twoTriangles, planar_hexagon, planar_twoTriangles,
    oneEquivalent_hexagon_triangles, hexagon_not_iso_triangles⟩

end PlanarWL
