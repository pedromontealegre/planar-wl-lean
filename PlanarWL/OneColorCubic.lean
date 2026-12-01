import PlanarWL.OneColorCubicFlags
import PlanarWL.OneColorShortCycles
import PlanarWL.OneColorPlatonic

/-! Lema 13 de Kiefer y Neuen. Los colores transportan las cuñas del ciclo
más corto, y sus giros identifican el grafo cúbico. -/

namespace PlanarWL.Article
open Core FlagMap
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

theorem model_of_cubic_faces {s : Solid} {p n : ℕ} [NeZero p] (atlas : Atlas s 3 p n)
    (pl : Planar J) (con : J.Connected) (three : ThreeConnected J) (reg : ∀ x, J.degree x=3)
    (size : 3 ≤ p) (short : p ≤ 5) (bound : s.order ≤ Fintype.card V)
    (all : ∀ w : Wedge J, ∃ r : ShortRim J p, r.Anchored w) : Nonempty (s.graph ≃g J) := by
  classical
  obtain ⟨v⟩ := con.nonempty
  have enough : 1 < Fintype.card (J.neighborSet v) := by rw [J.card_neighborSet_eq_degree,reg]; decide
  letI : Nontrivial (J.neighborSet v) := Fintype.one_lt_card_iff_nontrivial.mp enough
  obtain ⟨a,b,ne⟩ := exists_pair_ne (J.neighborSet v)
  let w : Wedge J := ⟨v,a.val,b.val,a.property,b.property,fun h => ne (Subtype.ext h)⟩
  let F : CubicFaces J p := ⟨size,ShortRim.unique_at_wedge pl reg three size short all⟩
  exact iso_of_atlas atlas (F.flags reg w) con bound

/-- Clasificación cúbica completa, con los tres modelos concretos de la figura 2. -/
theorem cubic_classification (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    (pl : Planar J) (reg : ∀ x, J.degree x=3) :
    Nonempty (Solid.tetrahedron.graph ≃g J) ∨ Nonempty (Solid.cube.graph ≃g J) ∨
    Nonempty (Solid.dodecahedron.graph ≃g J) := by
  classical
  by_cases nt : NoTriangle J
  · have three := hom.threeConnected con (fun x => (reg x).ge)
    have ar {a b x y : V} (ab : J.Adj a b) (xy : J.Adj x y) :
        profile (uncolored J) x y = profile (uncolored J) a b :=
      one.oriented_of_odd hom ab (by rw [reg]; decide) xy
    have names (w t : Wedge J) : unorientedName J w.b w.c = unorientedName J t.b t.c :=
      transport_wedge t.ab t.ac t.ne w.ac w.ne (reg _) (fun u v => ar v.property u.property) (ar t.ab w.ab)
    have sizes := cubic_sizes pl con three reg nt
    by_cases ns : NoSquare J
    · obtain ⟨bound,e,step⟩ := sizes.2 ns
      obtain ⟨r,_⟩ := shortInduced (Or.inr (rfl : 5=5)) nt e step
      let w := r.atIndex (by decide) 0
      have atW : r.Anchored w := by simp [ShortRim.Anchored,w,ShortRim.atIndex]
      exact Or.inr (Or.inr (model_of_cubic_faces dodecahedronAtlas pl con three reg (by decide) (by decide) bound
        (fun t => pentagon_of_names nt r atW (names w t))))
    · unfold NoSquare at ns
      push_neg at ns
      obtain ⟨a,b,c,d,ab,bc,cd,da,ac,bd⟩ := ns
      let w : Wedge J := ⟨a,b,d,ab,da.symm,bd.1⟩
      exact Or.inr (Or.inl (model_of_cubic_faces cubeAtlas pl con three reg (by decide) (by decide) sizes.1
        (fun t => square_of_names nt (w:=w) c bc cd ac (names w t))))
  · unfold NoTriangle at nt
    push_neg at nt
    exact Or.inl (tetrahedron_of_cubic_triangle one con hom reg nt)

end PlanarWL.Article
