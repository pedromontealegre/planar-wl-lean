import PlanarWL.OneColorRectifiedTables

/-! Lema 14. Un triángulo por arista da el rectificado del cubo o del
dodecaedro, según la longitud del contorno no triangular más corto. -/

namespace PlanarWL.Article
open Core FlagMap
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V}

namespace UniqueTriangles
variable (d : UniqueTriangles J)

include d in
private theorem lift_wedge {p : ℕ} [NeZero p] (sp : p=4 ∨ p=5) (w : Wedge (rootGraph J))
    (all : ∀ x y, J.Adj x y → ∃ s : ShortRim J p, s.OnEdge x y) :
    ∃ r : ShortRim (rootGraph J) p, r.Anchored w := by
  let x := LineCycle.pair w.ac
  let y := LineCycle.pair w.ab
  have adj : J.Adj (d.lineIso.symm x) (d.lineIso.symm y) := d.lineIso.symm.map_rel_iff.mpr (LineCycle.wedge_adj w)
  obtain ⟨s,hs⟩ := all _ _ adj
  apply LineCycle.anchored (s.map d.lineIso) sp d.root_triangleFree w
  change d.lineIso (s.corner 0)=x ∧ d.lineIso (s.corner 1)=y
  rw [hs.1,hs.2,d.lineIso.apply_symm_apply,d.lineIso.apply_symm_apply]
  exact ⟨rfl,rfl⟩

include d in
theorem rectified_solids (one : OneEdgeColor J) (pl : Planar J) (three : ThreeConnected J) :
    Nonempty (Solid.cuboctahedron.graph ≃g J) ∨ Nonempty (Solid.icosidodecahedron.graph ≃g J) := by
  classical
  let H := rootGraph J
  have plane := d.root_planar pl
  have strong := d.root_three three
  have con := d.root_connected three
  have reg := d.root_degree
  have nt := d.root_triangleFree
  have sizes := cubic_sizes plane con strong reg nt
  by_cases ns : NoSquare H
  · have nsJ : NoSquare J := by
      intro a b c e ab bc ce ea ac be
      obtain ⟨t,_⟩ := d.make_square ab bc ce ea ac be
      exact square_forbidden ns (LineCycle.cycle (t.map d.lineIso) (Or.inl rfl))
    obtain ⟨bound,e,h⟩ := sizes.2 ns
    obtain ⟨t,_⟩ := shortInduced (Or.inr (rfl : 5=5)) nt e h
    let polygon := (t.toLine (Or.inr rfl)).map d.lineIso.symm
    have all (w : Wedge H) := d.lift_wedge (Or.inr (rfl : 5=5)) w (fun _ _ xy => d.pentagon_transfer one nsJ polygon xy)
    obtain ⟨model⟩ := model_of_cubic_faces dodecahedronAtlas plane con strong reg (by decide) (by decide) bound all
    exact Or.inr ⟨(icosidodecahedronRectification.iso.trans (lineCongr model)).trans d.lineIso.symm⟩
  · unfold NoSquare at ns
    push_neg at ns
    obtain ⟨a,b,c,e,ab,bc,ce,ea,ac,be,_⟩ := ns
    let w : Wedge H := ⟨a,b,e,ab,ea.symm,be⟩
    obtain ⟨t,_⟩ := square_of_other nt w bc ce ac
    let polygon := (t.toLine (Or.inl rfl)).map d.lineIso.symm
    have all (z : Wedge H) := d.lift_wedge (Or.inl (rfl : 4=4)) z (fun _ _ xy => d.square_transfer one polygon xy)
    obtain ⟨model⟩ := model_of_cubic_faces cubeAtlas plane con strong reg (by decide) (by decide) sizes.1 all
    exact Or.inl ⟨(cuboctahedronRectification.iso.trans (lineCongr model)).trans d.lineIso.symm⟩

end UniqueTriangles

/-- Los tres resultados de grado cuatro del lema 14, incluidos los
dos grafos con un único triángulo por arista. -/
theorem quartic_classification (one : OneEdgeColor J) (con : J.Connected) (hom : OneVertexColor J)
    (pl : Planar J) (reg : ∀ x, J.degree x=4) :
    Nonempty (Solid.octahedron.graph ≃g J) ∨ Nonempty (Solid.cuboctahedron.graph ≃g J) ∨
    Nonempty (Solid.icosidodecahedron.graph ≃g J) := by
  obtain ⟨a,b,ab,_⟩ := (show OneEdgeColor J from one)
  have two := common_count_four_five (J:=J) one con hom pl ab reg (Or.inl rfl)
  rcases two with h|⟨_,h⟩
  · exact Or.inl (octahedron_of_two_triangles one con hom pl reg ab h)
  · let d : UniqueTriangles J := ⟨reg,fun xy => ((one).common_count xy ab).trans h⟩
    exact Or.inr (d.rectified_solids one pl (hom.threeConnected con (fun x => by rw [reg]; decide)))

end PlanarWL.Article
