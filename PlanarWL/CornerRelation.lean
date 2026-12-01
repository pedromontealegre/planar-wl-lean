import PlanarWL.SkeletonOccurrence

/-! Reconocimiento de la adyacencia del núcleo en la sección 6.1. En
una subdivisión, dos esquinas distintas son vecinas en el núcleo si y
solo si tienen un intermedio incidente común. -/

namespace PlanarWL.Article

variable {V B : Type} [Fintype V] {G : Graph V} {K : SimpleGraph B} {k : ℕ}

def Occurrence.corners (o : Occurrence G (subdivision K k)) : B ↪ V :=
  ⟨fun i => o.vertex (.inl i),fun _ _ h => Sum.inl.inj (o.vertex.injective h)⟩

def Occurrence.cornerEdge (o : Occurrence G (subdivision K k)) (r : StableColor) : Prop :=
  ∃ i j, K.Adj i j ∧ profile G (o.corners i) (o.corners j) = r

private def CommonMiddle (m : PolyhedralPins.Marks) (G : Graph V) (x y : V) : Prop :=
  ∃ z, m.middle (profile G z z) ∧ m.incident (profile G z x) ∧ m.incident (profile G z y)

private theorem commonMiddle_of_color (m : PolyhedralPins.Marks) {x y u v : V}
    (colors : profile G x y = profile G u v) : CommonMiddle m G x y → CommonMiddle m G u v := by
  obtain ⟨e,he⟩ := match_witnesses colors
  rintro ⟨z,middle,zx,zy⟩
  obtain ⟨first,second⟩ := he z
  exact ⟨e z,profile_right_endpoint first ▸ middle,profile_reverse first ▸ zx,second ▸ zy⟩

private theorem commonMiddle_iff (o : Occurrence G (subdivision K k)) (marks : o.matchesSubdivision o.marks)
    (positive : 0 < k) (i j : B) (neq : i ≠ j) : CommonMiddle o.marks G (o.corners i) (o.corners j) ↔ K.Adj i j := by
  constructor
  · rintro ⟨x,middle,xi,xj⟩
    obtain ⟨w,rfl⟩ := (marks.2.1 x).mp middle
    have mi := (marks.2.2 w i).mp xi
    have mj := (marks.2.2 w j).mp xj
    obtain ⟨u,v,h⟩ : ∃ u v, w.1.val = s(u,v) := Sym2.inductionOn w.1.val fun u v => ⟨u,v,rfl⟩
    have uv : K.Adj u v := (show s(u,v) ∈ K.edgeSet from h ▸ w.1.property)
    rw [h,Sym2.mem_iff] at mi mj
    rcases mi with rfl | rfl <;> rcases mj with rfl | rfl <;> first | exact uv | exact uv.symm | contradiction
  · intro edge
    let w : K.edgeSet × Fin k := (⟨s(i,j),edge⟩,⟨0,positive⟩)
    exact ⟨o.vertex (.inr w),(marks.2.1 _).mpr ⟨w,rfl⟩,(marks.2.2 w i).mpr (Sym2.mem_mk_left ..),
      (marks.2.2 w j).mpr (Sym2.mem_mk_right ..)⟩

theorem Occurrence.cornerEdge_iff (o : Occurrence G (subdivision K k)) (marks : o.matchesSubdivision o.marks)
    (i j : B) : K.Adj i j ↔ o.cornerEdge (profile G (o.corners i) (o.corners j)) := by
  refine ⟨fun edge => ⟨i,j,edge,rfl⟩,?_⟩
  rintro ⟨a,b,edge,colors⟩
  by_cases zero : k = 0
  · have recognized (x y : B) :
        edgeNames G o.a o.b (profile G (o.corners x) (o.corners y)) ↔ K.Adj x y := by
      have eq : (skeleton G o.a o.b).Adj (o.corners x) (o.corners y) ↔ k = 0 ∧ K.Adj x y := o.iso.map_rel_iff
      exact ⟨fun h => (eq.mp ⟨names_are_edges o.edge h,h⟩).2,fun h => (eq.mpr ⟨zero,h⟩).2⟩
    exact (recognized i j).mp (colors ▸ (recognized a b).mpr edge)
  · have positive := Nat.pos_of_ne_zero zero
    have neq : i ≠ j := fun h => edge.ne (o.corners.injective ((profile_diagonal colors).mpr (congrArg o.corners h)))
    exact (commonMiddle_iff o marks positive i j neq).mp
      (commonMiddle_of_color o.marks colors ((commonMiddle_iff o marks positive a b edge.ne).mpr edge))

end PlanarWL.Article
