import PlanarWL.FaryWoodFaceChains

/-! El potencial de un ciclo simple en cada cara triangular se obtiene
evaluando el índice poligonal en cualquier punto genérico de esa cara.
La constante de normalización es el valor de la cara exterior. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set Filter PolygonSeparation
open scoped Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → Plane} {n : ℕ} [NeZero n]

theorem index_in_tile (T : TriangleFaces G) {a b d : V} (outer : T.Face b a d) (mark : T.Oriented a b p)
    {c : ZMod n ↪ V} (P : RimPotential T c) (reg : ∀ i, (p (c i)).2≠(p (c (i+1))).2)
    {i j k : V} (face : T.Face i j k) {z : Plane} (gen : Generic p z) (inside : Inside (p i) (p j) (p k) z) :
    crossingIndex (flip ∘ p ∘ c) (flip z)=P.w i j-P.w b a := by
  let g (x y : V) := crossing z (p x) (p y)
  let val (v : Triple V) := if onMap T v then P.w v.1 v.2.1*perimeter g v else 0
  let t : Triple V := (i,j,k)
  let o : Triple V := (b,a,d)
  have root := (T.side outer).symm
  have rim : crossingIndex (flip ∘ p ∘ c) (flip z)=∑ v, g (c v) (c (v+1)) :=
    Finset.sum_congr rfl (fun v _ => index_cross (reg v) (gen.1 _) (gen.1 _))
  have sum : ∑ v, val v=3*crossingIndex (flip ∘ p ∘ c) (flip z) := rim ▸ rim_pairing P g (fun _ _ => crossing_swap ..)
  have per {x y u : V} (f : T.Face x y u) : perimeter g (x,y,u) =
      (if Inside (p x) (p y) (p u) z then 1 else 0)-(if Inside (p y) (p x) (p u) z then 1 else 0) := by
    obtain ⟨xy,yu,ux⟩ := T.distinct f
    exact wind_count (gen.1 _) (gen.1 _) (gen.1 _) (gen.2 _ _ xy) (gen.2 _ _ yu) (gen.2 _ _ ux)
  have cycle {x y u : V} (f : T.Face x y u) : val (y,u,x)=val (x,y,u) := by
    simp only [val,onMap,if_pos f,if_pos (T.cycle f),←P.cycle _ _ _ f,perimeter]; ring
  have orbit {x y u : V} (f : T.Face x y u) {v : Triple V} (hv : cycled (x,y,u) v) :
      val v=val (x,y,u) := by
    rcases hv with rfl|rfl|rfl
    · rfl
    · exact cycle f
    · exact (cycle (T.cycle f)).trans (cycle f)
  have opposite {x y u : V} (pos : 0<orient (p x) (p y) (p u)) : ¬Inside (p y) (p x) (p u) z := by
    intro h
    have area := inside_area h
    rw [orient_swap] at area; linarith
  have vt : val t=P.w i j := by
    simp only [val,t,onMap,if_pos face,per face,if_pos inside,if_neg (opposite (inside_area inside)),
      sub_zero,mul_one]
  have frame : Inside (p a) (p b) (p d) z := T.inside_outer_at outer mark gen (t:=t) face inside
  have vo : val o= -P.w b a := by
    simp only [val,o,onMap,if_pos outer,per outer,if_neg (opposite (inside_area frame)),if_pos frame]; ring
  have diff : ¬cycled o t := by
    intro eq
    have neg := (mark i j k face).1 ((T.outer_orbit outer (t:=t) face).mpr eq)
    linarith [inside_area inside]
  have both {v : Triple V} (tv : cycled t v) : ¬cycled o v := by
    intro ov
    have ext : OuterDart a b v.1 v.2.1 v.2.2 := by
      rcases ov with h|h|h <;> subst v <;>
        first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr (Or.inl ⟨rfl,rfl⟩) | exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    apply diff
    apply (T.outer_orbit outer (t:=t) face).mp
    rcases tv with h|h|h <;> subst v <;> unfold OuterDart at * <;> dsimp [rot,t] at * <;> tauto
  have parts (v : Triple V) : val v=indicator t v*P.w i j-indicator o v*P.w b a := by
    by_cases tv : cycled t v
    · simp [indicator,tv,both tv,(orbit face tv).trans vt]
    by_cases ov : cycled o v
    · simp [indicator,tv,ov,(orbit outer ov).trans vo]
    simp only [indicator,if_neg tv,if_neg ov,zero_mul,sub_zero]
    rcases v with ⟨l,m,h⟩
    by_cases f : T.Face l m h
    · have no : ¬Inside (p l) (p m) (p h) z := fun inner =>
        T.no_overlap_at root mark gen (t:=t) (u:=(l,m,h)) face f tv inside inner
      have pos := (mark l m h f).2 (mt (T.outer_orbit outer (t:=(l,m,h)) f).mp ov)
      simp [val,onMap,f,per f,no,opposite pos]
    · simp [val,onMap,f]
  have count {x y v : V} (f : T.Face x y v) : ∑ u, indicator (x,y,v) u=3 :=
    sum_indicator (T.distinct f).1 (T.distinct f).2.1 (T.distinct f).2.2
  rw [Finset.sum_congr rfl (fun v _ => parts v),Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,
    show ∑ u, indicator t u=3 from count face,show ∑ u, indicator o u=3 from count outer] at sum
  omega

theorem generic_in_tile_near (inj : Function.Injective p) {a b c z : Plane} (pos : 0<orient a b c)
    (within : z∈closedTile a b c) {U : Set Plane} (op : IsOpen U) (mem : z∈U) :
    ∃ y∈U, Inside a b c y ∧ Generic p y := by
  obtain ⟨v,hv,hi⟩ := mem_closure_iff.mp (tile_in_closure pos within) U op mem
  obtain ⟨y,hy,gen⟩ := exists_generic_near inj ((op.inter (inside_open a b c)).mem_nhds ⟨hv,hi⟩)
  exact ⟨y,hy.1,hy.2,gen⟩

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
