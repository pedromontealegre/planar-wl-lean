import PlanarWL.Article
import PlanarWL.RingMinor

namespace PlanarWL.Article

open PolyhedralPins
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

noncomputable def RingContours.sign (v : V) : Bool :=
  decide (∃ i, d.pin true i = v)

theorem RingContours.sign_at (s : Bool) (i : ZMod n) : d.sign (d.pin s i) = s := by
  cases s with
  | false =>
    have off : ¬ ∃ j, d.pin true j = d.pin false i := fun ⟨j,h⟩ => Bool.noConfusion (congrArg Prod.fst (d.pin_inj h))
    simp [RingContours.sign,off]
  | true => simp [RingContours.sign,show ∃ j, d.pin true j = d.pin true i from ⟨i,rfl⟩]

def RingContours.blockColor (r : StableColor) : Prop :=
  ∃ x y : V, ringClass G o.marks x y ∧ profile G x y = r

theorem RingContours.blocks (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (size : 3 ≤ n) (faces : d.patch_faces)
    {x y : V} (hx : o.marks.middle (profile G x x)) (hy : o.marks.middle (profile G y y)) :
    RingContours.blockColor (o := o) (profile G x y) ↔ d.sign x = d.sign y := by
  let marks := ring_marks n size o
  obtain ⟨u,rfl⟩ := (marks.2.1 _).mp hx
  obtain ⟨v,rfl⟩ := (marks.2.1 _).mp hy
  obtain ⟨⟨s,i⟩,rfl⟩ := d.mid.surjective u
  obtain ⟨⟨t,j⟩,rfl⟩ := d.mid.surjective v
  change _ ↔ d.sign (d.pin s i) = d.sign (d.pin t j)
  rw [d.sign_at,d.sign_at,← d.classes marks size (d.has_link euler planar three marks size faces) s t i j]
  exact ⟨fun ⟨x,y,h,eq⟩ => (iff_of_eq (ringClass_agrees G o.marks eq)).mp h,fun h => ⟨_,_,h,rfl⟩⟩

/-- Los campos de RingDisks se deducen de los contornos, las asignaciones
faciales y la inyectividad del dibujo de los clavos explícitos del artículo. -/
theorem RingContours.disks (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (size : 3 ≤ n) (faces : d.patch_faces) (t : ℝ) (positive : 0 < t)
    (inject : Function.Injective (harmonicLayerPoint G o.marks.skeleton (ringPins G o.marks o.ringCorner t)
      (ringHeight G o.marks d.sign t))) : ∃ disk : RingDisks G n, disk.marks = o.marks := by
  let marks := ring_marks n size o
  let w := d.mid (true,0)
  let x := o.midVertex w
  have middle : o.marks.middle (profile G x x) := o.middle_at marks w
  have off : ¬ o.marks.corner (profile G x x) := by
    rintro h
    obtain ⟨i,hi⟩ := (marks.1 _).mp h
    exact o.mid_off w i hi.symm
  refine ⟨⟨o.ringCorner,o.marks,o.ring_marked marks,o.cornerEdge,o.ring_visible size marks,t,positive,
    d.sign,RingContours.blockColor (o := o),fun _ _ => d.blocks euler planar three size faces,
    x,middle,off,0,?_,inject⟩,rfl⟩
  intro v
  have rule : incidence G o.marks x v = indicator (v = o.ringCorner 0 ∨ v=o.ringCorner (0+1)) :=
    o.incidence_ends marks w (d.endpoints true 0) v
  simp only [incidence,middle,true_and] at rule
  by_cases h : o.marks.corner (profile G v v) ∧ o.marks.incident (profile G x v) <;>
    by_cases k : v=o.ringCorner 0 ∨ v=o.ringCorner (0+1) <;> simp_all [indicator]

end PlanarWL.Article
