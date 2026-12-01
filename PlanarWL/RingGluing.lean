import PlanarWL.RingLens

/-! Pegado de las lentes y los dos discos grandes en el dibujo del anillo. -/

namespace PlanarWL.Article

open Filter PolyhedralPins
open scoped Classical Topology
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

private theorem RingContours.pin_on_lens (i : ZMod n) {x : V} (on : x ∈ markedSet G o.marks.skeleton)
    (belongs : x ∈ Set.range (d.lensPin i)) : d.onLens i x := by
  intro u positive
  by_cases same : u=x
  · exact same ▸ belongs
  · change 0 < hitLimit _ _ _ _ _ at positive
    rw [hitLimit_boundary_value G _ _ _ (Or.inl on)] at positive
    simp [indicator,Ne.symm same] at positive

private theorem RingContours.corner_on_lens (size : 3 ≤ n) (i : ZMod n) : d.onLens i (o.ringCorner i) :=
  d.pin_on_lens i (Or.inl ((o.ring_marked (ring_marks n size o) _).mpr ⟨i,rfl⟩)) ⟨0,rfl⟩

theorem RingContours.marked_on_lens (size : 3 ≤ n) {x : V} (on : x ∈ markedSet G o.marks.skeleton) :
    ∃ i, d.onLens i x := by
  let m := ring_marks n size o
  rcases (show o.marks.corner _ ∨ o.marks.middle _ from on) with h | h
  · obtain ⟨i,rfl⟩ := (o.ring_marked m _).mp h
    exact ⟨i,d.corner_on_lens size i⟩
  · obtain ⟨s,i,rfl⟩ := (d.is_mid m _).mp h
    refine ⟨i,d.pin_on_lens i on ?_⟩
    cases s
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩

theorem RingContours.onLens_of_contacts (size : 3 ≤ n) (i : ZMod n)
    (v : {z // z ∉ markedSet G o.marks.skeleton})
    (middle : ∀ a j, d.pin a j ∈ contacts G.graph (patchSet G.graph _ v) → j=i)
    (corner : ∀ j, o.ringCorner j ∈ contacts G.graph (patchSet G.graph _ v) → j=i ∨ j=i+1) :
    d.onLens i v.val := by
  let m := ring_marks n size o
  intro u pos
  have hit := (hit_pos_iff_patch_contact G v u).mp pos
  rcases (show o.marks.corner _ ∨ o.marks.middle _ from patch_contacts_subset v hit) with h | h
  · obtain ⟨j,rfl⟩ := (o.ring_marked m _).mp h
    rcases corner j hit with eq | eq
    · exact ⟨0,congrArg o.ringCorner eq.symm⟩
    · exact ⟨1,congrArg o.ringCorner eq.symm⟩
  · obtain ⟨s,j,rfl⟩ := (d.is_mid m _).mp h
    have eq := middle s j hit
    subst j
    cases s
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩

theorem RingContours.support_cases (size : 3 ≤ n) (faces : d.patch_faces) (x : V) :
    (∃ i, d.onLens i x) ∨ ∃ s, d.onSide s x := by
  let m := ring_marks n size o
  let F := markedSet G o.marks.skeleton
  by_cases on : x ∈ F
  · exact Or.inl (d.marked_on_lens size on)
  · let v : {z // z ∉ F} := ⟨x,on⟩
    rcases faces v with ⟨s,side⟩ | ⟨i,middle,corner⟩
    · exact Or.inr ⟨s,fun k j pos => side _ _ ((hit_pos_iff_patch_contact G v _).mp pos)⟩
    · exact Or.inl ⟨i,d.onLens_of_contacts size i v middle corner⟩

theorem RingContours.drawing_continuous (x : V) : Continuous (fun t => d.drawing t x) := by
  let F := markedSet G o.marks.skeleton
  have coeff (v u : V) : Continuous (fun t : ℝ => coefficients G o.marks false t v u) := by
    simp only [coefficients,Bool.false_eq_true,if_false,sub_self,smul_zero,add_zero,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have q (v : V) : Continuous (fun t : ℝ => ringPins G o.marks o.ringCorner t v) := by
    unfold ringPins
    fun_prop
  have z (v : V) : Continuous (fun t : ℝ => ringHeight G o.marks d.sign t v) := by
    unfold ringHeight
    split_ifs <;> fun_prop
  unfold RingContours.drawing harmonicLayerPoint harmonicPlacement
  fun_prop

/-- Tras separar las lentes y las caras opuestas, solo se necesitan los dibujos
locales de los dos discos grandes para los puntos cuyo soporte sale de cada lente. -/
def RingContours.largeInteriors (s : Bool) : Set V := {x | d.onSide s x ∧ ¬∃ i, d.onLens i x}

theorem RingContours.injective_of_large_disks (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    (tutte : Tutte.RegularDiskTutte) (euler : BipartiteMinorEdgeBound) (size : 3 ≤ n)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (faces : d.patch_faces) (disks : ∀ s, ∀ᶠ t in 𝓝[>] (0:ℝ), Set.InjOn (d.drawing t) (d.largeInteriors s)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (d.drawing t) := by
  let F := markedSet G o.marks.skeleton
  let m := ring_marks n size o
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have reaches (v : V) : ∃ u ∈ F, G.graph.Reachable v u :=
    ⟨o.ringCorner 0,Or.inl ((o.ring_marked m _).mpr ⟨0,rfl⟩),G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  have rows := d.rows jordan fary tutte size planar three exclude faces
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  apply Lens.eventually_injective _ (fun x => (d.drawing_continuous x).continuousAt)
  intro x y ne initial
  by_cases xl : ∃ i, d.onLens i x
  · obtain ⟨i,h⟩ := xl
    exact positive.mono fun _ hp eq => ne (d.lens_separates size i reaches rows h initial hp eq)
  by_cases yl : ∃ i, d.onLens i y
  · obtain ⟨i,h⟩ := yl
    exact positive.mono fun _ hp eq => ne.symm (d.lens_separates size i reaches rows h initial.symm hp eq.symm)
  obtain ⟨s,xs⟩ := (d.support_cases size faces x).resolve_left xl
  obtain ⟨u,ys⟩ := (d.support_cases size faces y).resolve_left yl
  by_cases same : s=u
  · subst u
    exact (disks s).mono fun _ inj eq => ne (inj ⟨xs,xl⟩ ⟨ys,yl⟩ eq)
  have away {v : V} (h : ¬ ∃ i, d.onLens i v) : v ∉ Set.range o.ringCorner :=
    fun ⟨i,hi⟩ => h ⟨i,hi ▸ d.corner_on_lens size i⟩
  filter_upwards [self_mem_nhdsWithin] with t hp eq
  have h₁ := d.strict_height euler planar three size faces exclude s xs (away xl) hp
  have h₂ := d.strict_height euler planar three size faces exclude u ys (away yl) hp
  have hz := congrArg (fun p : Point3 => p.2.2) eq
  change (d.drawing t x).2.2 = (d.drawing t y).2.2 at hz
  change (if s then 0 < (d.drawing t x).2.2 else (d.drawing t x).2.2 < 0) at h₁
  change (if u then 0 < (d.drawing t y).2.2 else (d.drawing t y).2.2 < 0) at h₂
  cases s <;> cases u <;> simp_all <;> linarith

end PlanarWL.Article
