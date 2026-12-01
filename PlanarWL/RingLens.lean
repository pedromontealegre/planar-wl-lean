import PlanarWL.RingSupport
import PlanarWL.RegularSectors
import PlanarWL.PatchSeparation

/-! Separación de una lente del anillo de la sección 5 respecto de todos
los demás parches por el lado expuesto del polígono inicial. -/

namespace PlanarWL.Article

open scoped Classical
open Matrix PolyhedralPins
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

private theorem next_ne (size : 3 ≤ n) (i : ZMod n) : i ≠ i+1 := fun eq =>
  ((cycle_neighbors_mod size i (i+1)).mpr (Or.inr rfl)).ne ((congrArg (ZMod.finEquiv n).symm eq).symm)

theorem horizontal_corner (size : 3 ≤ n) (i : ZMod n) (t : ℝ) :
    ringPins G o.marks o.ringCorner t (o.ringCorner i) = equatorPoint i := by
  let m := ring_marks n size o
  change (∑ v, coefficients G o.marks false t (o.corners ((ZMod.finEquiv n).symm i)) v • equatorPins o.ringCorner v) = _
  simp only [o.coefficients_at_corner m,indicator,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_ite_eq Finset.univ _ _,if_pos (Finset.mem_univ _)]
  exact equatorPins_on _ o.ringCorner.injective i

theorem RingContours.horizontal_mid (size : 3 ≤ n) (s : Bool) (i : ZMod n) (t : ℝ) :
    ringPins G o.marks o.ringCorner t (d.pin s i) = ((1+t)/2) • (equatorPoint i + equatorPoint (i+1)) := by
  let m := ring_marks n size o
  have mid := o.middle_at m (d.mid (s,i))
  refine ringPins_midpoint o.marks o.ringCorner t (d.pin s i) i (next_ne size i) ?_ mid ?_
  · intro h
    obtain ⟨j,eq⟩ := (o.ring_marked m _).mp h
    exact o.mid_off (d.mid (s,i)) _ eq.symm
  · intro v
    have ends := o.incidence_ends m (d.mid (s,i)) (d.endpoints s i) v
    simp only [incidence,mid,true_and] at ends
    change indicator (o.marks.corner (profile G v v) ∧ o.marks.incident (profile G (d.pin s i) v)) =
      indicator (v=o.ringCorner i ∨ v=o.ringCorner (i+1)) at ends
    by_cases a : o.marks.corner (profile G v v) ∧ o.marks.incident (profile G (d.pin s i) v) <;>
      by_cases b : v=o.ringCorner i ∨ v=o.ringCorner (i+1) <;> simp_all [indicator]

private def liftPoint (p : ℝ × ℝ) (z : ℝ) : Lens.Vec := ![p.1,p.2,z]

noncomputable def RingContours.spatialPins (t : ℝ) (v : V) : Lens.Vec :=
  liftPoint (ringPins G o.marks o.ringCorner t v) (ringHeight G o.marks d.sign t v)

def RingContours.lensPin (i : ZMod n) : Fin 4 → V := ![o.ringCorner i,o.ringCorner (i+1),d.pin true i,d.pin false i]

def RingContours.onLens (i : ZMod n) (x : V) : Prop :=
  ∀ u, 0 < boundaryWeights G (markedSet G o.marks.skeleton) x u → u ∈ Set.range (d.lensPin i)

theorem ring_det (size : 3 ≤ n) (i : ZMod n) :
    (equatorPoint i).1 * (equatorPoint (i+1)).2 - (equatorPoint i).2 * (equatorPoint (i+1)).1 ≠ 0 := by
  let a := equatorPoint i
  let b := equatorPoint (i+1)
  intro det
  change a.1*b.2-a.2*b.1=0 at det
  have x : b.1 • a + (-a.1) • b = 0 := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] <;> linarith
  have y : b.2 • a + (-a.2) • b = 0 := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] <;> linarith
  have h := (next_directions_independent size i _ _ x).2
  have k := (next_directions_independent size i _ _ y).2
  have zero : a = 0 := Prod.ext (neg_eq_zero.mp h) (neg_eq_zero.mp k)
  exact one_ne_zero (next_directions_independent size i 1 0 (by change (1:ℝ) • a + (0:ℝ) • b = 0; simp [zero])).1

theorem RingContours.lens_independent (size : 3 ≤ n) (i : ZMod n) {t : ℝ} (positive : 0 < t) :
    AffineIndependent ℝ (fun v : Set.range (d.lensPin i) => d.spatialPins t v.val) := by
  let m := ring_marks n size o
  let a := equatorPoint i
  let b := equatorPoint (i+1)
  let mid := ((1+t)/2) • (a+b)
  let A := liftPoint a 0
  let B := liftPoint b 0
  let U := liftPoint mid t
  let D := liftPoint mid (-t)
  have eq : Lens.volume (B-A) (U-A) (D-A) = 2*t^2*(a.1*b.2-a.2*b.1) := by
    simp [A,B,D,U,mid,Lens.volume,Matrix.det_fin_three,liftPoint,Pi.sub_apply]
    ring
  have independent : AffineIndependent ℝ ![A,B,U,D] := Lens.affine_of_volume
    (eq ▸ mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ positive.ne')) (ring_det size i))
  have corner (j : ZMod n) : d.spatialPins t (o.ringCorner j) = liftPoint (equatorPoint j) 0 := by
    have off := o.middle_off_corner m ((ZMod.finEquiv n).symm j)
    change ¬ o.marks.middle (profile G (o.ringCorner j) (o.ringCorner j)) at off
    simp [RingContours.spatialPins,horizontal_corner size,ringHeight,off]
  have side (s : Bool) : d.spatialPins t (d.pin s i) = liftPoint mid (if s then t else -t) := by
    have on := o.middle_at m (d.mid (s,i))
    change o.marks.middle (profile G (d.pin s i) (d.pin s i)) at on
    simp [RingContours.spatialPins,d.horizontal_mid size,ringHeight,on,d.sign_at,mid,a,b]
  have align (j : Fin 4) : d.spatialPins t (d.lensPin i j) = (![A,B,U,D] : Fin 4 → Lens.Vec) j := by
    fin_cases j
    · exact corner _
    · exact corner _
    · exact side true
    · exact side false
  let idx (u : Set.range (d.lensPin i)) := u.property.choose
  have inv (u : Set.range (d.lensPin i)) : d.lensPin i (idx u)=u.val := u.property.choose_spec
  let emb : Set.range (d.lensPin i) ↪ Fin 4 := ⟨idx,fun u v h => Subtype.ext ((inv u).symm.trans ((congrArg (d.lensPin i) h).trans (inv v)))⟩
  have reindex : (fun v : Set.range (d.lensPin i) => d.spatialPins t v.val) = (![A,B,U,D] : Fin 4 → Lens.Vec) ∘ emb :=
    funext fun u => (congrArg (d.spatialPins t) (inv u)).symm.trans (align (idx u))
  rw [reindex]
  exact independent.comp_embedding emb

private noncomputable def RingContours.edgeFace (size : 3 ≤ n) (i : ZMod n) :
    SupportingFace (markedSet G o.marks.skeleton) (ringPins G o.marks o.ringCorner 0) where
  height := regularChordForm i
  level := regularChordLevel n
  bound v on := by
    let m := ring_marks n size o
    rcases (show o.marks.corner _ ∨ o.marks.middle _ from on) with h | h
    · obtain ⟨j,rfl⟩ := (o.ring_marked m _).mp h
      rw [horizontal_corner size]
      exact regularChord_le size i j
    · obtain ⟨s,j,rfl⟩ := (d.is_mid m _).mp h
      rw [d.horizontal_mid size,map_smul,map_add,smul_eq_mul]
      linarith [regularChord_le size i j,regularChord_le size i (j+1)]

private theorem RingContours.edge_pins (size : 3 ≤ n) (i : ZMod n) :
    (d.edgeFace size i).pins = Set.range (d.lensPin i) := by
  let m := ring_marks n size o
  have vertex (j : ZMod n) : regularChordForm i (equatorPoint j) = regularChordLevel n ↔ j=i ∨ j=i+1 := by
    refine ⟨fun e => Classical.byContradiction fun away => (regularChord_strict size away).ne e,?_⟩
    rintro (rfl|rfl)
    · exact (regularChord_ends _).1
    · exact (regularChord_ends _).2
  have middle (s : Bool) (j : ZMod n) : regularChordForm i (ringPins G o.marks o.ringCorner 0 (d.pin s j)) =
      regularChordLevel n ↔ j=i := by
    rw [d.horizontal_mid size,map_smul,map_add,smul_eq_mul]
    constructor
    · intro h
      have first := (vertex j).mp (by linarith [regularChord_le size i j,regularChord_le size i (j+1)])
      have last := (vertex (j+1)).mp (by linarith [regularChord_le size i j,regularChord_le size i (j+1)])
      rcases last with last | last
      · rcases first with first | first
        · exact first
        · exact (prev_ne_next size j (by linear_combination first-last)).elim
      · exact add_right_cancel last
    · rintro rfl
      rw [(regularChord_ends j).1,(regularChord_ends j).2]
      ring
  ext v
  constructor
  · rintro ⟨on,h⟩
    change regularChordForm i (ringPins G o.marks o.ringCorner 0 v) = regularChordLevel n at h
    rcases (show o.marks.corner _ ∨ o.marks.middle _ from on) with c|u
    · obtain ⟨j,rfl⟩ := (o.ring_marked m _).mp c
      rw [horizontal_corner size] at h
      rcases (vertex _).mp h with e|e
      · exact ⟨0,congrArg o.ringCorner e.symm⟩
      · exact ⟨1,congrArg o.ringCorner e.symm⟩
    · obtain ⟨s,j,rfl⟩ := (d.is_mid m _).mp u
      obtain rfl := (middle s j).mp h
      cases s
      · exact ⟨3,rfl⟩
      · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    have c (k : ZMod n) (eq : k=i ∨ k=i+1) : o.ringCorner k ∈ (d.edgeFace size i).pins := by
      refine ⟨Or.inl ((o.ring_marked m _).mpr ⟨k,rfl⟩),?_⟩
      change regularChordForm i (ringPins G o.marks o.ringCorner 0 (o.ringCorner k)) = _
      rw [horizontal_corner size]
      exact (vertex k).mpr eq
    have u (s : Bool) : d.pin s i ∈ (d.edgeFace size i).pins := ⟨Or.inr (o.middle_at m _),(middle s i).mpr rfl⟩
    fin_cases j
    · exact c i (Or.inl rfl)
    · exact c (i+1) (Or.inr rfl)
    · exact u true
    · exact u false

noncomputable def RingContours.drawing (t : ℝ) : V → Point3 :=
  harmonicLayerPoint G o.marks.skeleton (ringPins G o.marks o.ringCorner t) (ringHeight G o.marks d.sign t)

theorem RingContours.lens_separates (size : 3 ≤ n) (i : ZMod n)
    (reaches : ∀ v, ∃ u ∈ markedSet G o.marks.skeleton, G.graph.Reachable v u)
    (rows : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton)))
    {x y : V} (lens : d.onLens i x) (initial : d.drawing 0 x = d.drawing 0 y) {t : ℝ} (positive : 0 < t)
    (equal : d.drawing t x = d.drawing t y) : x=y := by
  let F := markedSet G o.marks.skeleton
  let q := ringPins G o.marks o.ringCorner
  have horiz : harmonicPlacement G F (q 0) x = harmonicPlacement G F (q 0) y :=
    Prod.ext (congrArg (fun v : Point3 => v.1) initial) (congrArg (fun v : Point3 => v.2.1) initial)
  let face := d.edgeFace size i
  have hx := (face.placement_eq_iff reaches x).mpr (fun u pos => d.edge_pins size i ▸ lens u pos)
  rw [horiz] at hx
  have hy := (face.placement_eq_iff reaches y).mp hx
  apply harmonicPlacement_separates (d.spatialPins t) (d.lens_independent size i positive) reaches rows
  · intro u h
    exact h.elim (lens u) (fun p => d.edge_pins size i ▸ hy u p)
  · have h1 := congrArg (fun v : Point3 => v.1) equal
    have h2 := congrArg (fun v : Point3 => v.2.1) equal
    have h3 := congrArg (fun v : Point3 => v.2.2) equal
    funext j
    simp only [RingContours.drawing,harmonicLayerPoint,harmonicPlacement,Prod.fst_sum,Prod.snd_sum,
      Prod.smul_fst,Prod.smul_snd] at h1 h2 h3
    fin_cases j <;> simp only [harmonicPlacement,RingContours.spatialPins,liftPoint,Finset.sum_apply,Pi.smul_apply]
    · exact h1
    · exact h2
    · exact h3

end PlanarWL.Article
