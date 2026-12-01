import PlanarWL.FaryWoodRotation

/-! La expansión de Wood conserva los órdenes circulares. En cada nuevo
vértice se inserta el radio que va hacia el otro en el arco libre. En los
dos vecinos comunes, el viejo radio se reemplaza por dos consecutivos. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open scoped Topology
open PolygonSeparation (Plane)

private theorem arc_signs {s a b x : Plane} (dab : orient s a b ≠ 0) (dax : orient s a x ≠ 0)
    (dxb : orient s x b ≠ 0) : InCounterclockwiseArc s a b x ↔
      (0 < orient s a x ∧ 0 < orient s x b) ∨
        (orient s a b < 0 ∧ (0 < orient s a x ∨ 0 < orient s x b)) := by
  rw [InCounterclockwiseArc,inOpenSector_iff_turns dab,mul_pos_iff,mul_pos_iff]
  rcases lt_or_gt_of_ne dab with h|h <;> rcases lt_or_gt_of_ne dax with k|k <;>
    rcases lt_or_gt_of_ne dxb with l|l <;>
    simp [h,not_lt_of_ge h.le,k,not_lt_of_ge k.le,l,not_lt_of_ge l.le]

private theorem signs {r t : ℝ} (same : 0 < r*t) : (0<t ↔ 0<r) ∧ (t<0 ↔ r<0) := by
  rcases mul_pos_iff.mp same with ⟨hr,ht⟩|⟨hr,ht⟩ <;> simp [*,not_lt_of_ge hr.le,not_lt_of_ge ht.le]

private theorem reverse_arc {s a b x : Plane} (dab : orient s a b ≠ 0) :
    InCounterclockwiseArc s b a x ↔ ¬InCounterclockwiseArc s a b x := by
  have turn : orient s b a = -orient s a b := by unfold orient; ring
  have symm (s a b x : Plane) (h : InOpenSector s a b x) : InOpenSector s b a x := by
    obtain ⟨r,t,hr,ht,eq⟩ := h
    exact ⟨t,r,ht,hr,eq.trans (add_comm ..)⟩
  have eq : InOpenSector s b a x ↔ InOpenSector s a b x := ⟨symm _ _ _ _,symm _ _ _ _⟩
  simp only [InCounterclockwiseArc,turn,neg_pos,eq]
  rcases lt_or_gt_of_ne dab with h|h <;> simp [h,not_lt_of_ge h.le]

variable {X : Type*} {p : Option X → Plane} {q : X ⊕ Bool → Plane}

/-- Orden de tres rayos con orígenes y destinos que ya eran distintos
antes de la expansión. -/
theorem PreservesTurns.arc (h : PreservesTurns p q) {i a b x : X ⊕ Bool}
    (ia : collapse i ≠ collapse a) (ib : collapse i ≠ collapse b) (ix : collapse i ≠ collapse x)
    (ab : collapse a ≠ collapse b) (ax : collapse a ≠ collapse x) (xb : collapse x ≠ collapse b) :
    InCounterclockwiseArc (q i) (q a) (q b) (q x) ↔
      InCounterclockwiseArc (p (collapse i)) (p (collapse a)) (p (collapse b)) (p (collapse x)) := by
  have hab := h _ _ _ ia ib ab
  have hax := h _ _ _ ia ix ax
  have hxb := h _ _ _ ix ib xb
  have nz {r t : ℝ} (ht : 0 < r*t) := mul_ne_zero_iff.mp ht.ne'
  rw [arc_signs (nz hab).2 (nz hax).2 (nz hxb).2,arc_signs (nz hab).1 (nz hax).1 (nz hxb).1,
    (signs hab).2,(signs hax).1,(signs hxb).1]

private theorem split_pair (gen : GeneralPosition q) (turn : PreservesTurns p q) {i j : X} (ij : i ≠ j) :
    InCounterclockwiseArc (q (.inl i)) (q (.inr false)) (q (.inl j)) (q (.inr true)) ↔
      0 < orient (q (.inr false)) (q (.inr true)) (q (.inl i)) := by
  have ij' : collapse (.inl i) ≠ collapse (.inl j) := by simpa [collapse] using ij
  have h (b : Bool) := turn (.inl i) (.inr b) (.inl j) (by simp [collapse]) ij' (by simp [collapse])
  have same := (signs (h true)).1.trans (signs (h false)).1.symm
  have ne (b : Bool) := gen (.inl i) (.inr b) (.inl j) (by simp) (by simpa using ij) (by simp)
  rw [arc_signs (ne false) (gen _ _ _ (by simp) (by simp) (by simp)) (ne true),same,
    orient_cycle (q (.inl i)) (q (.inr false)) (q (.inr true))]
  rcases lt_or_gt_of_ne (ne false) with h|h <;> simp [h,not_lt_of_ge h.le]

/-- En el extremo izquierdo la arista nueva ocupa el arco antihorario
de u a v. En el derecho ocupa el arco opuesto. En un vecino común
los dos radios sustituyen al anterior en el orden indicado por u y v. -/
structure ExpandedRotation (G : SimpleGraph (X ⊕ Bool)) (p : Option X → Plane)
    (q : X ⊕ Bool → Plane) (u v : X) : Prop where
  turns : PreservesTurns p q
  left_ray : InCounterclockwiseArc (q (.inr false)) (q (.inl u)) (q (.inl v)) (q (.inr true))
  right_ray : InCounterclockwiseArc (q (.inr true)) (q (.inl v)) (q (.inl u)) (q (.inr false))
  left_gap : ∀ i, i ≠ u → i ≠ v → G.Adj (.inr false) (.inl i) →
    ¬InCounterclockwiseArc (q (.inr false)) (q (.inl u)) (q (.inl v)) (q (.inl i))
  right_gap : ∀ i, i ≠ u → i ≠ v → G.Adj (.inr true) (.inl i) →
    ¬InCounterclockwiseArc (q (.inr true)) (q (.inl v)) (q (.inl u)) (q (.inl i))
  common : ∀ i j, G.Adj (.inr false) (.inl i) → G.Adj (.inr true) (.inl i) → i ≠ j →
    (InCounterclockwiseArc (q (.inl i)) (q (.inr false)) (q (.inl j)) (q (.inr true)) ↔ i = v)

/-- Reconstrucción del dibujo y de sus rotaciones a partir del dibujo
contraído y de la partición de su estrella. -/
theorem expand_embedding [Finite X] (G : SimpleGraph (X ⊕ Bool)) (p : Option X → Plane)
    (old : Drawing (contractGraph G) p) (gp : GeneralPosition p) {u v : X} (uv : u ≠ v)
    (order : RotationBlocks G p u v) {U : Set Plane} (near : U ∈ 𝓝 (p none)) :
    ∃ q : X ⊕ Bool → Plane, Drawing G q ∧ GeneralPosition q ∧ (∀ i, q (.inl i) = p (some i)) ∧
      q (.inr false) ∈ U ∧ q (.inr true) ∈ U ∧ ExpandedRotation G p q u v := by
  obtain ⟨q,draw,gen,fixed,l,r,turn,hu,hv⟩ := expand_from_rotation G p old gp uv order near
  have ray (b : Bool) := gen (.inr b) (.inl u) (.inl v) (by simp) (by simp) (by simpa using uv)
  have inherit (b : Bool) (i : X) (iu : i≠u) (iv : i≠v) :=
    turn.arc (i := .inr b) (a := .inl u) (b := .inl v) (x := .inl i)
      (by simp [collapse]) (by simp [collapse]) (by simp [collapse])
      (by simpa [collapse] using uv) (by simpa [collapse] using iu.symm) (by simpa [collapse] using iv)
  have uleft : 0 < orient (q (.inr false)) (q (.inl u)) (q (.inr true)) := by
    convert neg_pos.mpr hu using 1; unfold orient; ring
  have uright : 0 < orient (q (.inr true)) (q (.inr false)) (q (.inl u)) := by
    rw [orient_swap (q (.inr false))]; exact neg_pos.mpr hu
  have vright : 0 < orient (q (.inr true)) (q (.inl v)) (q (.inr false)) := by rw [←orient_cycle]; exact hv
  refine ⟨q,draw,gen,fixed,l,r,turn,?_,?_,?_,?_,?_⟩
  · exact (arc_signs (ray false) uleft.ne' hv.ne').mpr (Or.inl ⟨uleft,hv⟩)
  · exact (arc_signs (gen _ _ _ (by simp) (by simp) (by simpa using uv.symm)) vright.ne' uright.ne').mpr
      (Or.inl ⟨vright,uright⟩)
  · exact fun i iu iv edge h => (order i iu iv).1 edge ((inherit false i iu iv).mp h)
  · intro i iu iv edge h
    exact (reverse_arc (ray true)).mp h ((inherit true i iu iv).mpr ((order i iu iv).2 edge))
  · intro i j left right ij
    rw [split_pair gen turn ij]
    by_cases iv : i=v
    · subst i; exact iff_of_true hv rfl
    by_cases iu : i=u
    · subst i; exact iff_of_false (not_lt_of_ge hu.le) iv
    exact False.elim ((order i iu iv).1 left ((order i iu iv).2 right))

end PlanarWL.Tutte.Fary.Wood
