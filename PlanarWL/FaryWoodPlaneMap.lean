import PlanarWL.FaryWoodVisibility

/-! Incidencias de la ampliación de Wood. Las caras acotadas son los
triángulos vacíos positivos. Las tres orientaciones cíclicas del marco
recorrido en sentido horario representan la cara exterior. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

theorem EmptyFace.cycle {i j k : V} (h : EmptyFace G p i j k) : EmptyFace G p j k i := by
  refine ⟨h.2.1,h.2.2.1,h.1,orient_cycle .. ▸ h.2.2.2.1,?_⟩
  exact fun v t => h.2.2.2.2 v ⟨t.2.2,t.1,t.2.1⟩

/-- La cara exterior orientada y sus dos rotaciones. -/
inductive FrameOutside (A B C : V) : V → V → V → Prop
  | first : FrameOutside A B C B A C
  | second : FrameOutside A B C A C B
  | third : FrameOutside A B C C B A

theorem FrameOutside.cycle {A B C i j k : V} (f : FrameOutside A B C i j k) : FrameOutside A B C j k i := by
  cases f <;> constructor

private theorem FrameOutside.unique {A B C i j k t : V}
    (f : FrameOutside A B C i j k) (g : FrameOutside A B C i j t) : k=t := by
  cases f <;> cases g <;> rfl

private theorem support_flat {A B C x i j : Plane} (inter : Inside A B C x) (line : orient i j x=0)
    (a : orient i j A≤0) (b : orient i j B≤0) (c : orient i j C≤0) :
    orient i j A=0 ∧ orient i j B=0 ∧ orient i j C=0 := by
  have eq : orient B C x*orient i j A+orient C A x*orient i j B+orient A B x*orient i j C =
      orient A B C*orient i j x := by unfold orient; ring
  rw [line,mul_zero] at eq
  have ha := mul_nonpos_of_nonneg_of_nonpos inter.2.1.le a
  have hb := mul_nonpos_of_nonneg_of_nonpos inter.2.2.le b
  have hc := mul_nonpos_of_nonneg_of_nonpos inter.1.le c
  exact ⟨(mul_eq_zero.mp (show orient B C x*orient i j A=0 by linarith)).resolve_left inter.2.1.ne',
    (mul_eq_zero.mp (show orient C A x*orient i j B=0 by linarith)).resolve_left inter.2.2.ne',
    (mul_eq_zero.mp (show orient A B x*orient i j C=0 by linarith)).resolve_left inter.1.ne'⟩

private def frame (V : Type*) (i : Fin 3) : V ⊕ Fin 3 := .inr i

variable {X : Type*} {H : SimpleGraph (X ⊕ Fin 3)} {q : X ⊕ Fin 3 → Plane}
local notation "A" => frame X 0
local notation "B" => frame X 1
local notation "C" => frame X 2

private theorem frame_right (pos : 0<orient (q A) (q B) (q C))
    (inner : ∀ x, Inside (q A) (q B) (q C) (q (.inl x)))
    {i j k : X ⊕ Fin 3} (f : FrameOutside A B C i j k) (v : X ⊕ Fin 3) :
    orient (q i) (q j) (q v)≤0 := by
  have all : 0≤orient (q A) (q B) (q v) ∧ 0≤orient (q B) (q C) (q v) ∧ 0≤orient (q C) (q A) (q v) := by
    rcases v with v|v
    · exact ⟨(inner v).1.le,(inner v).2.1.le,(inner v).2.2.le⟩
    · have p' := orient_cycle (q A) (q B) (q C) ▸ pos
      have p'' := orient_cycle (q B) (q C) (q A) ▸ p'
      have left (a b : Plane) : 0≤orient a b a := by simp [orient]
      have right (a b : Plane) : 0≤orient a b b := by apply le_of_eq; unfold orient; ring
      fin_cases v <;> refine ⟨?_,?_,?_⟩ <;>
        first | exact pos.le | exact p'.le | exact p''.le | exact left _ _ | exact right _ _
  cases f
  · rw [orient_swap]; linarith [all.1]
  · rw [orient_swap]; linarith [all.2.2]
  · rw [orient_swap]; linarith [all.2.1]

private theorem clockwise_of_support (gp : GeneralPosition q)
    (pos : 0<orient (q A) (q B) (q C)) (inner : ∀ x, Inside (q A) (q B) (q C) (q (.inl x)))
    {i j : X ⊕ Fin 3} (ij : i≠j) (right : ∀ v, orient (q i) (q j) (q v)≤0) :
    ∃ k, FrameOutside A B C i j k := by
  have reject (x : X) (endpoint : i=.inl x ∨ j=.inl x) : False := by
    have flat : orient (q i) (q j) (q (.inl x))=0 := by rcases endpoint with rfl|rfl <;> unfold orient <;> ring
    have eq := support_flat (inner x) flat (right A) (right B) (right C)
    by_cases ia : i=A
    · have jb : j≠B := by rcases endpoint with h|h <;> simp_all [frame]
      exact gp _ _ _ ij (ia ▸ by simp [frame]) jb eq.2.1
    by_cases ja : j=A
    · have ib : i≠B := by rcases endpoint with h|h <;> simp_all [frame]
      exact gp _ _ _ ij ib (ja ▸ by simp [frame]) eq.2.1
    exact gp _ _ _ ij ia ja eq.1
  rcases i with i|i
  · exact (reject i (Or.inl rfl)).elim
  rcases j with j|j
  · exact (reject j (Or.inr rfl)).elim
  have ab : ¬(i=0 ∧ j=1) := by rintro ⟨rfl,rfl⟩; exact not_le_of_gt pos (right C)
  have bc : ¬(i=1 ∧ j=2) := by rintro ⟨rfl,rfl⟩; exact not_le_of_gt (orient_cycle .. ▸ pos) (right A)
  have ca : ¬(i=2 ∧ j=0) := by rintro ⟨rfl,rfl⟩; exact not_le_of_gt (orient_cycle _ _ _ ▸ orient_cycle _ _ _ ▸ pos) (right B)
  have ne : i≠j := fun eq => ij (congrArg Sum.inr eq)
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (ne rfl) | exact False.elim (ab ⟨rfl,rfl⟩) | exact False.elim (bc ⟨rfl,rfl⟩)
          | exact False.elim (ca ⟨rfl,rfl⟩) | exact ⟨_,FrameOutside.first⟩ | exact ⟨_,FrameOutside.second⟩
          | exact ⟨_,FrameOutside.third⟩

/-- Mapa triangular completo del dibujo maximal con marco. -/
def framedFaces [Finite X] (full : MaximalDrawing H q) (gp : GeneralPosition q)
    (pos : 0<orient (q A) (q B) (q C))
    (edges : ∀ i j : Fin 3, i≠j → H.Adj (.inr i) (.inr j))
    (inner : ∀ x, Inside (q A) (q B) (q C) (q (.inl x))) : TriangleFaces H where
  Face i j k := EmptyFace H q i j k ∨ FrameOutside A B C i j k
  side := by
    rintro i j k (h|ext)
    · exact h.1
    · cases ext <;> apply edges <;> decide
  cycle := fun
    | Or.inl h => Or.inl h.cycle
    | Or.inr h => Or.inr h.cycle
  incident := by
    intro i j ij
    by_cases left : ∃ v, 0<orient (q i) (q j) (q v)
    · obtain ⟨k,h,unique⟩ := face_of_left_vertex full gp ij left
      refine ⟨k,Or.inl h,?_⟩
      rintro v (g|outside)
      · exact unique v g
      · obtain ⟨t,ht⟩ := left
        exact False.elim ((not_le_of_gt ht) (frame_right pos inner outside t))
    · have right (v) : orient (q i) (q j) (q v)≤0 := le_of_not_gt (fun gt => left ⟨v,gt⟩)
      obtain ⟨k,ext⟩ := clockwise_of_support gp pos inner ij.ne right
      refine ⟨k,Or.inr ext,?_⟩
      rintro v (g|h)
      · exact False.elim (left ⟨v,g.2.2.2.1⟩)
      · exact FrameOutside.unique h ext

end
end PlanarWL.Tutte.Fary.Wood
