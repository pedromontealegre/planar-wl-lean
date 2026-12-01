import PlanarWL.SkeletonContacts
import PlanarWL.HarmonicPlacement

/-! Construcción de la matriz T del §6.2 a partir de las incidencias
intermedio–esquina y los contactos que salen del haz. Las matrices se
extienden por ceros al conjunto completo de vértices. -/

namespace PlanarWL.PolyhedralPins

open Matrix
variable {V W : Type*} [Fintype V] [Fintype W]

structure Marks where
  corner : StableColor → Prop
  middle : StableColor → Prop
  incident : StableColor → Prop

def Marks.skeleton (m : Marks) (r : StableColor) : Prop := m.corner r ∨ m.middle r

noncomputable def incidence (G : Graph V) (m : Marks) : Matrix V V ℝ := fun x y =>
  indicator (m.middle (profile G x x) ∧ m.corner (profile G y y) ∧ m.incident (profile G x y))

noncomputable def cornerDiag (G : Graph V) (m : Marks) : Matrix V V ℝ := fun x y =>
  indicator (x = y ∧ m.corner (profile G x x))

/-- Una esquina queda en su sitio, un intermedio recibe la media de los dos extremos. -/
noncomputable def initial (G : Graph V) (m : Marks) : Matrix V V ℝ :=
  cornerDiag G m + (2:ℝ)⁻¹ • incidence G m

/-- Dos extremos comunes caracterizan a los gemelos. El contacto seleccionado
no es uno de los extremos y tampoco comparte ambos extremos con el origen. -/
noncomputable def outsideBundle (G : Graph V) (m : Marks) : Matrix V V ℝ := fun x y =>
  indicator (m.middle (profile G x x) ∧ SkeletonContact G.graph (markedSet G m.skeleton) x y ∧
    incidence G m x y = 0 ∧ ((incidence G m) * (incidence G m)ᵀ) x y ≠ 2)

noncomputable def normalizeRows (A : Matrix V V ℝ) : Matrix V V ℝ := fun x y => A x y / ∑ z, A x z

theorem normalizeRows_unit {A : Matrix V V ℝ} {x : V} (positive : 0 < ∑ z, A x z) :
    ∑ y, normalizeRows A x y = 1 := by
  simp only [normalizeRows,← Finset.sum_div]
  exact div_self positive.ne'

theorem outsideBundle_row_pos {G : Graph V} {m : Marks} {x y : V} (middle : m.middle (profile G x x))
    (contact : SkeletonContact G.graph (markedSet G m.skeleton) x y) (off : incidence G m x y = 0)
    (different : ((incidence G m) * (incidence G m)ᵀ) x y ≠ 2) :
    0 < ∑ z, outsideBundle G m x z :=
  Finset.sum_pos' (fun _ _ => indicator_nonneg _)
    ⟨y,Finset.mem_univ _,by simp [outsideBundle,indicator,middle,contact,off,different]⟩

/-- En la subdivisión doble q es el promedio de los contactos exteriores
en sus posiciones iniciales. En la simple q es el punto medio. -/
noncomputable def coefficients (G : Graph V) (m : Marks) (double : Bool) (t : ℝ) : Matrix V V ℝ :=
  let mid := (2:ℝ)⁻¹ • incidence G m
  let q := if double then normalizeRows (outsideBundle G m) * initial G m else mid
  cornerDiag G m + (1+t) • mid + t^2 • (q-mid)

variable (G : Graph V) (H : Graph W) (m : Marks)

theorem incidence_agrees : Agrees G H (incidence G m) (incidence H m) := by
  intro x y u v h
  simp only [incidence,h,profile_right_endpoint h,profile_right_endpoint (profile_reverse h)]

private theorem corner_agrees : Agrees G H (cornerDiag G m) (cornerDiag H m) := by
  intro x y u v h
  simp only [cornerDiag,profile_diagonal h,profile_right_endpoint (profile_reverse h)]

private theorem initial_agrees : Agrees G H (initial G m) (initial H m) := by
  intro x y u v h
  simp only [initial,Matrix.add_apply,Matrix.smul_apply,incidence_agrees G H m h,corner_agrees G H m h]

theorem outsideBundle_agrees : Agrees G H (outsideBundle G m) (outsideBundle H m) := by
  have inc := incidence_agrees G H m
  have common := inc.mul inc.transpose
  intro x y u v h
  simp only [outsideBundle,profile_right_endpoint (profile_reverse h),skeletonContact_agrees G H m.skeleton h,
    inc h,common h]

private theorem normalized_agrees {A : Matrix V V ℝ} {B : Matrix W W ℝ} (h : Agrees G H A B) :
    Agrees G H (normalizeRows A) (normalizeRows B) := by
  intro x y u v pair
  obtain ⟨e,he⟩ := match_witnesses pair
  exact congrArg₂ (· / ·) (h pair) (Fintype.sum_equiv e _ _ fun z => h (he z).1)

theorem coefficients_agree (double : Bool) (t : ℝ) : Agrees G H (coefficients G m double t) (coefficients H m double t) := by
  have average := (normalized_agrees G H (outsideBundle_agrees G H m)).mul (initial_agrees G H m)
  intro x y u v pair
  cases double <;>
    simp only [coefficients,Bool.false_eq_true,if_true,if_false,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
      corner_agrees G H m pair,incidence_agrees G H m pair,average pair]

theorem transported_gram (double : Bool) (t : ℝ) {P : Matrix V V ℝ} {Q : Matrix W W ℝ} (corners : Agrees G H P Q) :
    let S := markedSet G m.skeleton
    let S' := markedSet H m.skeleton
    let A := boundaryWeights G S * coefficients G m double t
    let B := boundaryWeights H S' * coefficients H m double t
    Agrees G H (A * P * Aᵀ) (B * Q * Bᵀ) := by
  have weights : Agrees G H (boundaryWeights G (markedSet G m.skeleton)) (boundaryWeights H (markedSet H m.skeleton)) := by
    apply hitLimit_agrees (transition_agrees G H)
    · intro x y u v h
      exact congrArg m.skeleton (profile_right_endpoint h)
    · intro x y u v h
      exact congrArg m.skeleton (profile_right_endpoint (profile_reverse h))
  exact (weights.mul (coefficients_agree G H m double t)).extendGram corners

end PlanarWL.PolyhedralPins
