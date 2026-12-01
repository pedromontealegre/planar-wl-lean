import PlanarWL.SpacePropagation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-! Las reglas de transporte axial de la sección 7. El espejo es una simetría
del poliedro completo y puede no permutar los vértices adicionales del dibujo. -/

namespace PlanarWL

/-- Una forma lineal con normal no nula toma al menos dos valores sobre las
esquinas de un núcleo que genera afínmente el espacio (lema de los extremos). -/
theorem corner_dots_vary {B : Type*} [Nonempty B] (p : B → Point3)
    (full : affineSpan ℝ (Set.range p) = ⊤) {x : Point3} (hx : x ≠ 0) :
    ∃ u v, dot3 x (p u) ≠ dot3 x (p v) := by
  classical
  by_contra! same
  let b := Classical.choice (inferInstance : Nonempty B)
  have all (z : Point3) : dot3 x z = dot3 x (p b) := by
    apply affineSpan_induction (k := ℝ) (s := Set.range p) (p := fun w => dot3 x w = dot3 x (p b))
      (show z ∈ affineSpan ℝ (Set.range p) by rw [full]; trivial)
    · rintro _ ⟨i,rfl⟩
      exact same i b
    · intro t u v w hu hv hw
      have lin : dot3 x (t • (u-v) + w) = t*(dot3 x u-dot3 x v) + dot3 x w := by
        simp [dot3]
        ring
      simpa only [hu,hv,hw,sub_self,mul_zero,zero_add] using lin
  have self := (all x).trans (all 0).symm
  simp [dot3] at self
  exact (RowFrame.self_pos hx).ne' self

abbrev Orientation := Multiplicative (ZMod 2)

private theorem direct_or_mirror {Γ : Type*} [Group Γ] (o : Γ →* Orientation)
    {s : Γ} (reverse : o s ≠ 1) (h : Γ) : h ∈ o.ker ∨ h*s ∈ o.ker := by
  have parity : ∀ i j : Orientation, j ≠ 1 → i = 1 ∨ i*j = 1 := by decide
  simpa only [MonoidHom.mem_ker,map_mul] using parity (o h) (o s) reverse

/-- El subgrupo que conserva la fila es todo el grupo de rotaciones axiales
si este tiene orden primo y la fila admite una rotación no trivial. -/
theorem full_row_rotations {R : Type*} [Group R] (S : Subgroup R)
    (prime : (Nat.card R).Prime) (rotates : ∃ r ∈ S, r ≠ 1) : S = ⊤ := by
  letI : Fact (Nat.card R).Prime := ⟨prime⟩
  rcases S.eq_bot_or_eq_top_of_prime_card with bot | top
  · obtain ⟨r,hr,ne⟩ := rotates
    rw [bot,Subgroup.mem_bot] at hr
    exact (ne hr).elim
  · exact top

/-- Regla del espejo común. La acción se define en el espacio ambiente.
Las rotaciones de la fila transportan sus puntos etiquetados. -/
theorem common_mirror_color {Γ P V C : Type*} [Group Γ] [MulAction Γ P]
    (o : Γ →* Orientation) (row : Subgroup o.ker) (prime : (Nat.card o.ker).Prime)
    (rotates : ∃ r ∈ row, r ≠ 1) (p : V → P) (inject : Function.Injective p) (label : V → C)
    (invariant : ∀ r ∈ row, ∀ v, ∃ w, p w = (r.val : Γ) • p v ∧ label w = label v)
    {s : Γ} (reverse : o s ≠ 1) {y z : V} (mirror : s • p y = p y)
    {h : Γ} (image : p z = h • p y) : label z = label y := by
  have everything := full_row_rotations row prime rotates
  obtain ⟨r,hr,atY⟩ : ∃ r ∈ o.ker, r • p y = h • p y := by
    rcases direct_or_mirror o reverse h with hh | hs
    · exact ⟨h,hh,rfl⟩
    · exact ⟨h*s,hs,by rw [mul_smul,mirror]⟩
  let direct : o.ker := ⟨r,hr⟩
  have member : direct ∈ row := everything ▸ Subgroup.mem_top direct
  obtain ⟨w,place,color⟩ := invariant direct member y
  exact (inject (place.trans (atY.trans image.symm))) ▸ color

abbrev QuarterTurns := Multiplicative (ZMod 4)
def halfTurn : QuarterTurns := Multiplicative.ofAdd 2

/-- Todo subgrupo rotacional no trivial del eje de orden cuatro contiene la media vuelta. -/
theorem halfTurn_mem (row : Subgroup QuarterTurns) (rotates : ∃ r ∈ row, r ≠ 1) : halfTurn ∈ row := by
  have square : ∀ r : QuarterTurns, r ≠ 1 → r = halfTurn ∨ r*r = halfTurn := by decide
  obtain ⟨r,hr,ne⟩ := rotates
  rcases square r ne with h | h
  · exact h ▸ hr
  · exact h ▸ row.mul_mem hr hr

abbrev SignedAxis := Fin 3 × Bool

def axisDot (x y : SignedAxis) : ℤ :=
  if x.1 = y.1 then (if x.2 = y.2 then 1 else -1) else 0

def halfImage (x y : SignedAxis) : SignedAxis :=
  if x.1 = y.1 then y else (y.1,!y.2)

/-- Sobre las seis direcciones, fijar dos vectores de ejes distintos limita
la imagen de cada vértice a él mismo o a su imagen por la media vuelta en x. -/
theorem two_axes_options : ∀ a x y z : SignedAxis, a.1 ≠ x.1 →
    axisDot a z = axisDot a y → axisDot x z = axisDot x y → z = y ∨ z = halfImage x y := by decide

theorem two_axes_color {C : Type*} (label : SignedAxis → C) (x a y z : SignedAxis)
    (apart : a.1 ≠ x.1) (anchor : axisDot a z = axisDot a y) (fixed : axisDot x z = axisDot x y)
    (row : Subgroup QuarterTurns) (rotates : ∃ r ∈ row, r ≠ 1)
    (half : halfTurn ∈ row → ∀ i, label (halfImage x i) = label i) : label z = label y := by
  rcases two_axes_options a x y z apart anchor fixed with rfl | rfl
  · rfl
  · exact half (halfTurn_mem row rotates) y

section Arcs

variable {V : Type*} [Fintype V] {G : Graph V} {p : V → Point3} {root : V}

/-- Aplicación de la regla del espejo a una etiqueta de arco. Las alineaciones
de la fila actúan en el estabilizador axial del núcleo; el espejo solo tiene
que pertenecer a ese grupo geométrico. -/
theorem frameArc_of_common_mirror {Γ : Type*} [Group Γ] [MulAction Γ Point3]
    {a x y : V} (known : FrameColumn G p root a) (nonzero : p x ≠ 0) (inject : Function.Injective p)
    (orientation : Γ →* Orientation) (row : Subgroup orientation.ker)
    (prime : (Nat.card orientation.ker).Prime) (rotates : ∃ r ∈ row, r ≠ 1)
    (invariant : ∀ r ∈ row, ∀ v, ∃ w, p w = (r.val : Γ) • p v ∧ profile G x w = profile G x v)
    (mirror : Γ) (reverse : orientation mirror ≠ 1) (fixedY : mirror • p y = p y)
    (action : ∀ k : Equiv.Perm V, k x = x → (∀ i, profile G i i = profile G (k i) (k i)) →
      (∀ i j, dot3 (p i) (p j) = dot3 (p (k i)) (p (k j))) → ∃ h : Γ, p (k y) = h • p y) :
    FrameArc G p root x y := by
  apply FrameArc.stabilizer known nonzero
  intro k _ fixed diagonal gram
  obtain ⟨h,hy⟩ := action k fixed diagonal gram
  exact common_mirror_color orientation row prime rotates p inject (profile G x) invariant reverse fixedY hy

def axisSign (b : Bool) : ℝ := if b then 1 else -1

def axisPosition (h : ℝ) (u : SignedAxis) : Point3 :=
  (if u.1 = 0 then axisSign u.2 * h else 0,if u.1 = 1 then axisSign u.2 * h else 0,
    if u.1 = 2 then axisSign u.2 * h else 0)

theorem axisPosition_dot (h : ℝ) (x y : SignedAxis) :
    dot3 (axisPosition h x) (axisPosition h y) = h^2 * (axisDot x y : ℝ) := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    norm_num [axisPosition,axisSign,dot3,axisDot,Fin.ext_iff] <;> ring

/-- Caso excepcional de las seis esquinas del octaedro y del dodecaedro
rómbico. La marca diagonal de Y asegura que la nueva alineación sigue en Y.
Los productos con los dos vectores fijos recuperan los tres ejes. -/
theorem frameArc_of_two_axes_of_half (corner : SignedAxis ↪ V) (height : ℝ) (pos : height ≠ 0)
    (coords : ∀ i, p (corner i) = axisPosition height i)
    (mark : StableColor → Prop) (marked : ∀ v, mark (profile G v v) ↔ v ∈ Set.range corner)
    (a x y : SignedAxis) (apart : a.1 ≠ x.1) (known : FrameColumn G p root (corner a))
    (half : ∀ i, profile G (corner x) (corner (halfImage x i)) = profile G (corner x) (corner i)) :
    FrameArc G p root (corner x) (corner y) := by
  have scale : height^2 ≠ 0 := pow_ne_zero _ pos
  have nonzero : p (corner x) ≠ 0 := by
    intro zero
    have h := axisPosition_dot height x x
    rw [← coords,zero] at h
    exact scale (by simpa [dot3,axisDot] using h.symm)
  apply FrameArc.stabilizer known nonzero
  intro k ka kx diag gram
  have tag := (marked _).mpr (Set.mem_range_self y)
  rw [diag (corner y)] at tag
  obtain ⟨z,hz⟩ := (marked _).mp tag
  have test (i : SignedAxis) (fix : k (corner i) = corner i) : axisDot i z = axisDot i y := by
    have h := gram (corner i) (corner y)
    rw [fix,← hz,coords,coords,coords,axisPosition_dot,axisPosition_dot] at h
    exact_mod_cast mul_left_cancel₀ scale h.symm
  rw [← hz]
  rcases two_axes_options a x y z apart (test a ka) (test x kx) with rfl|rfl
  · rfl
  · exact half y

theorem frameArc_of_two_axes (corner : SignedAxis ↪ V) (height : ℝ) (pos : height ≠ 0)
    (coords : ∀ i, p (corner i) = axisPosition height i)
    (mark : StableColor → Prop) (marked : ∀ v, mark (profile G v v) ↔ v ∈ Set.range corner)
    (a x y : SignedAxis) (apart : a.1 ≠ x.1) (known : FrameColumn G p root (corner a))
    (row : Subgroup QuarterTurns) (rotates : ∃ r ∈ row, r ≠ 1)
    (half : halfTurn ∈ row → ∀ i, profile G (corner x) (corner (halfImage x i)) = profile G (corner x) (corner i)) :
    FrameArc G p root (corner x) (corner y) := by
  exact frameArc_of_two_axes_of_half corner height pos coords mark marked a x y apart known
    (half (halfTurn_mem row rotates))

end Arcs

end PlanarWL
