import PlanarWL.ContactSeparation

/-! Ecuaciones de los dibujos armónicos de las secciones 3, 5 y 6.
La solución en un disco se compara con las medidas del grafo original. -/

namespace PlanarWL

open Matrix

variable {V : Type*} [Fintype V]

theorem harmonicPlacement_boundary {M : Type*} [AddCommGroup M] [Module ℝ M]
    (G : Graph V) (F : Set V) (p : V → M) {x : V} (hx : x ∈ F) :
    harmonicPlacement G F p x = p x := by
  classical
  unfold harmonicPlacement boundaryWeights
  simp_rw [hitLimit_boundary_value G (· ∈ F) x _ (Or.inl hx)]
  rw [Finset.sum_eq_single x]
  · simp [indicator,hx]
  · intro y _ ne; simp [indicator,Ne.symm ne]
  · simp

theorem harmonicPlacement_mean (G : Graph V) (F : Set V) (p : V → ℝ) {x : V} (hx : x ∉ F) :
    harmonicPlacement G F p x = ∑ y, transition G x y * harmonicPlacement G F p y := by
  classical
  unfold harmonicPlacement boundaryWeights
  simp only [smul_eq_mul]
  simp_rw [harmonic_value G (· ∈ F) x _ hx,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

/-- Unicidad para cualquier dato de frontera real. Se aplica coordenada
a coordenada a los dibujos en dos o tres dimensiones. -/
theorem harmonicPlacement_unique (G : Graph V) (F : Set V) (p : V → ℝ)
    (reaches : ∀ x, ∃ u ∈ F, G.graph.Reachable x u) (f : V → ℝ)
    (pins : ∀ x ∈ F, f x = p x)
    (mean : ∀ x ∉ F, f x = ∑ y, transition G x y * f y) :
    f = harmonicPlacement G F p :=
  harmonic_unique G _ reaches (fun x hx => (pins x hx).trans (harmonicPlacement_boundary G F p hx).symm)
    mean (fun _ hx => harmonicPlacement_mean G F p hx)

/-- Al restringir al disco D se conservan los vecinos de cada vértice interior.
Las ecuaciones locales de Tutte determinan allí las posiciones que calcula W_F. -/
theorem harmonicPlacement_on_disk (G : Graph V) (F D : Set V) (p : V → ℝ)
    (reaches : ∀ x, ∃ u ∈ F, G.graph.Reachable x u)
    (neighbors : ∀ x ∈ D, x ∉ F → ∀ y, G.graph.Adj x y → y ∈ D)
    (f : V → ℝ) (pins : ∀ x ∈ D, x ∈ F → f x = p x)
    (mean : ∀ x ∈ D, x ∉ F → f x = ∑ y, transition G x y * f y) {x : V} (hx : x ∈ D) :
    f x = harmonicPlacement G F p x := by
  classical
  let w := harmonicPlacement G F p
  let mix := fun y => if y ∈ D then f y else w y
  have fixed (y : V) (hy : y ∈ F) : mix y = p y := by
    by_cases inside : y ∈ D
    · simp [mix,inside,pins y inside hy]
    · simpa only [mix,if_neg inside] using harmonicPlacement_boundary G F p hy
  have harmonic (v : V) (outside : v ∉ F) : mix v = ∑ y, transition G v y * mix y := by
    by_cases inside : v ∈ D
    · rw [show mix v = f v by simp [mix,inside],mean v inside outside]
      apply Finset.sum_congr rfl
      intro y _
      by_cases zero : transition G v y = 0
      · simp [zero]
      have pos := lt_of_le_of_ne ((transition_stochastic G).nonneg v y) (Ne.symm zero)
      have present : y ∈ D := (transition_step pos).elim (fun eq => eq ▸ inside) (neighbors v inside outside y)
      simp [mix,present]
    · rw [show mix v = w v by simp [mix,inside],show w v = _ from harmonicPlacement_mean G F p outside]
      apply Finset.sum_congr rfl
      intro y _
      by_cases yd : y ∈ D
      · by_cases yf : y ∈ F
        · simp [mix,yd,pins y yd yf,harmonicPlacement_boundary G F p yf]
        · have zero : transition G v y = 0 := by
            apply le_antisymm _ ((transition_stochastic G).nonneg v y)
            apply le_of_not_gt
            intro pos
            rcases transition_step pos with eq | adj
            · exact inside (eq ▸ yd)
            · exact inside (neighbors y yd yf v adj.symm)
          simp [zero]
      · simp [mix,yd,w]
  simpa only [mix,if_pos hx] using congrFun (harmonicPlacement_unique G F p reaches mix fixed harmonic) x

omit [Fintype V] in
/-- Gram de todas las posiciones del artículo, con coeficientes de los
clavos B→S seguidos de las medidas de primer impacto S→V. -/
theorem harmonicGram_formula {B S J : Type*} [Fintype B] [Fintype S] [Fintype J]
    (W : Matrix V S ℝ) (T : Matrix S B ℝ) (X : Matrix B J ℝ) :
    (W*T*X) * (W*T*X)ᵀ = W * (T * (X * Xᵀ) * Tᵀ) * Wᵀ := by
  simp only [Matrix.transpose_mul,Matrix.mul_assoc]

end PlanarWL
