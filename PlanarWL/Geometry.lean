import PlanarWL.Cycles
import PlanarWL.Harmonic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Ring

/-! Reconstrucción tras alinear una fila y el Gram. -/

namespace PlanarWL

/-- Reconstrucción angular del lema de alineación. En un círculo de radio y
etiqueta fijos, cada proyección cuenta juntas las dos posiciones reflejadas.
El sector vacío entre los rayos elegidos fija todas las multiplicidades. -/
theorem counts_of_two_axes {θ : ℝ} (hθ : 0 < θ) (A B : ℝ → ℕ)
    (axis₀ : ∀ x, A x + A (-x) = B x + B (-x))
    (axisθ : ∀ x, A x + A (2*θ-x) = B x + B (2*θ-x))
    (gap : ∀ x, 0 < x → x < θ → A x = B x) : A = B := by
  let d := fun x => (A x : ℤ) - B x
  have left (x) : d (-x) = -d x := by have := axis₀ x; dsimp [d]; omega
  have right (x) : d (2*θ - x) = -d x := by have := axisθ x; dsimp [d]; omega
  have period : Function.Periodic d (2*θ) := by
    intro x
    rw [show x + 2*θ = 2*θ - -x by ring, right, left, neg_neg]
  have first (x) (hx : 0 ≤ x) (hx' : x ≤ θ) : d x = 0 := by
    rcases hx.eq_or_lt with rfl | hx
    · have he := left 0
      rw [neg_zero] at he
      omega
    rcases hx'.eq_or_lt with rfl | hx'
    · have he := right x
      rw [show 2*x - x = x by ring] at he
      omega
    · simp [d, gap x hx hx']
  have fundamental (x) (hx : 0 ≤ x) (hx' : x < 2*θ) : d x = 0 := by
    by_cases h : x ≤ θ
    · exact first x hx h
    · have hzero := first (2*θ-x) (by linarith) (by linarith)
      rw [right] at hzero
      omega
  have hp : 0 < 2*θ := by linarith
  funext x
  have bounds := toIcoMod_mem_Ico' hp x
  have hz := fundamental _ bounds.1 bounds.2
  change d (x - toIcoDiv hp 0 x • (2*θ)) = 0 at hz
  rw [period.sub_zsmul_eq] at hz
  dsimp [d] at hz
  omega

/-- El baricentro de una órbita finita de un giro sin dirección fija
impide que toda la órbita quede en un semiplano abierto por el origen. -/
theorem orbit_meets_nonpositive {I E : Type*} [Fintype I] [Nonempty I] [AddCommGroup E]
    [Module ℝ E] (p : I → E) (rotate : E →ₗ[ℝ] E) (next : I ≃ I)
    (orbit : ∀ i, rotate (p i) = p (next i)) (fixed : ∀ v, rotate v = v → v = 0)
    (height : E →ₗ[ℝ] ℝ) : ∃ i, height (p i) ≤ 0 := by
  by_contra! pos
  have hfixed : rotate (∑ i, p i) = ∑ i, p i := by
    rw [map_sum]
    exact Fintype.sum_equiv next _ _ orbit
  have hz := congrArg height (fixed _ hfixed)
  simp only [map_sum, map_zero] at hz
  exact (ne_of_gt (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty)) hz

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- Se prescribe una biyección que alinea la fila de la raíz y una matriz
coherente. Si la etiqueta de fila y una entrada de esa matriz determinan
el testigo, la tabla de intersección recupera su color de pareja. -/
theorem pair_of_separation {K : Type*} {P : Matrix V V K} {Q : Matrix W W K}
    {a x y : V} {e : V ≃ W} (row : Column G H e a) (coherent : Agrees G H P Q)
    (aligned : ∀ i j, P i j = Q (e i) (e j))
    (sep : ∀ v, profile G v a = profile G y a → P x v = P x y → v = y) :
    profile G x y = profile H (e x) (e y) := by
  obtain ⟨k, hk⟩ := match_witnesses (row x)
  obtain ⟨v, hv⟩ := k.surjective (e y)
  obtain ⟨left, right⟩ := hk v
  rw [hv] at left right
  obtain rfl := sep v (right.trans (row y).symm) ((coherent left).trans (aligned x y).symm)
  exact left

abbrev Point3 := ℝ × ℝ × ℝ

def dot3 (p q : Point3) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def mirror (p : Point3) : Point3 := (p.1, p.2.1, -p.2.2)

private theorem mirror_of_zero {p : Point3} (z : p.2.2 = 0) : mirror p = p := by
  rcases p with ⟨a,b,c⟩
  change c = 0 at z
  simp [mirror, z]

private theorem dot_sub_mirror (p q : Point3) :
    dot3 p q - dot3 p (mirror q) = 2 * p.2.2 * q.2.2 := by
  simp only [dot3, mirror]
  ring

/-- Si dos puntos distintos de una fibra están reflejados, se recupera su
orden desde cualquier punto fuera del espejo. Las fibras unitarias pueden
estar a cualquier altura. -/
theorem iso_of_mirror_fibers {p : V → Point3} (inj : Function.Injective p) {a : V}
    (fiber : ∀ x y, profile G x a = profile G y a → p x = p y ∨ p x = mirror (p y))
    {e : V ≃ W} (row : Column G H e a) {Q : Matrix W W ℝ}
    (coherent : Agrees G H (fun i j => dot3 (p i) (p j)) Q)
    (aligned : ∀ i j, dot3 (p i) (p j) = Q (e i) (e j)) :
    ∃ f : Iso G H, f.bij = e := by
  have singleton (x y : V) (hy : (p y).2.2 = 0) :
      profile G x y = profile H (e x) (e y) :=
    pair_of_separation row coherent aligned fun v hv _ =>
      inj ((fiber v y hv).elim id (·.trans (mirror_of_zero hy)))
  refine ⟨isoOfProfiles e (fun x y => ?_), rfl⟩
  by_cases hy : (p y).2.2 = 0
  · exact singleton x y hy
  by_cases hx : (p x).2.2 = 0
  · exact profile_reverse (singleton y x hx)
  apply pair_of_separation row coherent aligned
  intro v hv hd
  rcases fiber v y hv with same | reflected
  · exact inj same
  · have zero : 2 * (p x).2.2 * (p y).2.2 = 0 := by
      rw [← dot_sub_mirror, ← reflected, hd, sub_self]
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy zero).elim

theorem iso_of_mirror {p : V → Point3} (inj : Function.Injective p) (s : V → V)
    (acts : ∀ x, p (s x) = mirror (p x)) {a : V}
    (fiber : ∀ x y, profile G x a = profile G y a → x = y ∨ x = s y)
    {e : V ≃ W} (row : Column G H e a) {Q : Matrix W W ℝ}
    (coherent : Agrees G H (fun i j => dot3 (p i) (p j)) Q)
    (aligned : ∀ i j, dot3 (p i) (p j) = Q (e i) (e j)) : ∃ f : Iso G H, f.bij = e :=
  iso_of_mirror_fibers inj (fun x y h => (fiber x y h).imp (congrArg p) (fun hs => (congrArg p hs).trans (acts y)))
    row coherent aligned

/-- Conteo en los dos extremos de cada arista (sección 7). El dato escalar
es una función del color, por ejemplo el producto escalar con el vértice
`x`. Que varíe sobre las esquinas proporciona una base para la inducción,
incluso cuando el núcleo es bipartito. -/
theorem corner_columns {B K : Type*} (core : SimpleGraph B) (connected : core.Preconnected)
    (corner : B ↪ V) {e : V ≃ W} (visible : StableColor → Prop)
    (midpoints : ∀ b c, core.Adj b c → ∃ m, Column G H e m ∧
      ∀ z, visible (profile G z m) ↔ z = corner b ∨ z = corner c)
    (scalar : StableColor → K)
    (aligned : ∀ x b, scalar (profile G x (corner b)) = scalar (profile H (e x) (e (corner b))))
    (varies : ∀ x, ∃ b c, scalar (profile G x (corner b)) ≠ scalar (profile G x (corner c))) :
    ∀ b, Column G H e (corner b) := by
  intro b x
  let source := fun v => profile G x (corner v)
  let target := fun v => profile H (e x) (e (corner v))
  let r := source b
  let good := fun v => (source v = r ↔ target v = r)
  have step (u v : B) (adj : core.Adj u v) (hu : good u) : good v := by
    obtain ⟨m, col, neighbors⟩ := midpoints u v adj
    rcases two_neighbor_colors visible (corner.injective.ne adj.ne) neighbors col x with h | h
    · change source u = target u ∧ source v = target v at h
      change source v = r ↔ target v = r
      rw [h.2]
    · change source u = target v ∧ source v = target u at h
      change source v = r ↔ target v = r
      rw [h.2, ← h.1]
      exact hu.symm
  obtain ⟨u,v,huv⟩ := varies x
  have base : ∃ w, scalar (source w) ≠ scalar r := by
    by_cases h : scalar (source u) = scalar r
    · exact ⟨v, fun hv => huv (h.trans hv.symm)⟩
    · exact ⟨u,h⟩
  obtain ⟨w, hw⟩ := base
  have hw' : good w := by
    constructor
    · exact fun hs => (hw (congrArg scalar hs)).elim
    · exact fun ht => (hw ((aligned x w).trans (congrArg scalar ht))).elim
  have propagate (j : B) (path : Relation.ReflTransGen core.Adj w j) : good j := by
    induction path with
    | refl => exact hw'
    | tail _ adj ih => exact step _ _ adj ih
  have hb := propagate b ((core.reachable_iff_reflTransGen w b).mp (connected w b))
  exact (hb.mp rfl).symm

end PlanarWL
