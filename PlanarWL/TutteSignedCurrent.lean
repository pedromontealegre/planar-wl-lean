import PlanarWL.ContactSeparation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Corrientes en la red de resortes dirigidos. La masa que abandona la
red por una fila del borde hace invertible el problema de Dirichlet.
Cada componente de corriente positiva contiene una fuente positiva. -/

namespace PlanarWL.Tutte
open scoped Classical Matrix
noncomputable section

variable {X : Type} [Fintype X] {J : SimpleGraph X}

structure GroundedNetwork (J : SimpleGraph X) where
  weight : Matrix X X ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  positive : ∀ x y, 0 < weight x y ↔ J.Adj x y
  rows : ∀ x, ∑ y, weight x y ≤ 1
  ground : ∃ x, ∑ y, weight x y < 1
  connected : J.Preconnected

namespace GroundedNetwork
variable (N : GroundedNetwork J)

/-- Balance en cada vértice para una fuente con signo. -/
def Current (s f : X → ℝ) : Prop :=
  ∀ x, f x = s x + ∑ y, f y * N.weight y x

theorem Current.neg {s f : X → ℝ} (h : N.Current s f) : N.Current (-s) (-f) := by
  intro x
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ←neg_add] using congrArg Neg.neg (h x)

private theorem strict_row (S : Finset X) (hn : S.Nonempty) :
    ∃ x ∈ S, ∑ y ∈ S, N.weight x y < 1 := by
  classical
  obtain ⟨g,hg⟩ := N.ground
  by_cases inside : g ∈ S
  · exact ⟨g,inside,(Finset.sum_le_univ_sum_of_nonneg (fun y => N.nonneg g y)).trans_lt hg⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨w⟩ := N.connected x g
  obtain ⟨d,_,hd,ho⟩ := w.exists_boundary_dart (S : Set X) hx inside
  have lt : ∑ y ∈ S, N.weight d.fst y < ∑ y, N.weight d.fst y := by
    exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ d.snd) ho ((N.positive ..).2 d.adj)
      (fun y _ _ => N.nonneg _ y)
  exact ⟨d.fst,hd,lt.trans_le (N.rows _)⟩

/-- El balance total en una componente positiva pierde masa en una fila,
bien hacia el complemento, bien hacia los clavos. -/
private theorem source_in_set {s f : X → ℝ} (bal : N.Current s f)
    (S : Finset X) (hn : S.Nonempty) (pos : ∀ x ∈ S, 0 < f x)
    (closed : ∀ x ∈ S, ∀ y ∉ S, J.Adj x y → f y ≤ 0) : ∃ x ∈ S, 0 < s x := by
  classical
  by_contra! no
  let r (x : X) := ∑ y ∈ S, N.weight x y
  have upper (x : X) : r x ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (fun y => N.nonneg x y)).trans (N.rows x)
  have incoming (x : X) (hx : x ∈ S) : ∑ y, f y*N.weight y x ≤ ∑ y ∈ S, f y*N.weight y x := by
    rw [←Finset.sum_add_sum_compl S]
    apply le_of_sub_nonpos
    have rest : ∑ y ∈ Sᶜ, f y*N.weight y x ≤ 0 := by
      apply Finset.sum_nonpos
      intro y hy
      by_cases edge : J.Adj y x
      · exact mul_nonpos_of_nonpos_of_nonneg (closed x hx y (Finset.mem_compl.mp hy) edge.symm) (N.nonneg ..)
      · simp [le_antisymm (not_lt.mp (mt (N.positive y x).mp edge)) (N.nonneg y x)]
    linarith only [rest]
  obtain ⟨g,hg,loss⟩ := N.strict_row S hn
  have less : ∑ x ∈ S, f x*r x < ∑ x ∈ S, f x :=
    Finset.sum_lt_sum (fun x hx => by simpa using mul_le_mul_of_nonneg_left (upper x) (pos x hx).le)
      ⟨g,hg,by simpa [r] using mul_lt_mul_of_pos_left loss (pos g hg)⟩
  have budget : ∑ x ∈ S, f x ≤ ∑ x ∈ S, f x*r x := calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, f y*N.weight y x := Finset.sum_le_sum fun x hx => by
      linarith only [bal x, no x hx, incoming x hx]
    _ = _ := by simp only [r,Finset.mul_sum]; exact Finset.sum_comm
  exact (not_lt_of_ge budget) less

theorem positive_reaches_source {s f : X → ℝ} (bal : N.Current s f)
    (x : {v // 0 < f v}) : ∃ y : {v // 0 < f v},
      (J.induce {v | 0 < f v}).Reachable x y ∧ 0 < s y := by
  classical
  let K := J.induce {v | 0 < f v}
  let S : Finset X := Finset.univ.filter fun v => ∃ hv : 0 < f v, K.Reachable x ⟨v,hv⟩
  have mem (v : X) : v ∈ S ↔ ∃ hv : 0 < f v, K.Reachable x ⟨v,hv⟩ := by simp [S]
  have hn : x.val ∈ S := (mem _).2 ⟨x.property,.refl _⟩
  obtain ⟨y,hy,source⟩ := N.source_in_set bal S ⟨_,hn⟩ (fun v hv => ((mem _).1 hv).choose) (by
    intro a ha b hb ab
    by_contra! hp
    obtain ⟨pa,path⟩ := (mem _).1 ha
    exact hb ((mem _).2 ⟨hp,path.trans (SimpleGraph.Adj.reachable (show K.Adj ⟨a,pa⟩ ⟨b,hp⟩ from ab))⟩))
  obtain ⟨hp,path⟩ := (mem _).1 hy
  exact ⟨⟨y,hp⟩,path,source⟩

theorem positive_preconnected {s f : X → ℝ} (bal : N.Current s f)
    (clique : ∀ a b, 0 < s a → 0 < s b → a ≠ b → J.Adj a b) :
    (J.induce {v | 0 < f v}).Preconnected := by
  intro a b
  obtain ⟨u,au,hu⟩ := N.positive_reaches_source bal a
  obtain ⟨v,bv,hv⟩ := N.positive_reaches_source bal b
  by_cases h : u=v
  · exact au.trans (h ▸ bv.symm)
  exact au.trans ((SimpleGraph.Adj.reachable (show (J.induce {v | 0 < f v}).Adj u v from
    clique _ _ hu hv (fun e => h (Subtype.ext e)))).trans bv.symm)

theorem exists_current (s : X → ℝ) : ∃ f, N.Current s f := by
  classical
  let M : Matrix X X ℝ := 1-N.weight
  have balance (f : X → ℝ) : N.Current (f ᵥ* M) f := by
    intro x
    rw [show M = 1-N.weight from rfl, Matrix.vecMul_sub, Matrix.vecMul_one]
    exact (sub_add_cancel (f x) (∑ y, f y*N.weight y x)).symm
  have kernel (f : X → ℝ) (zero : f ᵥ* M = 0) : f=0 := by
    have bal : N.Current 0 f := zero ▸ balance f
    have no {g : X → ℝ} (h : N.Current 0 g) (x : X) : g x ≤ 0 := by
      by_contra! hp
      obtain ⟨y,_,hy⟩ := N.positive_reaches_source h ⟨x,hp⟩
      exact lt_irrefl (0:ℝ) hy
    funext x
    have hn : N.Current 0 (-f) := by simpa using bal.neg N
    exact le_antisymm (no bal x) (neg_nonpos.mp (no hn x))
  have inj : Function.Injective M.vecMul := by
    intro f g eq
    change f ᵥ* M = g ᵥ* M at eq
    apply sub_eq_zero.mp
    apply kernel
    rw [Matrix.sub_vecMul,eq,sub_self]
  obtain ⟨f,hf⟩ := (Matrix.vecMul_surjective_iff_isUnit.2 (Matrix.vecMul_injective_iff_isUnit.1 inj)) s
  exact ⟨f,hf ▸ balance f⟩

end GroundedNetwork
end
end PlanarWL.Tutte
