import PlanarWL.Separators
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! El color de una pareja empareja los vértices restantes con todos sus
conteos de paseos cerrados después de borrar los dos extremos. -/

namespace PlanarWL
namespace PairDetection
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

abbrev Off {I : Type*} (a : I) := {v : I // v ≠ a}

def without (G : Graph V) (a : V) : Graph (Off a) := uncolored (G.graph.induce {x | x ≠ a})

private theorem walks_without (G : Graph V) (a : V) [F : Fintype (Off a)] (x y : Off a) (n : ℕ) :
    walks (without G a) n x y = avoiding G a n x y := by
  obtain rfl : F = Subtype.fintype (fun v : V => v ≠ a) := Subsingleton.elim _ _
  induction n generalizing y with
  | zero => simp [walks, avoiding, Subtype.ext_iff]
  | succ n ih =>
    simp only [walks, avoiding]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V => v ≠ a)
      (fun v => if v = a then 0 else avoiding G a n x v * stepWeight G v y)]
    have zero (v : {v : V // ¬v ≠ a}) : (if v.val = a then 0 else avoiding G a n x v * stepWeight G v y) = 0 :=
      if_pos (not_not.mp v.property)
    simp only [zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun v _ => by
      rw [if_neg v.property, ih]
      rfl

private theorem counts_without {G : Graph V} {H : Graph W} {a : V} {c : W}
    {x y : Off a} {u v : Off c} (xy : profile G x y = profile H u v)
    (xa : profile G x a = profile H u c) (ay : profile G a y = profile H c v) (n : ℕ) :
    walks (without G a) n x y = walks (without H c) n u v := by
  rw [walks_without, walks_without, avoiding_agrees xy xa ay]

/-- La segunda primera visita solo involucra las tres parejas y sus inversas. -/
theorem closed_after_pair {G : Graph V} {H : Graph W} {a : V} {c : W}
    (b : Off a) (d : Off c) (x : Off b) (u : Off d)
    (ab : profile G a b = profile H c d)
    (ax : profile G a x.val = profile H c u.val) (xb : profile G x.val b = profile H u.val d)
    (n : ℕ) :
    walks (without (without G a) b) n x x = walks (without (without H c) d) n u u := by
  calc
    _ = avoiding (without G a) b n x.val x.val := walks_without (without G a) b x x n
    _ = avoiding (without H c) d n u.val u.val := avoiding_agrees_of_walks
      (counts_without (x := x.val) (y := x.val) (u := u.val) (v := u.val) (profile_right_endpoint ax) (profile_reverse ax) ax)
      (counts_without (x := x.val) (y := b) (u := u.val) (v := d) xb (profile_reverse ax) ab)
      (counts_without (x := b) (y := x.val) (u := d) (v := u.val) (profile_reverse xb) (profile_reverse ab) ax)
      (counts_without (x := b) (y := b) (u := d) (v := d) (profile_right_endpoint ab) (profile_reverse ab) ab) n
    _ = _ := (walks_without (without H c) d u u n).symm

theorem adj_power_walks (G : Graph V) (n : ℕ) (x y : V) :
    (G.graph.adjMatrix ℝ ^ n) x y = (walks G n x y : ℝ) := by
  induction n generalizing y with
  | zero => simp [walks, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, walks, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp [ih, stepWeight, SimpleGraph.adjMatrix_apply, apply_ite Nat.cast]

/-- Identificación del doble borrado con el inducido fuera de la pareja. -/
def residualIso (K : SimpleGraph V) (a : V) (b : Off a) :
    ((without (without (uncolored K) a) b).graph) ≃g K.induce ({a,b.val} : Set V)ᶜ where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, by
        simpa [Set.mem_insert_iff, Subtype.ext_iff] using And.intro x.val.property
          (show x.val.val ≠ b.val from fun h => x.property (Subtype.ext h))⟩
      invFun := fun x => ⟨⟨x.val,fun h => x.property (Or.inl h)⟩,
        fun h => x.property (Or.inr (congrArg Subtype.val h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

end PairDetection
end PlanarWL
