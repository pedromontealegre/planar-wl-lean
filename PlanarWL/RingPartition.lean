import PlanarWL.SkeletonContacts
import Mathlib.Data.ZMod.Basic

/-! Particiones sin cruces de los intermedios de una cara grande en el
anillo con dos caminos por arista (§5). El orden circular es el del disco. -/

namespace PlanarWL

variable {n : ℕ} [NeZero n]

/-- Dos bloques que alternan en el borde de un disco coinciden. -/
def NoncrossingBlocks (s : Setoid (ZMod n)) : Prop :=
  ∀ a b c d, a.val < b.val → b.val < c.val → c.val < d.val →
    s.r a c → s.r b d → s.r a b

private theorem consecutive_in_block (s : Setoid (ZMod n)) (nc : NoncrossingBlocks s)
    (multiple : ∀ i, ∃ j, i ≠ j ∧ s.r i j) : ∃ i, s.r i (i+1) := by
  classical
  let gap (m : ℕ) := ∃ i j : ZMod n, i.val < j.val ∧ j.val = i.val+m ∧ s.r i j
  have someGap : ∃ m, gap m := by
    obtain ⟨j,ne,same⟩ := multiple 0
    refine ⟨j.val,0,j,?_,by simp,same⟩
    have nonzero : j.val ≠ 0 := fun h => ne (((ZMod.val_eq_zero j).mp h).symm)
    simp [Nat.pos_of_ne_zero nonzero]
  let m := Nat.find someGap
  obtain ⟨i,j,lt,eq,ij⟩ := Nat.find_spec someGap
  change j.val = i.val+m at eq
  have shortest {a b : ZMod n} (ab : a.val < b.val) (close : b.val < a.val+m) : ¬ s.r a b := by
    intro rel
    have candidate : gap (b.val-a.val) := ⟨a,b,ab,by omega,rel⟩
    have le : m ≤ b.val-a.val := Nat.find_min' someGap candidate
    omega
  have successor : ((i.val+1 : ℕ) : ZMod n) = i+1 := by simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  have below : i.val+1 < n := by have := ZMod.val_lt j; omega
  have val : (i+1).val = i.val+1 := by rw [← successor,ZMod.val_natCast_of_lt below]
  by_cases one : m = 1
  · exact ⟨i,(ZMod.val_injective n (by omega : j.val = (i+1).val)) ▸ ij⟩
  let k := i+1
  have ik : i.val < k.val := by change i.val < (i+1).val; omega
  have kj : k.val < j.val := by change (i+1).val < j.val; omega
  have diff : ¬ s.r i k := shortest ik (by omega)
  obtain ⟨t,ne,kt⟩ := multiple k
  have distinct : k.val ≠ t.val := fun h => ne (ZMod.val_injective n h)
  rcases lt_trichotomy t.val i.val with ti | ti | ti
  · have cross := nc t i k j ti ik kj (s.symm kt) ij
    exact (diff (s.trans (s.symm cross) (s.symm kt))).elim
  · exact (diff (s.symm ((ZMod.val_injective n ti) ▸ kt))).elim
  · rcases lt_trichotomy t.val j.val with tj | tj | tj
    · rcases lt_or_gt_of_ne distinct with kt' | tk'
      · exact (shortest kt' (by omega) kt).elim
      · exact (shortest tk' (by omega) (s.symm kt)).elim
    · exact (diff (s.trans ij (s.symm ((ZMod.val_injective n tj) ▸ kt)))).elim
    · exact (diff (nc i k j t ik kj tj ij kt)).elim

/-- El número de intermedios de la clase de u incidentes a la rama a_j.
En esta cara son exactamente j y j-1 los intermedios incidentes. -/
noncomputable def branchIncidence (s : Setoid (ZMod n)) (u j : ZMod n) : ℕ := by
  classical
  exact (if s.r u j then 1 else 0) + (if s.r u (j-1) then 1 else 0)

/-- La igualdad de las entradas del producto equivalencia por incidencia,
junto con la partición sin cruces, obliga a que el bloque llene toda la cara
en cuanto cada clase tenga al menos dos intermedios. -/
theorem ring_block_fills_face (s : Setoid (ZMod n)) (nc : NoncrossingBlocks s)
    (multiple : ∀ i, ∃ j, i ≠ j ∧ s.r i j)
    (incidences : ∀ u, branchIncidence s u u = branchIncidence s u (u+1)) :
    ∀ i j, s.r i j := by
  classical
  have propagate (u : ZMod n) (prev : s.r u (u-1)) : s.r u (u+1) := by
    by_contra no
    have h := incidences u
    simp [branchIncidence,s.refl,prev,no] at h
  obtain ⟨i,first⟩ := consecutive_in_block s nc multiple
  have walk (m : ℕ) : s.r i (i+m) ∧ s.r (i+m) (i+m+1) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,add_zero] using And.intro (s.refl i) first
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨s.trans ih.1 ih.2,propagate _ (by simpa using s.symm ih.2)⟩
  have all (v : ZMod n) : s.r i v := by
    have endPoint : i+((v-i).val : ZMod n) = v := by rw [ZMod.natCast_zmod_val]; abel
    exact endPoint ▸ (walk (v-i).val).1
  exact fun u v => s.trans (s.symm (all u)) (all v)

end PlanarWL
