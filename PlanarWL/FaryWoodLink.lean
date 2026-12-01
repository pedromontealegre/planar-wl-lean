import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Elección de una arista contraíble en el enlace cíclico de un vértice
de una triangulación. El argumento usa que dos cuerdas del enlace no
pueden tener extremos alternados (Wood, nota 1). -/

namespace PlanarWL.Tutte.Fary.Wood

open Set

variable {n : ℕ} [NeZero n]

/-- El orden empieza en el índice cero. Cada par de aristas con extremos
alternados tendría cuatro posiciones estrictamente ordenadas. -/
def Nonalternating (H : SimpleGraph (ZMod n)) : Prop :=
  ∀ a b c d : ZMod n, a.val < b.val → b.val < c.val → c.val < d.val →
    H.Adj a c → ¬ H.Adj b d

/-- Un ciclo con cuerdas no alternadas tiene un vértice sin cuerdas.
Si hay cuerdas, sirve el sucesor del primer extremo de una de salto mínimo. -/
theorem exists_inner_vertex_without_chord (H : SimpleGraph (ZMod n)) (size : 3 ≤ n) (nc : Nonalternating H) :
    ∃ i : ZMod n, 0 < i.val ∧ i.val+1 < n ∧ ∀ j, H.Adj i j → j = i+1 ∨ i = j+1 := by
  classical
  let chord (i j : ZMod n) := H.Adj i j ∧ j ≠ i+1 ∧ i ≠ j+1
  let gap (m : ℕ) := ∃ i j : ZMod n, i.val < j.val ∧ j.val-i.val = m ∧ chord i j
  by_cases existsChord : ∃ m, gap m
  · let m := Nat.find existsChord
    obtain ⟨a,b,ab,distance,edge⟩ := Nat.find_spec existsChord
    change b.val-a.val = m at distance
    have minGap {i j : ZMod n} (ij : i.val < j.val) (close : j.val-i.val < m) (c : chord i j) : False :=
      (Nat.not_le_of_lt close) (Nat.find_min' existsChord (show gap (j.val-i.val) from ⟨i,j,ij,rfl,c⟩))
    let i := a+1
    have val : i.val=a.val+1 := by
      have cast : ((a.val+1 : ℕ) : ZMod n) = i := by simp [i]
      rw [←cast,ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)]
    have ai : a.val < i.val := by omega
    have ib : i.val < b.val := by
      have ne : b.val ≠ i.val := fun e => edge.2.1 (ZMod.val_injective n e)
      omega
    refine ⟨i,by omega,by have := ZMod.val_lt b; omega,fun j adj => ?_⟩
    by_contra! notRim
    have c : chord i j := ⟨adj,notRim⟩
    have distinct : i.val ≠ j.val := fun eq => adj.ne (ZMod.val_injective n eq)
    by_cases left : j.val < a.val
    · exact nc j a i b left ai ib adj.symm edge.1
    by_cases right : b.val < j.val
    · exact nc a i b j ai ib right edge.1 adj
    rcases lt_or_gt_of_ne distinct with ij|ji
    · exact minGap ij (by omega) c
    · have eq : j=a := ZMod.val_injective n (by omega)
      exact notRim.2 (eq ▸ rfl)
  · let i : ZMod n := 1
    have val : i.val = 1 := by simpa [i] using (ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega))
    refine ⟨i,by omega,by omega,fun j adj => ?_⟩
    by_contra! notRim
    have c : chord i j := ⟨adj,notRim⟩
    have ne : i.val ≠ j.val := fun eq => adj.ne (ZMod.val_injective n eq)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact existsChord ⟨_,_,_,lt,rfl,c⟩
    · exact existsChord ⟨_,_,_,gt,rfl,adj.symm,c.2.2,c.2.1⟩

private theorem shift_nonalternating {H : SimpleGraph (ZMod n)} (nc : Nonalternating H) (t : ZMod n) :
    Nonalternating (H.comap (fun i => t+i)) := by
  intro a b c d ab bc cd ac bd
  let f (i : ZMod n) := t+i
  let increasing (i j k l : ZMod n) := (f i).val < (f j).val ∧ (f j).val < (f k).val ∧ (f k).val < (f l).val
  have val (i : ZMod n) : (f i).val = if t.val+i.val < n then t.val+i.val else t.val+i.val-n := by
    split_ifs with h
    · exact ZMod.val_add_of_lt h
    · exact ZMod.val_add_of_le (by omega)
  have possibilities : increasing a b c d ∨ increasing b c d a ∨ increasing c d a b ∨ increasing d a b c := by
    have := ZMod.val_lt a
    have := ZMod.val_lt b
    have := ZMod.val_lt c
    have := ZMod.val_lt d
    simp only [increasing,val]
    split_ifs <;> omega
  rcases possibilities with h|h|h|h
  · exact nc _ _ _ _ h.1 h.2.1 h.2.2 ac bd
  · exact nc _ _ _ _ h.1 h.2.1 h.2.2 bd (show H.Adj (f c) (f a) from ac.symm)
  · exact nc _ _ _ _ h.1 h.2.1 h.2.2 (show H.Adj (f c) (f a) from ac.symm) (show H.Adj (f d) (f b) from bd.symm)
  · exact nc _ _ _ _ h.1 h.2.1 h.2.2 (show H.Adj (f d) (f b) from bd.symm) ac

private theorem ear_off_step {H : SimpleGraph (ZMod n)} (size : 3 ≤ n) (nc : Nonalternating H) (a : ZMod n) :
    ∃ i, i ≠ a ∧ i ≠ a+1 ∧ ∀ j, H.Adj i j → j = i+1 ∨ i = j+1 := by
  let t := a+1
  obtain ⟨w,lo,hi,ear⟩ := exists_inner_vertex_without_chord _ size (shift_nonalternating nc t)
  have next : (w+1).val=w.val+1 := by
    have c : ((w.val+1 : ℕ) : ZMod n) = w+1 := by simp
    rw [←c,ZMod.val_natCast_of_lt hi]
  refine ⟨t+w,?_,?_,fun j edge => ?_⟩
  · intro same
    have zero : w+1 = 0 := by dsimp [t] at same; linear_combination same
    rw [zero,ZMod.val_zero] at next; omega
  · intro same
    have zero : w=0 := by dsimp [t] at same; linear_combination same
    rw [zero,ZMod.val_zero] at lo; omega
  · have e : (H.comap (fun i => t+i)).Adj w (j-t) := by change H.Adj _ (t+(j-t)); simpa [add_comm] using edge
    rcases ear _ e with h|h
    · left; linear_combination h
    · right; linear_combination h

/-- Se puede elegir el vértice sin cuerdas evitando los dos extremos
de cualquier arista fijada en el enlace, sea un lado o una cuerda. -/
theorem exists_ear_off_edge {H : SimpleGraph (ZMod n)} (size : 3 ≤ n) (nc : Nonalternating H)
    {a b : ZMod n} (edge : H.Adj a b) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ ∀ j, H.Adj i j → j = i+1 ∨ i = j+1 := by
  by_cases fwd : b=a+1
  · subst b; exact ear_off_step size nc a
  by_cases rev : a=b+1
  · obtain ⟨i,ib,ia,h⟩ := ear_off_step size nc b
    exact ⟨i,rev ▸ ia,ib,h⟩
  obtain ⟨i,_,_,ear⟩ := exists_inner_vertex_without_chord _ size nc
  refine ⟨i,?_,?_,ear⟩
  · rintro rfl; exact (ear _ edge).elim fwd rev
  · rintro rfl; exact (ear _ edge.symm).elim rev fwd

omit [NeZero n] in
/-- En el ciclo que enumera todos los vecinos, un vértice sin cuerdas
da un radio cuyos vecinos comunes son el predecesor y el sucesor. -/
theorem common_neighbors_of_ear {V : Type*} (G : SimpleGraph V) (s : V)
    (link : ZMod n ↪ V) (size : 3 ≤ n) (neighbors : ∀ x, G.Adj s x ↔ x ∈ range link)
    (rim : ∀ i, G.Adj (link i) (link (i+1))) {i : ZMod n}
    (only : ∀ j, (G.comap link).Adj i j → j = i+1 ∨ i = j+1) :
    G.Adj s (link i) ∧ link (i-1) ≠ link (i+1) ∧
      G.commonNeighbors s (link i) = {link (i-1),link (i+1)} := by
  have rad (j : ZMod n) := (neighbors (link j)).2 ⟨j,rfl⟩
  have diff : i-1 ≠ i+1 := by
    intro eq
    have one : (-1 : ZMod n) = 1 := by linear_combination eq
    have zero : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -one
    have val := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at val
    contradiction
  refine ⟨rad _,link.injective.ne diff,?_⟩
  ext x
  constructor
  · rintro ⟨sx,wx⟩
    obtain ⟨j,rfl⟩ := (neighbors x).mp sx
    rcases only j wx with h|h
    · exact Or.inr (congrArg link h)
    · exact Or.inl (congrArg link (by rw [h]; abel))
  · rintro (rfl|rfl)
    · exact ⟨rad _,by simpa using (rim (i-1)).symm⟩
    · exact ⟨rad _,rim i⟩

end PlanarWL.Tutte.Fary.Wood
