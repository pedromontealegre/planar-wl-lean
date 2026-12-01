import PlanarWL.FaryWoodDisk

/-! Emparejamiento de cadenas de caras con funciones antisimétricas en
los lados. Cada triángulo aparece en sus tres rotaciones cíclicas. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} [NeZero n]

def rimChain (c : ZMod n → V) (x y : V) : ℤ := ∑ i, sideCoeff (c i) (c (i+1)) x y

theorem rim_circulation (c : ZMod n → V) (rim : ∀ i, G.Adj (c i) (c (i+1))) : Circulation G (rimChain c) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp only [rimChain,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _; unfold sideCoeff; simp only [and_comm (a:=j=c t),and_comm (a:=j=c (t+1))]; ring
  · intro x y off
    have miss (a b : V) (edge : G.Adj a b) : ¬(x=a ∧ y=b) := fun ⟨hx,hy⟩ => off (hx ▸ hy ▸ edge)
    simp [rimChain,sideCoeff,fun i => miss _ _ (rim i),fun i => miss _ _ (rim i).symm]
  · intro x
    unfold rimChain
    rw [Finset.sum_comm]
    have row (a b : V) : (∑ y : V, sideCoeff a b x y) =
        (if x=a then 1 else 0)-(if x=b then 1 else 0) := by
      simp [sideCoeff,ite_and,Finset.sum_sub_distrib,Finset.sum_ite_irrel]
    simp only [row,Finset.sum_sub_distrib,sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (1:ZMod n)).symm _ _ (fun _ => by simp)

omit [Fintype V] in
theorem rim_chain_on {c : ZMod n ↪ V} (size : 3≤n) (i : ZMod n) : rimChain c (c i) (c (i+1))=1 := by
  have two : (2 : ZMod n)≠0 := by
    intro eq
    have val := congrArg ZMod.val eq
    rw [ZMod.val_ofNat,ZMod.val_zero,Nat.mod_eq_of_lt (by omega : 2<n)] at val
    contradiction
  have no (j : ZMod n) : ¬(i=j+1 ∧ i+1=j) := by
    rintro ⟨e,h⟩
    apply two
    have zero : i+(2:ZMod n)=i+0 := by linear_combination h-e
    exact add_left_cancel zero
  simp [rimChain,sideCoeff,c.injective.eq_iff,no]

/-- Potencial dual cuya diferencia es exactamente el ciclo marcado. -/
structure RimPotential (T : TriangleFaces G) (c : ZMod n ↪ V) where
  w : V → V → ℤ
  cycle : ∀ i j k, T.Face i j k → w i j=w j k
  off : ∀ i j, ¬G.Adj i j → w i j=0
  jump : ∀ i j, w i j-w j i=rimChain c i j

def rimPotential (T : TriangleFaces G) (sphere : T.Spherical) (c : ZMod n ↪ V)
    (rim : ∀ i, G.Adj (c i) (c (i+1))) : RimPotential T c := by
  let flow := rim_circulation c rim
  let w := (sphere _ flow).choose
  have valid := (sphere _ flow).choose_spec
  let u (i j : V) := if G.Adj i j then w i j else 0
  refine ⟨u,fun i j k f => by simp [u,T.side f,T.side (T.cycle f),show w i j=w j k from valid.1 i j k f],
    fun i j no => by simp [u,no],?_⟩
  intro i j
  by_cases e : G.Adj i j
  · simpa only [u,if_pos e,if_pos e.symm] using valid.2 i j e
  · have rev : ¬G.Adj j i := fun t => e t.symm
    simp [u,e,rev,flow.supported i j e]

/-- Suma ponderada sobre las ternas faciales, expresada en los dardos. -/
theorem weighted_perimeters (T : TriangleFaces G) (w g : V → V → ℤ)
    (cycle : ∀ i j k, T.Face i j k → w i j=w j k) (off : ∀ i j, ¬G.Adj i j → w i j=0) :
    (∑ t : Triple V, if onMap T t then w t.1 t.2.1*perimeter g t else 0) =
      3*∑ i, ∑ j, w i j*g i j := by
  let h (t : Triple V) := if onMap T t then w t.1 t.2.1*g t.1 t.2.1 else 0
  have parts (t : Triple V) : (if onMap T t then w t.1 t.2.1*perimeter g t else 0) =
      h t+h (rot t)+h (rot (rot t)) := by
    rcases t with ⟨i,j,k⟩
    by_cases f : T.Face i j k
    · have a := cycle _ _ _ f
      have b := cycle _ _ _ (T.cycle f)
      simp only [h,onMap,rot,Equiv.coe_fn_mk,perimeter,if_pos f,if_pos (T.cycle f),
        if_pos (T.cycle (T.cycle f)),←b,←a]; ring
    · have a : ¬T.Face j k i := fun d => f (T.cycle (T.cycle d))
      have b : ¬T.Face k i j := fun d => f (T.cycle d)
      simp [h,onMap,rot,f,a,b]
  have first (i j : V) : (∑ k, h (i,j,k))=w i j*g i j := by
    by_cases edge : G.Adj i j
    · obtain ⟨k,f,unique⟩ := T.incident edge
      have iff (z) : T.Face i j z ↔ z=k := ⟨unique _,fun e => e ▸ f⟩
      simp [h,onMap,iff]
    · have no (k : V) : ¬T.Face i j k := fun f => edge (T.side f)
      simp [h,onMap,no,off i j edge]
  have total : ∑ t, h t=∑ i, ∑ j, w i j*g i j := by simp only [Fintype.sum_prod_type,first]
  have shift (v : Triple V → ℤ) : (∑ t, v (rot t))=∑ t, v t := Fintype.sum_equiv rot _ _ (fun _ => rfl)
  simp only [parts,Finset.sum_add_distrib,shift (fun t => h (rot t)),shift h,total]; ring

private theorem pair_side (g : V → V → ℤ) (skew : ∀ i j, g i j= -g j i) (a b : V) :
    (∑ x, ∑ y, sideCoeff a b x y*g x y)=2*g a b := by
  simp only [sideCoeff,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,ite_and]
  simp only [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const_zero]
  rw [skew b a]; ring

theorem rim_pairing {T : TriangleFaces G} {c : ZMod n ↪ V} (P : RimPotential T c)
    (g : V → V → ℤ) (skew : ∀ i j, g i j= -g j i) :
    (∑ t : Triple V, if onMap T t then P.w t.1 t.2.1*perimeter g t else 0)=3*∑ i, g (c i) (c (i+1)) := by
  rw [weighted_perimeters T P.w g P.cycle P.off]
  congr 1
  have back : (∑ x, ∑ y, P.w y x*g x y) = -(∑ x, ∑ y, P.w x y*g x y) := by
    rw [Finset.sum_comm]; simp only [show ∀ x y, P.w x y*g y x= -(P.w x y*g x y) from
      fun x y => by rw [skew y x,mul_neg],Finset.sum_neg_distrib]
  have pair := pair_finset g Finset.univ (fun i : ZMod n => sideCoeff (c i) (c (i+1)))
  change (∑ x, ∑ y, rimChain c x y*g x y)=_ at pair
  simp only [←P.jump,sub_mul,Finset.sum_sub_distrib,back,sub_neg_eq_add,fun i => pair_side g skew (c i) (c (i+1)),
    ←Finset.mul_sum] at pair
  omega

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
