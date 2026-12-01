import PlanarWL.FaryWoodFaceChains

/-! Selección del disco mediante los dos valores del potencial del ciclo. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype V] {H : SimpleGraph V} {J : SimpleGraph X} {n : ℕ} [NeZero n]

private theorem side_pair_at (g : V → V → ℤ) (a b : V) :
    (∑ x, ∑ y, g x y*sideCoeff x y a b)=g a b-g b a := by
  simp only [sideCoeff,eq_comm (a:=a),eq_comm (a:=b),mul_sub,mul_ite,mul_one,mul_zero,ite_and,
    Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const_zero,Finset.sum_ite_eq]

omit [Fintype V] in
/-- Si el potencial cambia en un lado del borde, al menos una de sus
dos caras tiene valor distinto del de la región prescrita. -/
theorem selected_rim_face (T : TriangleFaces H) {c : ZMod n ↪ V} (P : RimPotential T c)
    (size : 3≤n) (rim : ∀ i, H.Adj (c i) (c (i+1))) (hole : ℤ) (i : ZMod n) :
    ∃ t : Triple V, onMap T t ∧ P.w t.1 t.2.1≠hole ∧ corner t (c i) ∧ corner t (c (i+1)) := by
  have jump := P.jump (c i) (c (i+1))
  rw [rim_chain_on size] at jump
  by_cases eq : P.w (c i) (c (i+1))=hole
  · obtain ⟨k,f,_⟩ := T.incident (rim i).symm
    have ne : P.w (c (i+1)) (c i)≠hole := by omega
    exact ⟨(c (i+1),c i,k),f,ne,Or.inr (Or.inl rfl),Or.inl rfl⟩
  · obtain ⟨k,f,_⟩ := T.incident (rim i)
    exact ⟨(_,_,k),f,eq,Or.inl rfl,Or.inr (Or.inl rfl)⟩

/-- Las caras con valor distinto al hueco forman una cadena cuyo borde
es el ciclo prescrito, contado tres veces con signo. -/
theorem disk_of_two_values (T : TriangleFaces H) (inc : X ↪ V) (c : ZMod n ↪ X)
    (P : RimPotential T (c.trans inc)) (size : 3≤n) (rim : ∀ i, H.Adj (inc (c i)) (inc (c (i+1))))
    (hole other : ℤ) (values : ∀ i j, H.Adj i j → P.w i j=hole ∨ P.w i j=other)
    (vertices : ∀ x, ∃ t : Triple V, onMap T t ∧ P.w t.1 t.2.1≠hole ∧ corner t (inc x))
    (edges : ∀ x y, J.Adj x y → ∃ t : Triple V, onMap T t ∧ P.w t.1 t.2.1≠hole ∧ corner t (inc x) ∧ corner t (inc y)) :
    ∃ r s, H.Adj r s ∧ Nonempty (DiskFaces T J inc c r s) := by
  let d := other-hole
  let u := c.trans inc
  have jump : P.w (u 0) (u (0+1))-P.w (u (0+1)) (u 0)=1 := (P.jump ..).trans (rim_chain_on size 0)
  have one := values _ _ (rim 0)
  have two := values _ _ (rim 0).symm
  change P.w (u 0) (u (0+1))=hole ∨ P.w (u 0) (u (0+1))=other at one
  change P.w (u (0+1)) (u 0)=hole ∨ P.w (u (0+1)) (u 0)=other at two
  have unit : d=1 ∨ d= -1 := by dsimp [d]; rcases one with h|h <;> rcases two with g|g <;> omega
  have diff : hole≠other := by dsimp [d] at unit; omega
  obtain ⟨r,s,rs,omitFace⟩ : ∃ r s, H.Adj r s ∧ P.w s r=hole := by
    rcases one with a|a
    · exact ⟨_,_,(rim 0).symm,a⟩
    rcases two with b|b
    · exact ⟨_,_,rim 0,b⟩
    · omega
  let tiles := Finset.univ.filter (fun t : Triple V => onMap T t ∧ P.w t.1 t.2.1≠hole)
  have member (t : Triple V) : t∈tiles ↔ onMap T t ∧ P.w t.1 t.2.1≠hole := by simp [tiles]
  refine ⟨r,s,rs,⟨⟨tiles,fun t ht => ((member t).mp ht).1,?_,?_,?_,3*d,by omega,?_⟩⟩⟩
  · rintro ⟨x,y,z⟩ ht outside
    obtain ⟨f,avoid⟩ := (member _).mp ht
    have one := P.cycle _ _ _ f
    have two := P.cycle _ _ _ (T.cycle f)
    apply avoid
    rcases outside with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact omitFace
    · exact one.trans omitFace
    · exact one.trans (two.trans omitFace)
  · intro x
    obtain ⟨t,f,k,h⟩ := vertices x
    exact ⟨t,(member t).mpr ⟨f,k⟩,h⟩
  · intro x y xy
    obtain ⟨t,f,k,l,h⟩ := edges _ _ xy
    exact ⟨t,(member t).mpr ⟨f,k⟩,l,h⟩
  · intro x y
    let w (i j : V) : ℤ := if H.Adj i j ∧ P.w i j≠hole then 1 else 0
    let g (i j : V) := sideCoeff i j x y
    have around (i j k : V) (f : T.Face i j k) : w i j=w j k := by
      simp [w,T.side f,T.side (T.cycle f),P.cycle _ _ _ f]
    have off (i j : V) (no : ¬H.Adj i j) : w i j=0 := by simp [w,no]
    have pairing := weighted_perimeters T w g around off
    have term (t : Triple V) : (if onMap T t then w t.1 t.2.1*perimeter g t else 0)=
        if t∈tiles then perimeter g t else 0 := by
      by_cases f : onMap T t
      · by_cases eq : P.w t.1 t.2.1=hole <;> simp [member,w,f,T.side f,eq]
      · simp [f,member]
    have mask : w x y-w y x=d*rimChain u x y := by
      rw [←P.jump]
      by_cases edge : H.Adj x y
      · rcases values x y edge with h|h <;> rcases values y x edge.symm with k|k <;>
          simp only [w,edge,edge.symm,true_and,h,k,ne_eq,not_true_eq_false,if_false,diff.symm,not_false_eq_true,if_true] <;>
          rcases unit with unit|unit <;> dsimp [d] at * <;> nlinarith
      · have back : ¬H.Adj y x := fun e => edge e.symm
        simp [w,edge,back,P.off _ _ edge,P.off _ _ back]
    rw [Finset.sum_congr rfl (fun t _ => term t),←Finset.sum_filter,
      show Finset.univ.filter (fun t => t∈tiles)=tiles by ext; simp,
      show (∑ i, ∑ j, w i j*g i j)=w x y-w y x from side_pair_at w x y,mask] at pairing
    change (∑ t ∈ tiles, perimeter g t)=3*d*rimChain u x y
    rw [pairing]; ring

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
