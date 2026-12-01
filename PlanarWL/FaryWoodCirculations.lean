import PlanarWL.FaryWoodFaces

/-! La condición esférica se expresa en el grupo de cadenas orientadas:
toda circulación entera es el borde de una combinación de caras. La
contracción conserva esta propiedad, incluidos los dos pares de lados
que se identifican en los vecinos comunes. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
noncomputable section
variable {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph (X ⊕ Bool)}

structure Circulation [Fintype V] (G : SimpleGraph V) (f : V → V → ℤ) : Prop where
  skew : ∀ i j, f i j = -f j i
  supported : ∀ i j, ¬G.Adj i j → f i j=0
  closed : ∀ i, ∑ j, f i j=0

/-- La función sobre lados dirigidos toma el valor de la cara a su
izquierda. Sus diferencias dan los coeficientes de la circulación. -/
def Spherical [Fintype V] (T : TriangleFaces G) : Prop :=
  ∀ f : V → V → ℤ, Circulation G f → ∃ w : V → V → ℤ,
    (∀ i j k, T.Face i j k → w i j=w j k) ∧
    ∀ i j, G.Adj i j → w i j-w j i=f i j

private theorem lift_flow [Fintype X] (lr : H.Adj (.inr false) (.inr true))
    {f : Option X → Option X → ℤ} (flow : Circulation (contractGraph H) f) :
    ∃ g : X ⊕ Bool → X ⊕ Bool → ℤ, Circulation H g ∧
      (∀ i j, g (.inl i) (.inl j) = f (some i) (some j)) ∧
      ∀ i, g (.inr false) (.inl i)+g (.inr true) (.inl i)=f none (some i) := by
  classical
  let left (i : X) := if H.Adj (.inr false) (.inl i) then f none (some i) else 0
  let right (i : X) := f none (some i)-left i
  let spoke (b : Bool) := if b then right else left
  let total := ∑ i, left i
  let g : X ⊕ Bool → X ⊕ Bool → ℤ
    | .inl i,.inl j => f (some i) (some j)
    | .inr b,.inl j => spoke b j
    | .inl i,.inr b => -spoke b i
    | .inr false,.inr true => -total
    | .inr true,.inr false => total
    | .inr _,.inr _ => 0
  have split (i : X) : left i + right i = f none (some i) := by dsimp [right]; omega
  have miss (b : Bool) (i : X) (no : ¬H.Adj (.inr b) (.inl i)) : spoke b i=0 := by
    cases b
    · simp [spoke,left,no]
    · by_cases l : H.Adj (.inr false) (.inl i)
      · simp [spoke,right,left,l]
      · have zero := flow.supported none (some i) (by
          intro edge
          obtain ⟨b,e⟩ := center_edge edge
          cases b <;> first | exact l e | exact no e)
        simp [spoke,right,left,l,zero]
  have skew (i j) : g i j = -g j i := by
    rcases i with i|(_|_) <;> rcases j with j|(_|_) <;>
      first | exact flow.skew (some _) (some _) | rfl | simp only [g,neg_neg,neg_zero]
  have supp (i j) (no : ¬H.Adj i j) : g i j=0 := by
    rcases i with i|b <;> rcases j with j|d
    · exact flow.supported _ _ (fun h => no (ordinary_edge h))
    · exact neg_eq_zero.mpr (miss d i (fun h => no h.symm))
    · cases b <;> exact miss _ _ no
    · cases b <;> cases d <;> first | rfl | exact False.elim (no lr) | exact False.elim (no lr.symm)
  have balances (i) : ∑ j, g i j=0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    rcases i with i|(_|_)
    · have old := flow.closed (some i)
      rw [Fintype.sum_option,flow.skew (some i) none] at old
      change (∑ j, f (some i) (some j)) + (-right i + -left i) = 0
      linarith [split i]
    · change total+( -total+0)=0; ring
    · have old := flow.closed none
      rw [Fintype.sum_option,flow.supported none none (fun e => e.ne rfl),zero_add] at old
      change (∑ i, (f none (some i)-left i))+(0+total)=0
      rw [Finset.sum_sub_distrib,old]; change (0-total)+(0+total)=0; ring
  exact ⟨g,⟨skew,supp,balances⟩,fun _ _ => rfl,split⟩

private theorem same_lift (T : TriangleFaces H) {a b c i j k : X ⊕ Bool} (f : T.Face a b c) (g : T.Face i j k)
    (ab : collapse a ≠ collapse b) (bc : collapse b ≠ collapse c) (ca : collapse c ≠ collapse a)
    (ai : collapse a=collapse i) (bj : collapse b=collapse j) (ck : collapse c=collapse k) :
    a=i ∧ b=j ∧ c=k := by
  have ord {x y : X ⊕ Bool} (ne : collapse x ≠ none) (eq : collapse x=collapse y) : x=y := by
    rcases x with x|x <;> rcases y with y|y <;> simp_all [collapse]
  by_cases ax : collapse a=none
  · have be := ord (ax ▸ ab.symm) bj
    have ce := ord (ax ▸ ca) ck
    subst j; subst k; exact ⟨T.unique (T.cycle f) (T.cycle g),rfl,rfl⟩
  have ae := ord ax ai
  subst i
  by_cases bx : collapse b=none
  · have ce := ord (bx ▸ bc.symm) ck
    subst k; exact ⟨rfl,T.unique (T.cycle (T.cycle f)) (T.cycle (T.cycle g)),rfl⟩
  have be := ord bx bj
  subst j; exact ⟨rfl,rfl,T.unique f g⟩

private theorem projected_values (T : TriangleFaces H) {u v : X} (h : T.LinkCondition u v)
    (w : X ⊕ Bool → X ⊕ Bool → ℤ) :
    ∃ q : Option X → Option X → ℤ, ∀ a b c, T.Face a b c →
      collapse a ≠ collapse b → collapse b ≠ collapse c → collapse c ≠ collapse a →
      q (collapse a) (collapse b)=w a b := by
  classical
  let P (i j : Option X) (r : (X ⊕ Bool) × (X ⊕ Bool) × (X ⊕ Bool)) :=
    T.Face r.1 r.2.1 r.2.2 ∧ collapse r.1=i ∧ collapse r.2.1=j ∧
      i≠j ∧ j≠collapse r.2.2 ∧ collapse r.2.2≠i
  let q (i j : Option X) := if ex : ∃ r, P i j r then w ex.choose.1 ex.choose.2.1 else 0
  refine ⟨q,?_⟩
  intro a b c f ab bc ca
  have ex : ∃ r, P (collapse a) (collapse b) r := ⟨(a,b,c),f,rfl,rfl,ab,bc,ca⟩
  obtain ⟨g,ha,hb,_,hk,kh⟩ := ex.choose_spec
  have eq : collapse c=collapse ex.choose.2.2 := (T.contract h).unique
    (show T.Projected _ _ _ from ⟨ab,bc,ca,_,_,_,f,rfl,rfl,rfl⟩)
    (show T.Projected _ _ _ from ⟨ab,hk,kh,_,_,_,g,ha,hb,rfl⟩)
  obtain ⟨a',b',_⟩ := same_lift T f g ab bc ca ha.symm hb.symm eq
  calc
    q (collapse a) (collapse b) = w ex.choose.1 ex.choose.2.1 := dif_pos ex
    _ = w a b := congrArg₂ w a'.symm b'.symm

/-- La condición esférica pasa al mapa contraído. El flujo se divide
en los dos centros. En una arista común, la contribución de la cara
que desaparece se cancela entre sus dos lados. -/
theorem contract_spherical [Fintype X] (T : TriangleFaces H) {u v : X} (h : T.LinkCondition u v)
    (sp : T.Spherical) : (T.contract h).Spherical := by
  intro f flow
  obtain ⟨g,circ,body,sum⟩ := lift_flow (T.side h.left) flow
  obtain ⟨w,around,jump⟩ := sp g circ
  obtain ⟨q,readFace⟩ := projected_values T h w
  refine ⟨q,?_,?_⟩
  · rintro a b c ⟨ab,bc,ca,i,j,k,face,rfl,rfl,rfl⟩
    rw [readFace _ _ _ face ab bc ca,readFace _ _ _ (T.cycle face) bc ca ab,around _ _ _ face]
  have read {i j : X ⊕ Bool} (edge : H.Adj i j) (ij : collapse i≠collapse j)
      (keep : ∀ k, T.Face i j k → collapse j≠collapse k ∧ collapse k≠collapse i) :
      q (collapse i) (collapse j)=w i j := by
    obtain ⟨k,t,_⟩ := T.incident edge
    exact readFace i j k t ij (keep k t).1 (keep k t).2
  have ord {i : X} {j : X ⊕ Bool} (ne : Sum.inl i≠j) : some i ≠ collapse j := by
    exact fun eq => ne (ordinary_lift eq.symm).symm
  have single (b : Bool) (i : X) (e : H.Adj (.inr b) (.inl i))
      (out : ¬T.Face (.inr b) (.inl i) (.inr (!b))) : q none (some i)=w (.inr b) (.inl i) := by
    apply read e (by simp [collapse]); intro k face
    refine ⟨ord (T.distinct face).2.1,?_⟩
    obtain ⟨j,rfl⟩ := third_off_center T face out
    exact Option.some_ne_none j
  have single' (b : Bool) (i : X) (e : H.Adj (.inr b) (.inl i))
      (out : ¬T.Face (.inl i) (.inr b) (.inr (!b))) : q (some i) none=w (.inl i) (.inr b) := by
    apply read e.symm (by simp [collapse]); intro k face
    refine ⟨?_,(ord (T.distinct face).2.2.symm).symm⟩
    obtain ⟨j,rfl⟩ := third_off_center T.reverse face out
    exact (Option.some_ne_none j).symm
  have paired (b : Bool) (i : X) (face : T.Face (.inr b) (.inr (!b)) (.inl i))
      (no : ¬T.Face (.inr (!b)) (.inr b) (.inl i)) : q none (some i)-q (some i) none=f none (some i) := by
    have l := (T.side (T.cycle (T.cycle face))).symm
    have r := T.side (T.cycle face)
    rw [single b i l (fun t => no (T.cycle (T.cycle t)))]
    have erased : ¬T.Face (.inl i) (.inr (!b)) (.inr (!(!b))) := by
      simpa using (show ¬T.Face (.inl i) (.inr (!b)) (.inr b) from fun t => no (T.cycle t))
    rw [single' (!b) i r erased,←sum i]
    have middle := around _ _ _ (T.cycle face)
    have jl := jump _ _ l
    have jr := jump _ _ r
    cases b <;> simp only [Bool.not_false,Bool.not_true] at middle jl jr ⊢ <;> omega
  have ctr (i : X) (e : (contractGraph H).Adj none (some i)) :
      q none (some i)-q (some i) none=f none (some i) := by
    by_cases iu : i=u
    · subst i; exact paired false u h.left (fun t => h.distinct (Sum.inl.inj (T.unique t h.right)))
    by_cases iv : i=v
    · subst i; exact paired true v h.right (fun t => h.distinct (Sum.inl.inj (T.unique h.left t)))
    obtain ⟨b,one⟩ := center_edge e
    have none' : ¬H.Adj (.inr (!b)) (.inl i) := by
      intro both
      have which : i=u ∨ i=v := by cases b <;> first | exact h.common _ one both | exact h.common _ both one
      exact which.elim iu iv
    rw [single b i one (fun t => none' (T.side (T.cycle t)).symm),
      single' b i one (fun t => none' (T.side (T.cycle (T.cycle t)))),jump _ _ one,←sum i]
    have zero := circ.supported _ _ none'
    cases b <;> simp only [Bool.not_false,Bool.not_true] at zero ⊢ <;> omega
  intro i j e
  rcases i with _|i <;> rcases j with _|j
  · exact False.elim (e.ne rfl)
  · exact ctr j e
  · have h' := ctr i e.symm
    rw [flow.skew (some i) none]; omega
  · have old := ordinary_edge e
    have value {a b : X} (ab : H.Adj (.inl a) (.inl b)) : q (some a) (some b)=w (.inl a) (.inl b) :=
      read ab (by simpa [collapse] using ab.ne) (fun _ t => ⟨ord (T.distinct t).2.1,(ord (T.distinct t).2.2.symm).symm⟩)
    rw [value old,value old.symm,jump _ _ old,body]

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
