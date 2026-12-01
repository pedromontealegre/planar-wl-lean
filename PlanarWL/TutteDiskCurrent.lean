import PlanarWL.TutteSignedCurrent
import PlanarWL.TutteEmbedding

/-! Ecuación adjunta de Dirichlet para el disco con su anillo. La suma
y el momento de una carga se recuperan de la corriente en los radios. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {n : ℕ} [NeZero n] {J : SimpleGraph X} {c : ZMod n ↪ X}

structure DiskNetwork (J : SimpleGraph X) (c : ZMod n ↪ X) (p : X → Plane) (q : ZMod n → Plane)
    extends GroundedNetwork J where
  port : X → ZMod n → ℝ
  port_pos : ∀ i, 0 < port (c i) i
  port_off : ∀ x i, x ≠ c i → port x i=0
  mass : ∀ x, (∑ y, weight x y)+(∑ i, port x i)=1
  mean : ∀ x, (∑ y, weight x y • p y)+(∑ i, port x i • q i)=p x

/-- Filas normalizadas de la red interior y de los radios de la copia exterior. -/
theorem exists_diskNetwork (size : 3 ≤ n) (rim : ∀ i, J.Adj (c i) (c (i+1))) (con : J.Preconnected)
    (p : X → Plane) (strict : StrictConvexRim (p ∘ c))
    (mean : ∀ x ∉ Set.range c, ∃ w : X → ℝ, (∀ y ∈ J.neighborFinset x, 0<w y) ∧
      ∑ y ∈ J.neighborFinset x, w y=1 ∧ ∑ y ∈ J.neighborFinset x, w y • p y=p x) :
    ∃ q, StrictConvexRim q ∧ Nonempty (DiskNetwork J c p q) := by
  classical
  let K := collarGraph J (polygonGraph n) c
  let P := collarPlacement p c
  let q (i : ZMod n) := P (.inr i)
  have rows (x : X) : ∃ w : X ⊕ ZMod n → ℝ, (∀ y, 0 ≤ w y) ∧
      (∀ y, 0 < w y ↔ K.Adj (.inl x) y) ∧ (∑ y, w y)=1 ∧ ∑ y, w y • P y=p x := by
    by_cases hx : x ∈ Set.range c
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨w,pos,mass,bal⟩ := (collar_rim_positive_equilibrium size J c rim p strict i).barycenter
        ⟨.inr i,rfl⟩
      let a := Sum.inl (c i) (β:=ZMod n)
      let v (y) := if K.Adj a y then w y else 0
      have hp {y} (e : K.Adj a y) : 0<w y := pos y ((K.mem_neighborFinset ..).2 e)
      refine ⟨v,fun y => ?_,fun y => ?_,?_,?_⟩
      · by_cases e : K.Adj a y
        · simpa only [v,if_pos e] using (hp e).le
        · simp [v,e]
      · change 0 < v y ↔ K.Adj a y
        by_cases e : K.Adj a y
        · simp [v,e,hp e]
        · simp [v,e]
      · change ∑ y ∈ K.neighborFinset a, w y=1 at mass
        simpa only [v,K.neighborFinset_eq_filter,Finset.sum_filter] using mass
      · change ∑ y ∈ K.neighborFinset a, w y • P y=p (c i) at bal
        simpa only [v,K.neighborFinset_eq_filter,Finset.sum_filter,ite_smul,zero_smul] using bal
    · obtain ⟨w,pos,mass,bal⟩ := mean x hx
      let v (y) := if J.Adj x y then w y else 0
      have hp {y} (e : J.Adj x y) : 0<w y := pos y ((J.mem_neighborFinset ..).2 e)
      refine ⟨Sum.elim v (fun _ => 0),?_,?_,?_,?_⟩
      · rintro (y|i)
        · change 0 ≤ v y
          by_cases e : J.Adj x y
          · simp [v,e,(hp e).le]
          · simp [v,e]
        · exact le_rfl
      · rintro (y|i)
        · change 0<v y ↔ J.Adj x y
          by_cases e : J.Adj x y <;> simp [v,e,hp]
        · change (0:ℝ)<0 ↔ x=c i
          exact iff_of_false (lt_irrefl _) (fun e => hx ⟨i,e.symm⟩)
      · simpa [Fintype.sum_sum_type,v,J.neighborFinset_eq_filter,Finset.sum_filter] using mass
      · simpa [Fintype.sum_sum_type,P,collarPlacement,v,J.neighborFinset_eq_filter,Finset.sum_filter,ite_smul] using bal
  choose w nn pos mass bal using rows
  let a (x y : X) := w x (.inl y)
  let b (x : X) (i : ZMod n) := w x (.inr i)
  have total (x) : (∑ y, a x y)+(∑ i, b x i)=1 := by simpa only [Fintype.sum_sum_type] using mass x
  have out (i) : 0<b (c i) i := (pos _ _).2 rfl
  have nonneg (x) : 0 ≤ ∑ i, b x i := Finset.sum_nonneg fun i _ => nn _ _
  have drains : 0 < ∑ i, b (c 0) i := Finset.sum_pos' (fun i _ => nn _ _) ⟨0,Finset.mem_univ _,out 0⟩
  refine ⟨q,strict.outer_copy_strict _,⟨⟨⟨a,fun x y => nn _ _,fun x y => pos _ _,
    fun x => by linarith only [total x,nonneg x],⟨c 0,by linarith only [total (c 0),drains]⟩,con⟩,
    b,out,?_,total,?_⟩⟩⟩
  · intro x i off
    exact le_antisymm (not_lt.mp (mt (pos x (.inr i)).1 off)) (nn _ _)
  · intro x
    simpa only [Fintype.sum_sum_type] using bal x

namespace DiskNetwork
variable {p : X → Plane} {q : ZMod n → Plane} (D : DiskNetwork J c p q)

def boundaryCurrent (f : X → ℝ) (i : ZMod n) := f (c i)*D.port (c i) i

theorem transfer {E : Type*} [AddCommGroup E] [Module ℝ E] (u : X → E) (v : ZMod n → E)
    (row : ∀ x, (∑ y, D.weight x y • u y)+(∑ i, D.port x i • v i)=u x)
    {s f : X → ℝ} (balance : D.Current s f) :
    ∑ i, D.boundaryCurrent f i • v i = ∑ x, s x • u x := by
  classical
  have diagonal (i : ZMod n) : ∑ x, (f x*D.port x i) • v i = D.boundaryCurrent f i • v i := by
    rw [Finset.sum_eq_single (c i)]
    · rfl
    · intro x _ ne; simp [D.port_off _ _ ne]
    · simp
  have double (x) : f x • (∑ y, D.weight x y • u y) = ∑ y, (f x*D.weight x y) • u y := by
    simp only [Finset.smul_sum,smul_smul]
  have out (x) : f x • (∑ i, D.port x i • v i) = ∑ i, (f x*D.port x i) • v i := by
    simp only [Finset.smul_sum,smul_smul]
  have self : ∑ x, f x • u x = (∑ y, ∑ x, (f x*D.weight x y) • u y) +
      ∑ i, D.boundaryCurrent f i • v i := calc
    _ = ∑ x, f x • ((∑ y, D.weight x y • u y)+(∑ i, D.port x i • v i)) :=
      Finset.sum_congr rfl fun x _ => congrArg (f x • ·) (row x).symm
    _ = _ := by simp only [smul_add,double,out,Finset.sum_add_distrib]; rw [Finset.sum_comm,
                  Finset.sum_comm (f:=fun x i => (f x*D.port x i) • v i)]; simp_rw [diagonal]
  have source (x) : s x = f x - ∑ y, f y*D.weight y x := by linarith only [balance x]
  simp_rw [source,sub_smul,Finset.sum_smul]
  rw [Finset.sum_sub_distrib,self]
  abel

theorem conserved {s f : X → ℝ} (bal : D.Current s f) :
    (∑ i, D.boundaryCurrent f i) = ∑ x, s x := by
  simpa using D.transfer (fun _ => (1:ℝ)) (fun _ => 1) (by simpa using D.mass) bal

theorem moment {s f : X → ℝ} (bal : D.Current s f) :
    ∑ i, D.boundaryCurrent f i • q i = ∑ x, s x • p x :=
  D.transfer p q D.mean bal

end DiskNetwork
end
end PlanarWL.Tutte
