import PlanarWL.CycleFamily
import PlanarWL.TwoExceptions
import PlanarWL.Components

/-! Levantamiento en dos alturas para dos componentes que comparten
toda la frontera de un ciclo único. El candidato no necesita dibujo. -/

namespace PlanarWL
open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V}

def planarDot (p q : ℝ × ℝ) : ℝ := p.1*q.1 + p.2*q.2

/-- Un Gram horizontal observable y un dibujo inyectivo en cada una de
dos componentes dan el caso de raíz especular o el caso plano con dos polos.
La numeración de las dos componentes puede intercambiarse por 2-WL. -/
theorem gram_of_two_components (F : Set V) (mark : StableColor → Prop) (markedF : F = markedSet G mark) (p : V → ℝ × ℝ)
    (horizontal : Agrees G G (fun i j => planarDot (p i) (p j)) (fun i j => planarDot (p i) (p j)))
    (pins : Set.InjOn p F)
    (a b : {x // x ∉ F})
    (exhaust : ∀ x : {v // v ∉ F}, (G.graph.induce Fᶜ).Reachable a x ∨ (G.graph.induce Fᶜ).Reachable b x)
    (inside : ∀ x y : {v // v ∉ F}, (G.graph.induce Fᶜ).Reachable x y →
      p x = p y → x = y) : HasMirrorRoot G ∨ HasPlaneAfterTwo G := by
  classical
  subst F
  let F := markedSet G mark
  let K := G.graph.induce Fᶜ
  let side (x : {v // v ∉ F}) := K.Reachable a x
  have path (x y : {v // v ∉ F}) : K.Reachable x y ↔ (side x ↔ side y) := by
    constructor
    · intro walk
      exact ⟨fun s => s.trans walk,fun s => s.trans walk.symm⟩
    · intro same
      by_cases sx : side x
      · exact sx.symm.trans (same.mp sx)
      · exact ((exhaust x).resolve_left sx).symm.trans ((exhaust y).resolve_left (fun s => sx (same.mpr s)))
  let height (x : V) : ℝ := if hx : x ∈ F then 0 else if side ⟨x,hx⟩ then 1 else -1
  have zero (x) (hx : x ∈ F) : height x = 0 := by simp only [height,dif_pos hx]
  have onSide (x : {v // v ∉ F}) : height x = if side x then 1 else -1 := by
    simp only [height,dif_neg x.property]
  have nonzero (x : {v // v ∉ F}) : height x ≠ 0 := by
    rw [onSide]
    split <;> norm_num
  let signOf (t : Prop) : ℝ := if t then 1 else -1
  have product (x y : {v // v ∉ F}) : height x * height y = signOf (K.Reachable x y) := by
    rw [onSide,onSide,propext (path x y)]
    by_cases sx : side x <;> by_cases sy : side y <;> simp [signOf,sx,sy]
  have marked (u v : V) (h : profile G u u = profile G v v) : u ∈ F ↔ v ∈ F := Iff.of_eq (congrArg mark h)
  have vertical : Agrees G G (fun x y => height x * height y) (fun x y => height x * height y) := by
    intro x y u v h
    change height x * height y = height u * height v
    have sameX := marked x u (profile_right_endpoint (profile_reverse h))
    have sameY := marked y v (profile_right_endpoint h)
    by_cases hx : x ∈ F
    · rw [zero x hx,zero u (sameX.mp hx),zero_mul,zero_mul]
    by_cases hy : y ∈ F
    · rw [zero y hy,zero v (sameY.mp hy),mul_zero,mul_zero]
    let x' : {i // i ∉ F} := ⟨x,hx⟩
    let y' : {i // i ∉ F} := ⟨y,hy⟩
    let u' : {i // i ∉ F} := ⟨u,sameX.not.mp hx⟩
    let v' : {i // i ∉ F} := ⟨v,sameY.not.mp hy⟩
    have reg (i j : V) (eq : profile G i i = profile G j j) : i ∈ Fᶜ ↔ j ∈ Fᶜ := (marked i j eq).not
    have walks : K.Reachable x' y' ↔ K.Reachable u' v' :=
      reachable_induce_marked (x := x') (y := y') (u := u') (v := v') reg h
    exact (product x' y').trans ((congrArg signOf (propext walks)).trans (product u' v').symm)
  let q (x : V) : Point3 := ((p x).1,(p x).2,height x)
  have inj : Function.Injective q := by
    intro x y same
    have pos : p x = p y := Prod.ext (congrArg (fun t : Point3 => t.1) same)
      (congrArg (fun t : Point3 => t.2.1) same)
    have h : height x = height y := congrArg (fun t : Point3 => t.2.2) same
    by_cases hx : x ∈ F
    · by_cases hy : y ∈ F
      · exact pins hx hy pos
      · exact (nonzero ⟨y,hy⟩ (h.symm.trans (zero x hx))).elim
    by_cases hy : y ∈ F
    · exact (nonzero ⟨x,hx⟩ (h.trans (zero y hy))).elim
    let i : {v // v ∉ F} := ⟨x,hx⟩
    let j : {v // v ∉ F} := ⟨y,hy⟩
    apply congrArg Subtype.val (inside i j _ pos)
    apply (path i j).mpr
    have signs := (onSide i).symm.trans (h.trans (onSide j))
    by_cases sx : side i <;> by_cases sy : side j
    · exact iff_of_true sx sy
    · norm_num [sx,sy] at signs
    · norm_num [sx,sy] at signs
    · exact iff_of_false sx sy
  have total : Agrees G G (fun x y => dot3 (q x) (q y)) (fun x y => dot3 (q x) (q y)) := by
    intro x y u v h
    exact congrArg₂ (· + ·) (horizontal h) (vertical h)
  by_cases generic : ∃ x : {v // v ∉ F}, (p x).1 ≠ 0 ∨ (p x).2 ≠ 0
  · obtain ⟨x,projected⟩ := generic
    exact Or.inl (mirror_root_of_layers q inj total vertical x (nonzero x) projected)
  · right
    have center (x : {v // v ∉ F}) : p x = 0 := Prod.ext
      (not_not.mp fun h => generic ⟨x,Or.inl h⟩) (not_not.mp fun h => generic ⟨x,Or.inr h⟩)
    have agree (x y : {v // v ∉ F}) (same : side x ↔ side y) : x.val = y.val :=
      congrArg Subtype.val (inside x y ((path x y).mpr same) ((center x).trans (center y).symm))
    have small : OmitsAtMostTwo F := by
      intro x y z hx hy hz
      let i : {v // v ∉ F} := ⟨x,hx⟩
      let j : {v // v ∉ F} := ⟨y,hy⟩
      let k : {v // v ∉ F} := ⟨z,hz⟩
      by_cases ij : side i ↔ side j
      · exact Or.inl (agree i j ij)
      by_cases ik : side i ↔ side k
      · exact Or.inr (Or.inl (agree i k ik))
      exact Or.inr (Or.inr (agree j k (by tauto)))
    let flat (x : F) := ![(p x).1,(p x).2]
    refine ⟨mark,small,flat,?_,?_⟩
    · intro x y eq
      apply Subtype.ext
      exact pins x.property y.property (Prod.ext (congrFun eq 0) (congrFun eq 1))
    · intro x y u v h
      simpa [flat,gram,Fin.sum_univ_two,planarDot] using horizontal h

end PlanarWL
