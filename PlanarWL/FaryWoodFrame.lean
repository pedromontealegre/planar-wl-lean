import PlanarWL.FaryWoodPosition
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Un triángulo exterior para la ampliación de Wood. Los tres vértices
nuevos se escogen en abiertos que preservan la inclusión estricta del
dibujo original y evitan todas las colinealidades. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology Classical
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} [Fintype V]

private def addPoint (p : V → Plane) (z : Plane) : Option V → Plane
  | none => z
  | some i => p i

omit [Fintype V] in
private theorem add_generic {p : V → Plane} (inj : Function.Injective p) (gp : GeneralPosition p) {z : Plane}
    (h : TriangleFaces.Generic p z) : Function.Injective (addPoint p z) ∧ GeneralPosition (addPoint p z) := by
  have ne (i : V) : p i ≠ z := fun eq => h.1 i (congrArg Prod.snd eq)
  refine ⟨?_,?_⟩
  · rintro (_|i) (_|j) eq
    · rfl
    · exact False.elim (ne _ eq.symm)
    · exact False.elim (ne _ eq)
    · exact congrArg some (inj eq)
  · rintro (_|i) (_|j) (_|k) ab ac bc <;> try contradiction
    · rw [orient_cycle]; exact h.2 j k (fun e => bc (congrArg some e))
    · rw [←orient_cycle]; exact h.2 k i (fun e => ac (congrArg some e.symm))
    · exact h.2 i j (fun e => ab (congrArg some e))
    · exact gp _ _ _ (fun e => ab (congrArg some e)) (fun e => ac (congrArg some e)) (fun e => bc (congrArg some e))

private def framePoint (A B C : Plane) : Fin 3 → Plane := ![A,B,C]

private theorem enclosing {p : V → Plane} (inj : Function.Injective p) (gp : GeneralPosition p) :
    ∃ f : Fin 3 → Plane, GeneralPosition (Sum.elim p f) ∧
      (∀ i j, i≠j → f i≠f j) ∧ (∀ i j, p i≠f j) ∧ ∀ i, Inside (f 0) (f 1) (f 2) (p i) := by
  obtain ⟨m,hm⟩ := (finite_range (fun i => |(p i).1|+|(p i).2|)).bddAbove
  let k := max m 0 + 1
  let A : Plane := (-k,-k)
  let B : Plane := (3*k,-k)
  let C : Plane := (-k,3*k)
  have pos : 0<k := by dsimp [k]; linarith [le_max_right m 0]
  let P (a b c : Plane) := 0<orient a b c ∧ ∀ i, Inside a b c (p i)
  have seed : P A B C := by
    have areas : orient A B C=(4*k)*(4*k) := by dsimp [orient,A,B,C]; ring
    refine ⟨areas ▸ by positivity,?_⟩
    intro i
    have h : |(p i).1|+|(p i).2|<k := (hm (mem_range_self i)).trans_lt (by dsimp [k]; linarith [le_max_left m 0])
    have hx : 0<(p i).1+k := by linarith [neg_abs_le (p i).1,abs_nonneg (p i).2]
    have hy : 0<(p i).2+k := by linarith [neg_abs_le (p i).2,abs_nonneg (p i).1]
    have hd : 0<2*k-((p i).1+(p i).2) := by linarith [le_abs_self (p i).1,le_abs_self (p i).2]
    unfold Inside orient; dsimp [A,B,C]
    constructor
    · nlinarith only [mul_pos pos hy]
    constructor
    · nlinarith only [mul_pos pos hd]
    · nlinarith only [mul_pos pos hx]
  let S : Set (Plane × Plane × Plane) := {t | P t.1 t.2.1 t.2.2}
  have op : IsOpen S := by
    have ct (f g h : (Plane × Plane × Plane) → Plane) (a : Continuous f) (b : Continuous g) (c : Continuous h) :
        IsOpen {x | 0<orient (f x) (g x) (h x)} := by apply isOpen_lt continuous_const; unfold orient; fun_prop
    let a := (Prod.fst : Plane × Plane × Plane → Plane)
    let b := fun t : Plane × Plane × Plane => t.2.1
    let c := fun t : Plane × Plane × Plane => t.2.2
    have right : IsOpen (⋂ i : V, {t | Inside (a t) (b t) (c t) (p i)}) := by
      apply isOpen_iInter_of_finite
      intro i
      exact (ct a b (fun _ => p i) continuous_fst (continuous_fst.comp continuous_snd) continuous_const).inter
        ((ct b c (fun _ => p i) (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) continuous_const).inter
          (ct c a (fun _ => p i) (continuous_snd.comp continuous_snd) continuous_fst continuous_const))
    have eq : S={t | 0<orient (a t) (b t) (c t)} ∩ ⋂ i : V, {t | Inside (a t) (b t) (c t) (p i)} := by
      ext t; simp [S,P,a,b,c]
    rw [eq]; exact (ct a b c continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter right
  obtain ⟨L,l,M,m',box⟩ := mem_nhds_prod_iff.mp (op.mem_nhds (show (A,B,C)∈S from seed))
  obtain ⟨N,n,O,o,box'⟩ := mem_nhds_prod_iff.mp m'
  obtain ⟨a,ha,ga⟩ := TriangleFaces.exists_generic_near inj l
  obtain ⟨ia,pa⟩ := add_generic inj gp ga
  obtain ⟨b,hb,gb⟩ := TriangleFaces.exists_generic_near ia n
  obtain ⟨ib,pb⟩ := add_generic ia pa gb
  obtain ⟨c,hc,gc⟩ := TriangleFaces.exists_generic_near ib o
  obtain ⟨ic,pc⟩ := add_generic ib pb gc
  let Q := addPoint (addPoint (addPoint p a) b) c
  let e : V ⊕ Fin 3 → Option (Option (Option V)) := Sum.elim (fun i => some (some (some i))) ![some (some none),some none,none]
  have eq (i) : Q (e i)=Sum.elim p (framePoint a b c) i := by rcases i with i|i; rfl; fin_cases i <;> rfl
  have ei : Function.Injective e := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Option.some.inj (Option.some.inj (Option.some.inj h)))
    · fin_cases j <;> cases h
    · fin_cases i <;> cases h
    · fin_cases i <;> fin_cases j <;> first | rfl | cases h
  have all : Function.Injective (Sum.elim p (framePoint a b c)) := fun i j h =>
    ei (ic ((eq i).trans (h.trans (eq j).symm)))
  refine ⟨framePoint a b c,?_,fun i j h => all.ne (fun e => h (Sum.inr.inj e)),fun _ _ => all.ne Sum.inl_ne_inr,?_⟩
  · intro i j k ij ik jk
    rw [←eq,←eq,←eq]; exact pc _ _ _ (ei.ne ij) (ei.ne ik) (ei.ne jk)
  · exact (show P a b c from box (a:=(a,b,c)) ⟨ha,box' (a:=(b,c)) ⟨hb,hc⟩⟩).2

/-- Extensión maximal que contiene las aristas originales y tiene un
triángulo exterior estricto en posición general. -/
theorem maximal_with_frame {G : SimpleGraph V} {p : V → Plane} (draw : Drawing G p) (gp : GeneralPosition p) :
    ∃ (f : Fin 3 → Plane) (H : SimpleGraph (V ⊕ Fin 3)), MaximalDrawing H (Sum.elim p f) ∧
      GeneralPosition (Sum.elim p f) ∧ (∀ i j, G.Adj i j → H.Adj (.inl i) (.inl j)) ∧
      (∀ i j : Fin 3, i≠j → H.Adj (.inr i) (.inr j)) ∧ ∀ i, Inside (f 0) (f 1) (f 2) (p i) := by
  classical
  obtain ⟨f,position,fi,avoid,inside⟩ := enclosing draw.1 gp
  let J := G ⊕g (⊤ : SimpleGraph (Fin 3))
  let q := Sum.elim p f
  have inject : Function.Injective q := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (draw.1 e)
    · exact False.elim (avoid _ _ e)
    · exact False.elim (avoid _ _ e.symm)
    · exact congrArg Sum.inr (Classical.byContradiction (fun h => fi i j h e))
  have cc (a b : Plane) : Convex ℝ {z | 0<orient a b z} := by
    intro x hx y hy l r hl hr sum
    rw [mem_setOf_eq,orient_mix _ _ _ _ sum]
    by_cases lp : l=0
    · have rp : r=1 := by linarith
      simpa [lp,rp] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hl (Ne.symm lp)) hx) (mul_nonneg hr (le_of_lt hy))
  have side {i j : V} (a b : Fin 3) (ab : a≠b) :
      Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (f a) (f b)) := by
    rw [disjoint_left]
    intro z member border
    have flat := flat_segment (openSegment_subset_segment ℝ _ _ border)
    have inHalf (k l : Fin 3) (h : ∀ i, 0<orient (f k) (f l) (p i)) : 0<orient (f k) (f l) z :=
      (cc (f k) (f l)).segment_subset (h i) (h j) (openSegment_subset_segment ℝ _ _ member)
    have h1 := inHalf 0 1 (fun i => (inside i).1)
    have h2 := inHalf 1 2 (fun i => (inside i).2.1)
    have h3 := inHalf 2 0 (fun i => (inside i).2.2)
    have rev {a b : Fin 3} (h : 0<orient (f a) (f b) z) : orient (f b) (f a) z≠0 := by rw [orient_swap]; exact neg_ne_zero.mpr h.ne'
    fin_cases a <;> fin_cases b <;>
      first | exact ab rfl | exact h1.ne' flat | exact h2.ne' flat | exact h3.ne' flat | exact rev h1 flat | exact rev h2 flat | exact rev h3 flat
  have initial : Drawing J q := by
    apply drawing_of_separated inject position
    intro a b c d e g ac ad bc bd
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d <;> try contradiction
    · exact draw.2.2 _ _ _ _ e g (fun eq => ac (congrArg Sum.inl eq.1)) (fun eq => ad (congrArg Sum.inl eq.1))
    · exact side c d ((SimpleGraph.top_adj _ _).mp g)
    · exact (side a b ((SimpleGraph.top_adj _ _).mp e)).symm
    · have ne₁ : a≠b := (SimpleGraph.top_adj _ _).mp e
      have ne₂ : c≠d := (SimpleGraph.top_adj _ _).mp g
      have hs : a≠c ∧ a≠d ∧ b≠c ∧ b≠d :=
        ⟨fun h => ac (congrArg Sum.inr h),fun h => ad (congrArg Sum.inr h),fun h => bc (congrArg Sum.inr h),fun h => bd (congrArg Sum.inr h)⟩
      omega
  obtain ⟨H,sub,maximum⟩ := exists_maximal_drawing initial
  exact ⟨f,H,maximum,position,fun _ _ e => sub e,fun _ _ ne => sub ((SimpleGraph.top_adj _ _).mpr ne),inside⟩

/-- Datos que se obtienen de cualquier entrada de Fáry antes de extraer
las incidencias triangulares del dibujo maximal. La igualdad de fronteras
se refiere al subgrafo original. -/
theorem prepare_chosen_face {G : SimpleGraph V} {p : V → Plane} {n : ℕ} [NeZero n] {c : ZMod n ↪ V}
    (size : 3≤n) (rim : ∀ i, G.Adj (c i) (c (i+1))) (draw : Drawing G p) {z : Plane}
    (off : z∉drawingTrace G p) (face : frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c) :
    ∃ (q : V → Plane) (y : Plane) (f : Fin 3 → Plane) (H : SimpleGraph (V ⊕ Fin 3)),
      Drawing G q ∧ y∉drawingTrace G q ∧ frontier (connectedComponentIn (drawingTrace G q)ᶜ y)=boundaryTrace q c ∧
      MaximalDrawing H (Sum.elim q f) ∧ GeneralPosition (Sum.elim q f) ∧
      (∀ i j, G.Adj i j → H.Adj (.inl i) (.inl j)) ∧ (∀ i j : Fin 3, i≠j → H.Adj (.inr i) (.inr j)) ∧
      ∀ i, Inside (f 0) (f 1) (f 2) (q i) := by
  obtain ⟨q,y,out,gp,d,border⟩ := general_position_with_chosen_face draw size rim off face
  obtain ⟨f,H,full,gen,old,frame,interior⟩ := maximal_with_frame d gp
  exact ⟨q,y,f,H,d,out,border,full,gen,old,frame,interior⟩

/-- Basta completar la triangulación en un dibujo maximal en posición
general con un triángulo exterior, sin añadir hipótesis geométricas al
enunciado del artículo. -/
theorem fary_of_framed_triangulation
    (triangulate : ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n] (J : SimpleGraph X) (c : ZMod n ↪ X),
      3≤n → (∀ i, J.Adj (c i) (c (i+1))) → ∀ (q : X → Plane) (y : Plane),
      Drawing J q → y∉drawingTrace J q → frontier (connectedComponentIn (drawingTrace J q)ᶜ y)=boundaryTrace q c →
      ∀ (f : Fin 3 → Plane) (H : SimpleGraph (X ⊕ Fin 3)), MaximalDrawing H (Sum.elim q f) →
      GeneralPosition (Sum.elim q f) → (∀ i j, J.Adj i j → H.Adj (.inl i) (.inl j)) →
      (∀ i j : Fin 3, i≠j → H.Adj (.inr i) (.inr j)) → (∀ i, Inside (f 0) (f 1) (f 2) (q i)) →
      TriangleFaces.HasTriangularDisk J c) : FaryWithChosenFace := by
  apply TriangleFaces.faryWithChosenFace_of_augmentation
  intro X _ n _ size J c rim p d z outside face
  obtain ⟨q,y,f,H,d,off,border,full,gp,sub,frame,inside⟩ := prepare_chosen_face size rim d outside face
  exact triangulate J c size rim q y d off border f H full gp sub frame inside

end
end PlanarWL.Tutte.Fary.Wood
