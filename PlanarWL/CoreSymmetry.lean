import PlanarWL.HessianSymmetry
import PlanarWL.CoreReflections

/-! Órbitas de las realizaciones concretas de la sección 6.1. Las
permutaciones finitas se comprueban contra la tabla de coordenadas. La
identidad VᵀV = tI permite realizar cada simetría del Gram en el espacio. -/

namespace PlanarWL.Core

open Matrix
open scoped Classical

private def PreservesGram (s : Solid) (e : Equiv.Perm (Fin s.order)) : Prop :=
  ∀ i j, exactDot (s.coords (e i)) (s.coords (e j)) = exactDot (s.coords i) (s.coords j)

private theorem polarSymmetry_of_gram {s : Solid} {e : Equiv.Perm (Fin s.order)} (g : PreservesGram s e) :
    s.PolarSymmetry e := by
  let V := s.vertexMatrix
  let B := V.submatrix e id
  let t := ∑ j, (point (s.coords j)).1 * (point (s.coords j)).1
  have positive : 0 < t := s.coordinate_scale_pos
  have tight : Vᵀ * V = t • 1 := s.coordinate_tight
  have tightB : Bᵀ * B = t • 1 := by
    apply Eq.trans _ tight
    ext i j
    exact (Fintype.sum_equiv e _ _ fun _ => rfl)
  have gram : B * Bᵀ = V * Vᵀ := by
    ext i j
    have eq := congrArg eval (g i j)
    rw [eval_exactDot,eval_exactDot] at eq
    simpa [B,V,Solid.vertexMatrix,Matrix.mul_apply,Fin.sum_univ_three,coordinateMatrix,dot3] using eq
  let M := t⁻¹ • (Bᵀ * V)
  have sends : B * M = V := by
    rw [show B * M = t⁻¹ • (B * (Bᵀ * V)) from Matrix.mul_smul ..,
      ← Matrix.mul_assoc,gram,Matrix.mul_assoc,tight,Matrix.mul_smul,Matrix.mul_one,
      smul_smul,inv_mul_cancel₀ positive.ne',one_smul]
  have orth : Mᵀ * M = 1 := by
    apply smul_right_injective (M := Matrix (Fin 3) (Fin 3) ℝ) positive.ne'
    calc
      t • (Mᵀ * M) = Mᵀ * ((Bᵀ * B) * M) := by
        rw [tightB,Matrix.smul_mul,Matrix.one_mul]
        exact (Matrix.mul_smul Mᵀ t M).symm
      _ = (B*M)ᵀ * (B*M) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = t • 1 := by rw [sends,tight]
  refine ⟨M,orth,?_⟩
  intro x i
  change (B *ᵥ (M *ᵥ x)) i = (V *ᵥ x) i
  rw [Matrix.mulVec_mulVec,sends]

private def SameOrbit (s : Solid) (x y : Sym2 (Fin s.order)) : Prop :=
  ∃ e : Equiv.Perm (Fin s.order), PreservesGram s e ∧ x.map e = y

private theorem SameOrbit.refl (s : Solid) (x : Sym2 (Fin s.order)) : SameOrbit s x x :=
  ⟨Equiv.refl _,fun _ _ => rfl,congrFun Sym2.map_id x⟩

private theorem SameOrbit.symm {s : Solid} {x y : Sym2 (Fin s.order)} (rel : SameOrbit s x y) : SameOrbit s y x := by
  obtain ⟨e,g,rfl⟩ := rel
  refine ⟨e.symm,fun i j => ?_,?_⟩
  · simpa only [e.apply_symm_apply] using (g (e.symm i) (e.symm j)).symm
  · simpa only [Sym2.map_map,e.symm_comp_self] using congrFun Sym2.map_id x

private theorem SameOrbit.trans {s : Solid} {x y z : Sym2 (Fin s.order)}
    (left : SameOrbit s x y) (right : SameOrbit s y z) : SameOrbit s x z := by
  obtain ⟨e,g,rfl⟩ := left
  obtain ⟨f,h,rfl⟩ := right
  exact ⟨e.trans f,fun i j => (h (e i) (e j)).trans (g i j),(Sym2.map_map (g := ⇑f) (f := ⇑e) x).symm⟩

open OrbitCertificate

private theorem stepOrbit (s : Solid) (r : Fin 5) (i j : Fin s.order) :
    SameOrbit s s(i,j) s(reflection s r i,reflection s r j) := by
  have invol := fun v => ((checked s).1 r v).1
  let e : Equiv.Perm (Fin s.order) := ⟨reflection s r,reflection s r,invol,invol⟩
  have neighbors (v) : (s.neighbors v).map e.toEmbedding = s.neighbors (e v) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      exact ((checked s).1 r v).2.2 u hu
    · intro hw
      refine Finset.mem_map.mpr ⟨e w,?_,invol w⟩
      simpa only [e,Equiv.coe_fn_mk,invol] using ((checked s).1 r (e v)).2.2 w hw
  have count (m v w) : walks s.neighbors m (e v) (e w) = walks s.neighbors m v w := by
    induction m generalizing v with
    | zero => simp only [walks,e.injective.eq_iff]
    | succ m ih =>
      simp only [walks,← neighbors v,Finset.sum_map]
      exact Finset.sum_congr rfl fun u _ => ih u
  refine ⟨e,fun u v => s.exactDot_of_signature ?_,rfl⟩
  simp only [signature,← neighbors u,← neighbors v,Finset.card_map,count]

private theorem vertexOrbit (s : Solid) (i : Fin s.order) :
    let b := vertexBase s (s.neighbors i).card
    SameOrbit s s(i,i) s(b,b) := by
  generalize ht : height s i = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rcases (checked s).2.1 i with eq | ⟨r,lower⟩
    · exact (show s(i,i) = s(vertexBase s (s.neighbors i).card,vertexBase s (s.neighbors i).card) by rw [← eq]) ▸
        SameOrbit.refl s _
    · have rest := ih _ (lower.trans_le ht.le) (reflection s r i) rfl
      dsimp only at rest ⊢
      rw [((checked s).1 r i).2.1] at rest
      exact (stepOrbit s r i i).trans rest

private theorem edgeOrbit (s : Solid) (i j : Fin s.order) (edge : j ∈ s.neighbors i) :
    SameOrbit s s(i,j) (Sym2.mk (edgeBase s)) := by
  generalize ht : height s i + height s j = n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    rcases (checked s).2.2 i j edge with (eq | eq) | ⟨r,lower⟩
    · rw [← eq]
      exact SameOrbit.refl s _
    · rw [← eq,Sym2.eq_swap]
      exact SameOrbit.refl s _
    · have next := ((checked s).1 r i).2.2 j edge
      exact (stepOrbit s r i j).trans (ih _ (lower.trans_le ht.le) _ _ next rfl)

theorem Solid.toEdgeBaseGram (s : Solid) {i j : Fin s.order} (edge : s.graph.Adj i j) :
    ∃ e : Equiv.Perm (Fin s.order),
      (∀ u v, exactDot (s.coords (e u)) (s.coords (e v)) = exactDot (s.coords u) (s.coords v)) ∧
      s(e i,e j)=Sym2.mk (edgeBase s) := edgeOrbit s i j edge

theorem Solid.toEdgeBase (s : Solid) {i j : Fin s.order} (edge : s.graph.Adj i j) :
    ∃ e : Equiv.Perm (Fin s.order), (∀ u v, s.graph.Adj (e u) (e v) ↔ s.graph.Adj u v) ∧
      s(e i,e j)=Sym2.mk (edgeBase s) := by
  obtain ⟨e,g,h⟩ := s.toEdgeBaseGram edge
  exact ⟨e,fun u v => s.adj_of_exactDot_eq (g u v),h⟩

/-- Las isometrías de las coordenadas tabuladas son transitivas en las
aristas y en cada clase de grado, incluidas ambas órbitas rómbicas. -/
theorem Solid.coreOrbits (s : Solid) : CoreOrbits s := by
  have degree (i) : s.graph.degree i = (s.neighbors i).card := by
    rw [← s.graph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    exact s.graph.mem_neighborFinset i j
  constructor
  · intro i j eq
    have same : (s.neighbors i).card = (s.neighbors j).card := (degree i).symm.trans (eq.trans (degree j))
    have left := vertexOrbit s i
    dsimp only at left
    rw [same] at left
    obtain ⟨e,g,h⟩ := left.trans (vertexOrbit s j).symm
    exact ⟨e,polarSymmetry_of_gram g,((Sym2.eq_iff.mp h).elim And.left And.left)⟩
  · intro i j u v edge₁ edge₂
    obtain ⟨e,g,h⟩ := (edgeOrbit s i j edge₁).trans (edgeOrbit s u v edge₂).symm
    exact ⟨e,polarSymmetry_of_gram g,Sym2.eq_iff.mp h⟩

theorem Solid.hessianData_of_izmestiev (s : Solid) (izm : IzmestievMatrix s) : Nonempty (HessianData s) :=
  hessianData_of_orbits s izm s.coreOrbits

/-- Representante de la clase de grado con correspondencia de semiespacios
y aristas. Permite comprobar una figura de vértice por órbita. -/
theorem Solid.toVertexBase (s : Solid) (i : Fin s.order) :
    ∃ e : Equiv.Perm (Fin s.order), s.PolarSymmetry e ∧
      (∀ u v, s.graph.Adj (e u) (e v) ↔ s.graph.Adj u v) ∧ e i = vertexBase s (s.neighbors i).card := by
  obtain ⟨e,g,h⟩ := vertexOrbit s i
  exact ⟨e,polarSymmetry_of_gram g,fun u v => s.adj_of_exactDot_eq (g u v),
    (Sym2.eq_iff.mp h).elim And.left And.left⟩

end PlanarWL.Core
