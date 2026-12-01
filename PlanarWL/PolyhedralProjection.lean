import PlanarWL.PolyhedralContours
import PlanarWL.PolyhedralFacets
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Proyección ortogonal sobre el plano de una faceta, con el origen de
las coordenadas planas en el pie de la perpendicular desde el centro del
politopo. La dirección del punto medio expone cada arista admisible de
los siete núcleos que tienen subdivisiones. -/

namespace PlanarWL.Article

open Core Tutte Matrix Filter
open scoped Classical Topology

private def edgeScore (s : Solid) (a b i : Fin s.order) : Coeff :=
  exactDot (s.coords i) (s.coords a) + exactDot (s.coords i) (s.coords b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem base_score (s : Solid) (regular : s≠.rhombicDodecahedron ∧ s≠.rhombicTriacontahedron) :
    let p := OrbitCertificate.edgeBase s
    edgeScore s p.1 p.2 p.1=edgeScore s p.1 p.2 p.2 ∧
    ∀ i, i≠p.1 → i≠p.2 → ConvexCertificate.Positive (edgeScore s p.1 p.2 p.1-edgeScore s p.1 p.2 i) := by
  cases s <;> first | decide | simp at regular

private theorem score_real (s : Solid) (a b i : Fin s.order) :
    dotProduct (s.vertexMatrix i) (s.vertexMatrix a+s.vertexMatrix b)=eval (edgeScore s a b i) := by
  rw [dotProduct_add]
  change _=eval (plus _ _)
  rw [eval_plus,eval_exactDot,eval_exactDot]
  simp [Solid.vertexMatrix,coordinateMatrix,dotProduct,Fin.sum_univ_three,dot3]

/-- El funcional dado por la suma de las dos esquinas toma allí su
máximo y lo separa estrictamente de todas las demás esquinas. -/
theorem midpoint_exposes_edge {s : Solid} {k : ℕ} (allowed : admissible s k) (positive : 0<k)
    {a b : Fin s.order} (edge : s.graph.Adj a b) :
    let h := fun i => dotProduct (s.vertexMatrix i) (s.vertexMatrix a+s.vertexMatrix b)
    h a=h b ∧ ∀ i, i≠a → i≠b → h i<h a := by
  intro h
  have regular : s≠.rhombicDodecahedron ∧ s≠.rhombicTriacontahedron := by
    constructor <;> rintro rfl <;> simp [admissible] at allowed <;> omega
  obtain ⟨e,gram,ends⟩ := s.toEdgeBaseGram edge
  let ab := OrbitCertificate.edgeBase s
  let base (i) := edgeScore s ab.1 ab.2 i
  have data := base_score s regular
  change base ab.1=base ab.2 ∧ ∀ i, i≠ab.1 → i≠ab.2 → ConvexCertificate.Positive (base ab.1-base i) at data
  have cases : (e a=ab.1 ∧ e b=ab.2) ∨ (e a=ab.2 ∧ e b=ab.1) := Sym2.eq_iff.mp ends
  have eq (i) : edgeScore s a b i=base (e i) := by
    change _=exactDot _ _+exactDot _ _
    unfold edgeScore
    rcases cases with ⟨one,two⟩|⟨one,two⟩
    · rw [←one,←two,gram,gram]
    · rw [←one,←two,gram,gram,add_comm]
  have first : base (e a)=base ab.1 := cases.elim (fun z => z.1 ▸ rfl) (fun z => z.1 ▸ data.1.symm)
  have last : base (e b)=base ab.1 := cases.elim (fun z => z.2 ▸ data.1.symm) (fun z => z.2 ▸ rfl)
  have value (i) : h i=eval (base (e i)) := (score_real s a b i).trans (congrArg eval (eq i))
  constructor
  · rw [value,value,first,last]
  · intro i ia ib
    have off : e i≠ab.1 ∧ e i≠ab.2 := by
      rcases cases with ⟨one,two⟩|⟨one,two⟩
      · exact ⟨one ▸ e.injective.ne ia,two ▸ e.injective.ne ib⟩
      · exact ⟨two ▸ e.injective.ne ib,one ▸ e.injective.ne ia⟩
    rw [value,value,first,←sub_pos,←eval_sub]
    exact positive_real (data.2 _ off.1 off.2)

private def heightMap (w : Lens.Vec) : Lens.Vec →ₗ[ℝ] ℝ where
  toFun x := dotProduct x w
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

/-- Coordenadas lineales en el plano ortogonal a una normal no nula.
La composición inversa en el espacio es la proyección ortogonal. -/
theorem orthogonal_chart (w : Lens.Vec) (wn : w≠0) :
    ∃ (R : Lens.Vec →ₗ[ℝ] FacePlane) (back : FacePlane →ₗ[ℝ] Lens.Vec),
      ∀ x, back (R x) = x-((dotProduct w w)⁻¹*dotProduct x w) • w := by
  let N := heightMap w
  let D := dotProduct w w
  have nz : D≠0 := mt dotProduct_self_eq_zero.mp wn
  have nf : N≠0 := fun h => nz (show N w=0 from h ▸ rfl)
  let drop : Lens.Vec →ₗ[ℝ] Lens.Vec := LinearMap.id - (D⁻¹ • N).smulRight w
  have cancel (x) : N (drop x)=0 := by
    change N (x-(D⁻¹*N x) • w)=0
    rw [map_sub,map_smul,smul_eq_mul]
    change N x-D⁻¹*N x*D=0
    field_simp
  let flatten := drop.codRestrict (LinearMap.ker N) cancel
  have dimension : Module.finrank ℝ (LinearMap.ker N)=Module.finrank ℝ FacePlane := by
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nf
    simp [Module.finrank_prod,FacePlane] at rank ⊢
    omega
  let chart := LinearEquiv.ofFinrankEq (LinearMap.ker N) FacePlane dimension
  refine ⟨chart.toLinearMap.comp flatten,(LinearMap.ker N).subtype.comp chart.symm.toLinearMap,fun x => ?_⟩
  change (chart.symm (chart (flatten x))).val=_
  rw [chart.symm_apply_apply]; rfl

/-- Para cada curva facial larga de una subdivisión, la proyección
ortogonal de las esquinas tiene un contorno estrictamente convexo
con el centro proyectado en el interior. -/
theorem centered_projection {s : Solid} {k : ℕ} (allowed : admissible s k) (positive : 0<k)
    (f : SubdivisionBoundary (subdivision s.graph k)) (long : 3≤f.length)
    (facet : ExposedCorners s.vertexMatrix (Set.range f.corner)) :
    ∃ R : Lens.Vec →ₗ[ℝ] FacePlane, Function.Injective (fun j => R (s.vertexMatrix (f.corner j))) ∧
      CenteredConvexRim (fun j => R (s.vertexMatrix (f.corner j))) := by
  obtain ⟨w,level,_⟩ := facet
  let N := heightMap w
  let X (j) := s.vertexMatrix (f.corner j)
  have plane (j) : N (X j)=1 := level _ ⟨j,rfl⟩
  have wn : w≠0 := by
    intro eq
    have h := plane 0
    simp [N,heightMap,eq] at h
  let D := dotProduct w w
  have nz : D≠0 := mt dotProduct_self_eq_zero.mp wn
  obtain ⟨R,back,orthogonal⟩ := orthogonal_chart w wn
  let drop := back.comp R
  have formula (x) : drop x=x-(D⁻¹*N x) • w := orthogonal x
  have cancel (x) : N (drop x)=0 := by
    rw [formula,map_sub,map_smul,smul_eq_mul]
    change N x-D⁻¹*N x*D=0
    field_simp
  have projEq {i j} (eq : R (X i)=R (X j)) : X i=X j := by
    have g : drop (X i)=drop (X j) := congrArg back eq
    simpa only [formula,plane,mul_one,sub_left_inj] using g
  have vertex_inj : Function.Injective s.vertexMatrix := by
    intro a b eq
    by_contra ne
    obtain ⟨u,max⟩ := s.polytopeModel.vertices a
    have less := max b (Ne.symm ne)
    change dotProduct (s.vertexMatrix b) u<dotProduct (s.vertexMatrix a) u at less
    rw [eq] at less
    exact lt_irrefl _ less
  refine ⟨R,fun _ _ eq => f.corner.injective (vertex_inj (projEq eq)),?_⟩
  intro i
  let a := f.corner i
  let b := f.corner (i+1)
  let d := X i+X (i+1)
  have edge : s.graph.Adj a b :=
    (show s(a,b) ∈ s.graph.edgeSet from subdivision_boundary_ends f i ▸ (f.middle i).1.property)
  obtain ⟨same,strict⟩ := midpoint_exposes_edge allowed positive edge
  let S := (heightMap d).comp back
  have evalS (x) : S (R x)=dotProduct (drop x) d := rfl
  have diff (j) : S (R (X j))=dotProduct (X j) d - D⁻¹*dotProduct w d := by
    rw [evalS,formula,plane,mul_one,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  have ends : S (R (X i))=S (R (X (i+1))) := by rw [diff,diff]; exact congrArg (·-_) same
  have less (j) (one : j≠i) (two : j≠i+1) : S (R (X j))<S (R (X i)) := by
    rw [diff,diff]
    exact sub_lt_sub_right (strict _ (f.corner.injective.ne one) (f.corner.injective.ne two)) _
  have outside : ∃ j : ZMod f.length, j≠i ∧ j≠i+1 := by
    letI : Fact (1<f.length) := ⟨by omega⟩
    exact ⟨i-1,fun h => (one_ne_zero : (1:ZMod f.length)≠0) (sub_eq_self.mp h),prev_ne_next long i⟩
  have orth : dotProduct (drop d) w=0 := cancel d
  have square : dotProduct (drop d) (drop d)=dotProduct (drop d) d := by
    conv_lhs => arg 2; rw [formula]
    rw [dotProduct_sub,dotProduct_smul,orth,smul_eq_mul,mul_zero,sub_zero]
  have nonzero : drop d≠0 := by
    intro zero
    have vec : d=(D⁻¹*N d) • w := sub_eq_zero.mp ((formula d).symm.trans zero)
    have constant (j) : S (R (X j))=0 := by
      rw [evalS,vec,dotProduct_smul,show dotProduct (drop (X j)) w=0 from cancel _,smul_eq_mul,mul_zero]
    obtain ⟨j,one,two⟩ := outside
    have bad := less j one two
    rw [constant,constant] at bad
    exact lt_irrefl _ bad
  have posSq : 0<dotProduct (drop d) (drop d) :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => mul_self_nonneg _)) (Ne.symm (mt dotProduct_self_eq_zero.mp nonzero))
  have twice : dotProduct (drop d) d=S (R (X i))+S (R (X (i+1))) := by
    rw [←evalS]; simp [d,map_add]
  refine ⟨S,ends,?_,less⟩
  linarith only [posSq,square,twice,ends]

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}

/-- Dos vértices del grafo ambiente pertenecen al mismo disco de una
cara original, incluidos los clavos del contorno. -/
def Occurrence.CommonLargePatch (o : Occurrence G (subdivision s.graph k)) (x y : V) : Prop :=
  ∃ p : V → FacePlane, Drawing G.graph p ∧ ∃ (m : ℕ) (map : SubdivisionFaceMap (subdivision s.graph k) (p ∘ o.vertex) m)
    (i : Fin m), 3≤(map.face i).length ∧
    (x ∈ Set.range ((map.face i).rim.trans o.vertex) ∨ p x ∈ map.region i) ∧
    (y ∈ Set.range ((map.face i).rim.trans o.vertex) ∨ p y ∈ map.region i)

/-- En todas las subdivisiones admisibles del artículo el dibujo separa
cualquier par de vértices distintos de una misma cara grande. -/
theorem separates_in_large_patch (o : Occurrence G (subdivision s.graph k)) (allowed : admissible s k)
    (positive : 0<k) (three : ThreeConnected G.graph) (jordan : PolygonJordan) (fary : FaryWithChosenFace)
    (tutte : ConvexBarycentricEmbedding) (whitney : WhitneyPolyhedralFaces) {x y : V}
    (ne : x≠y) (shared : o.CommonLargePatch x y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), s.cloud G o.corners o.marks (decide (k=2)) t x≠s.cloud G o.corners o.marks (decide (k=2)) t y := by
  obtain ⟨p,draw,m,map,i,long,hx,hy⟩ := shared
  have sub : Drawing (subdivision s.graph k) (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  have facet : ExposedCorners s.vertexMatrix (Set.range (map.face i).corner) := by
    have upper : k≤2 := by cases s <;> simp only [admissible] at allowed <;> omega
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
    · let f := map.face i
      obtain ⟨z,off,trace,side⟩ := map.side i (by have := f.two; omega : 3≤f.length*2) f.rim f.rim_step f.rim_range
      exact whitney s.graph s.vertexMatrix s.polytopeModel.origin s.polytopeModel.vertices s.polytopeModel.edges
        _ sub f long z off (trace.symm.trans side)
    · exact double_face_exposed whitney sub map i long
  obtain ⟨R,inj,convex⟩ := centered_projection allowed positive (map.face i) long facet
  exact (subdivided_face_injective o draw three jordan fary tutte map i long R inj convex).mono
    (fun _ inject eq => ne (inject hx hy eq))

end PlanarWL.Article
