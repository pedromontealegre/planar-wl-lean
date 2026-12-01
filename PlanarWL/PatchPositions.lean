import PlanarWL.PatchParameter
import PlanarWL.BundleContacts
import PlanarWL.HarmonicPlacement

namespace PlanarWL.Article

open Matrix Core PolyhedralPins
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}

/-- La nube matricial es coordenada a coordenada la extensión armónica
de sus clavos. Una proyección lineal conmuta con esta extensión. -/
theorem cloud_as_harmonic (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ) (u : V) :
    coordinateMatrix (s.cloud G o.corners o.marks double t) u =
      harmonicPlacement G (markedSet G o.marks.skeleton)
        (coefficients G o.marks double t * coordinateMatrix (s.cornerPoint o.corners)) u := by
  let F := markedSet G o.marks.skeleton
  let T := coefficients G o.marks double t
  let X := coordinateMatrix (s.cornerPoint o.corners)
  have eq (c : Fin 3) : harmonicPlacement G F (T*X) u c=((boundaryWeights G F*T)*X) u c := by
    rw [Matrix.mul_assoc]
    simp [harmonicPlacement,Matrix.mul_apply,Finset.sum_apply]
  funext j
  fin_cases j <;> exact (eq _).symm

theorem cloud_at_pin (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ)
    {z : V} (on : z ∈ markedSet G o.marks.skeleton) (j : Fin 3) :
    coordinateMatrix (s.cloud G o.corners o.marks double t) z j =
    (coefficients G o.marks double t * coordinateMatrix (s.cornerPoint o.corners)) z j := by
  classical
  let F := markedSet G o.marks.skeleton
  let T := coefficients G o.marks double t
  let X := coordinateMatrix (s.cornerPoint o.corners)
  have eq (i : Fin 3) : ((boundaryWeights G F * T)*X) z i = (T*X) z i := by
    rw [Matrix.mul_assoc]
    exact harmonicPlacement_boundary G F (fun v => (T*X) v i) on
  fin_cases j <;> exact eq _

theorem Occurrence.cloud_corner (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ) (i : Fin s.order) :
    s.cloud G o.corners o.marks double t (o.corners i) = point (s.coords i) := by
  classical
  let m := polyhedral_marks s k o
  have on : o.corners i ∈ markedSet G o.marks.skeleton := Or.inl ((m.1 _).mpr ⟨i,rfl⟩)
  have hc := s.cornerPoint_at o.corners i
  have component (j : Fin 3) := cloud_at_pin o double t on j
  simp only [Matrix.mul_apply,o.coefficients_at_corner m] at component
  have value (j : Fin 3) : coordinateMatrix (s.cloud G o.corners o.marks double t) (o.corners i) j =
      coordinateMatrix (s.cornerPoint o.corners) (o.corners i) j := by
    rw [component]
    simp [indicator,ite_mul]
  rw [← hc]
  exact Prod.ext (value 0) (Prod.ext (value 1) (value 2))

/-- Para k=0 toda la extensión armónica es constante en el parámetro.
Se trata de las nueve realizaciones exactas con sus posibles parches. -/
theorem Occurrence.cloud_unsubdivided (o : Occurrence G (subdivision s.graph 0)) (t : ℝ) :
    s.cloud G o.corners o.marks false t = s.cloud G o.corners o.marks false 0 := by
  classical
  have absent (v : V) : ¬ o.marks.middle (profile G v v) := by
    rintro mid
    obtain ⟨w,_⟩ := ((polyhedral_marks s 0 o).2.1 v).mp mid
    exact Fin.elim0 w.2
  have zero : incidence G o.marks = 0 := by ext x y; simp [incidence,indicator,absent]
  funext x
  simp only [Solid.cloud,coefficients,Bool.false_eq_true,if_false,zero,smul_zero,sub_zero,add_zero]

/-- La posición de un intermedio simple es (1+t) veces el punto medio,
antes de aplicar la extensión armónica a los vértices interiores. -/
theorem Occurrence.cloud_incidence_midpoint (o : Occurrence G (subdivision s.graph k)) (t : ℝ)
    (w : s.graph.edgeSet × Fin k) {a b : Fin s.order} (ends : w.1.val = s(a,b)) :
    s.cloud G o.corners o.marks false t (o.midVertex w) =
      ((1+t)/2) • (point (s.coords a) + point (s.coords b)) := by
  classical
  let marks := polyhedral_marks s k o
  have nn := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from ends ▸ w.1.property)).ne
  have on : o.midVertex w ∈ markedSet G o.marks.skeleton := Or.inr (o.middle_at marks w)
  have off : ¬ o.marks.corner (profile G (o.midVertex w) (o.midVertex w)) := by
    rintro h
    obtain ⟨i,eq⟩ := (marks.1 _).mp h
    exact o.mid_off w i eq.symm
  have diag (u : V) : cornerDiag G o.marks (o.midVertex w) u = 0 := by
    by_cases eq : o.midVertex w = u <;> simp_all [cornerDiag,indicator]
  let h := (1+t)/2
  have row (u : V) : coefficients G o.marks false t (o.midVertex w) u =
      if u=o.corners a ∨ u=o.corners b then h else 0 := by
    simp only [coefficients,Bool.false_eq_true,if_false,sub_self,smul_zero,add_zero,Matrix.add_apply,
      Matrix.smul_apply,diag,zero_add,o.incidence_ends marks w ends,indicator,smul_eq_mul]
    split_ifs <;> simp [h,div_eq_mul_inv]
  let X := coordinateMatrix (s.cornerPoint o.corners)
  have value (j : Fin 3) : coordinateMatrix (s.cloud G o.corners o.marks false t) (o.midVertex w) j =
      h * (X (o.corners a) j + X (o.corners b) j) := by
    rw [cloud_at_pin o false t on,Matrix.mul_apply]
    change (∑ u, coefficients G o.marks false t (o.midVertex w) u * X u j) = _
    rw [← Finset.sum_subset (Finset.subset_univ ({o.corners a,o.corners b} : Finset V)),Finset.sum_pair (o.corners.injective.ne nn)]
    · simp [row,mul_add]
    · intro u _ away
      have no : ¬(u=o.corners a ∨ u=o.corners b) := by simpa using away
      simp [row,no]
  rw [← s.cornerPoint_at o.corners a,← s.cornerPoint_at o.corners b]
  exact Prod.ext (value 0) (Prod.ext (value 1) (value 2))

theorem Occurrence.cloud_simple_midpoint (o : Occurrence G (subdivision s.graph 1)) (t : ℝ)
    (w : s.graph.edgeSet × Fin 1) {a b : Fin s.order} (ends : w.1.val = s(a,b)) :
    s.cloud G o.corners o.marks false t (o.midVertex w) =
      ((1+t)/2) • (point (s.coords a) + point (s.coords b)) :=
  o.cloud_incidence_midpoint t w ends

end PlanarWL.Article
