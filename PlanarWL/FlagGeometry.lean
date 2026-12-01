import PlanarWL.ConvexModels

/-! Conexión de las aristas del núcleo por pares con tres extremos que
forman una base. Las tablas de distancia se certifican contra las listas
de vecinos y cada base mediante un determinante exacto. -/

namespace PlanarWL.Core

private def distanceFromZero : (s : Solid) → Fin s.order → ℕ
  | .tetrahedron => ![0,1,1,1]
  | .cube => ![0,1,1,2,1,2,2,3]
  | .octahedron => ![0,1,1,2,1,1]
  | .icosahedron => ![0,1,1,2,2,1,1,1,2,3,2,2]
  | .dodecahedron => ![0,2,2,3,2,3,3,5,1,1,1,3,3,3,2,2,2,4,4,4]
  | .cuboctahedron => ![0,1,1,1,1,2,2,2,2,2,2,3]
  | .icosidodecahedron => ![0,1,1,2,3,3,2,3,2,4,3,4,1,2,2,4,3,4,3,2,3,5,4,4,1,2,2,4,4,3]
  | .rhombicDodecahedron => ![0,2,2,2,2,2,2,4,1,1,1,3,3,3]
  | .rhombicTriacontahedron => ![0,2,2,4,2,4,4,6,2,2,2,4,4,4,2,2,2,4,4,4,1,1,1,3,3,3,3,5,3,3,5,5]

def Solid.basisFlag (s : Solid) (a b c : Fin s.order) : Prop :=
  a≠c ∧ ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c) ≠ 0

instance (s : Solid) (a b c : Fin s.order) : Decidable (s.basisFlag a b c) := by
  unfold Solid.basisFlag
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem walk_check (s : Solid) :
    (∀ i, i=0 ∨ ∃ j ∈ s.neighbors i, distanceFromZero s j < distanceFromZero s i) ∧
    ∀ b, ∀ a ∈ s.neighbors b, s.coords a+s.coords b ≠ 0 := by
  cases s <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem Solid.connect_flags (s : Solid) : ∀ b, ∀ a ∈ s.neighbors b, ∀ c ∈ s.neighbors b,
    a=c ∨ s.basisFlag a b c ∨ ∃ d ∈ s.neighbors b, s.basisFlag a b d ∧ s.basisFlag d b c := by
  cases s <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem Solid.edge_frame (s : Solid) : ∀ a, ∀ b ∈ s.neighbors a, ∃ c ∈ s.neighbors b,
    ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c) ≠ 0 := by
  cases s <;> decide

theorem Solid.preconnected (s : Solid) : s.graph.Preconnected := by
  have reaches (k : ℕ) : ∀ i, distanceFromZero s i=k → s.graph.Reachable i 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i level
      rcases (walk_check s).1 i with rfl|⟨j,edge,less⟩
      · exact .refl _
      · exact (show s.graph.Adj i j from edge).reachable.trans (ih _ (level ▸ less) _ rfl)
  exact fun i j => (reaches _ i rfl).trans (reaches _ j rfl).symm

theorem Solid.end_sum_nonzero (s : Solid) {a b : Fin s.order} (edge : s.graph.Adj a b) :
    point (s.coords a)+point (s.coords b) ≠ 0 := by
  intro eq
  have evalSum {x y : Coeff} (h : eval x + eval y = 0) : x+y=0 := by
    apply eval_injective
    calc
      eval (x+y) = eval x+eval y := eval_plus x y
      _ = 0 := h
      _ = eval (0 : Coeff) := by simp [eval]
  apply (walk_check s).2 b a edge.symm
  exact Prod.ext (evalSum (congrArg (fun p : Point3 => p.1) eq))
    (Prod.ext (evalSum (congrArg (fun p : Point3 => p.2.1) eq)) (evalSum (congrArg (fun p : Point3 => p.2.2) eq)))

end PlanarWL.Core
