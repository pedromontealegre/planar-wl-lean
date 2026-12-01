import PlanarWL.SimpleStabilizers

/-! Diagonales del dodecaedro y esquinas de los dos núcleos rectificados.
Los productos escalares y los determinantes se comprueban en ℤ[√5]. -/

namespace PlanarWL.Core

def Solid.usesCornerPaths : Solid → Bool
  | .dodecahedron | .cuboctahedron | .icosidodecahedron => true
  | _ => false

/-- Para cada esquina: predecesora en un camino desde 0, tercera esquina
fijada por sus productos con el par, y distancia decreciente. -/
private def cornerStep : (s : Solid) → Fin s.order → Fin s.order × Fin s.order × ℕ
  | .dodecahedron => ![(0,0,0),(0,8,1),(0,8,1),(1,8,2),(0,8,1),(1,8,2),(2,8,2),(3,8,3),(2,0,2),(4,0,2),
      (1,0,2),(15,1,2),(14,1,2),(14,1,2),(0,1,1),(0,1,1),(0,1,1),(1,0,2),(2,0,2),(4,0,2)]
  | .cuboctahedron => ![(0,0,0),(0,2,1),(0,1,1),(0,1,1),(0,2,1),(1,0,2),(1,2,2),(3,1,2),(2,0,2),(2,1,2),(4,2,2),(6,2,3)]
  | .icosidodecahedron => ![(0,0,0),(0,2,1),(0,1,1),(1,2,2),(3,2,3),(3,0,3),(2,0,2),(6,0,3),(24,0,2),(7,0,4),
      (26,1,3),(10,1,4),(0,1,1),(12,1,2),(12,0,2),(4,0,4),(25,0,3),(16,0,4),(13,0,3),(24,2,2),
      (19,2,3),(27,2,5),(20,2,4),(29,1,4),(0,2,1),(1,0,2),(2,1,2),(4,2,4),(7,0,4),(13,1,3)]
  | _ => fun _ => (0,0,0)

def Solid.thirdCorner (s : Solid) (a b c : Fin s.order) : Prop :=
  ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c) ≠ 0 ∧
    ∀ j, exactDot (s.coords j) (s.coords a) = exactDot (s.coords c) (s.coords a) →
      exactDot (s.coords j) (s.coords b) = exactDot (s.coords c) (s.coords b) →
      exactDot (s.coords j) (s.coords j) = exactDot (s.coords c) (s.coords c) → j=c

instance (s : Solid) (a b c : Fin s.order) : Decidable (s.thirdCorner a b c) := by
  unfold Solid.thirdCorner
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem corner_paths_checked (s : Solid) : s.usesCornerPaths = true → ∀ i : Fin s.order, i=0 ∨
    let w := cornerStep s i
    (cornerStep s w.1).2.2 < w.2.2 ∧ s.thirdCorner w.1 i w.2.1 ∧
      (if s = .dodecahedron then ∃ j ∈ s.neighbors i, w.1 ∈ s.neighbors j ∧ w.1 ∉ s.neighbors i
       else w.1 ∈ s.neighbors i) := by
  cases s <;> decide

theorem Solid.along_corner_paths (s : Solid) (uses : s.usesCornerPaths=true) (P : Fin s.order → Prop)
    (root : P 0) (step : ∀ a b c, s.thirdCorner a b c → P a → P b) : ∀ v, P v := by
  have reach (d : ℕ) : ∀ v, (cornerStep s v).2.2=d → P v := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v level
      rcases corner_paths_checked s uses v with rfl|⟨lower,witness,_⟩
      · exact root
      · exact step _ _ _ witness (ih _ (level ▸ lower) _ rfl)
  exact fun v => reach _ v rfl

end PlanarWL.Core

namespace PlanarWL.Article

open Core
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}

theorem Occurrence.corner_stabilizer (o : Occurrence G (subdivision s.graph 0)) {t : ℝ} {a b c : Fin s.order}
    (witness : s.thirdCorner a b c) (inject : Function.Injective (s.cloud G o.corners o.marks false t)) :
    FixesOnlyIdentity G (s.cloud G o.corners o.marks false t) (o.corners a) (o.corners b) := by
  let p := s.cloud G o.corners o.marks false t
  let m := polyhedral_marks s 0 o
  intro k fa fb diagonal gram
  have perm (i : Fin s.order) : ∃ j, o.corners j=k (o.corners i) := by
    apply (m.1 _).mp
    rw [← diagonal]
    exact (m.1 _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := perm c
  have coords (i : Fin s.order) : p (o.corners i)=point (s.coords i) := o.cloud_corner false t i
  have fixedDot (i v : Fin s.order) (hu : k (o.corners c)=o.corners j) (hv : k (o.corners i)=o.corners v) :
      exactDot (s.coords j) (s.coords v)=exactDot (s.coords c) (s.coords i) := by
    apply eval_injective
    simp only [eval_exactDot,← coords]
    rw [←hu,←hv]
    exact (gram _ _).symm
  have jc := witness.2 j (fixedDot a a hj.symm fa) (fixedDot b b hj.symm fb) (fixedDot c j hj.symm hj.symm)
  have fc : k (o.corners c)=o.corners c := hj.symm.trans (congrArg o.corners jc)
  intro x
  apply inject
  apply s.frame_separates witness.1
  intro i hi
  have h : k (o.corners i)=o.corners i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have out := gram x (o.corners i)
  rw [h] at out
  change dot3 (p x) (p (o.corners i))=dot3 (p (k x)) (p (o.corners i)) at out
  simpa only [coords] using out.symm

/-- Para estos tres núcleos sin subdividir se recuperan todas las filas
de las esquinas y los arcos cuyos extremos cumplen la clasificación de rayos. -/
theorem Occurrence.corner_paths_transport (o : Occurrence G (subdivision s.graph 0)) (uses : s.usesCornerPaths=true)
    {t : ℝ} (inject : Function.Injective (s.cloud G o.corners o.marks false t))
    (nz : ∀ x, s.cloud G o.corners o.marks false t x≠0)
    (cover : PinRayArcCover G (markedSet G o.marks.skeleton) (s.cloud G o.corners o.marks false t)) :
    PatchTransport G 0 (s.cloud G o.corners o.marks false t) := by
  let p := s.cloud G o.corners o.marks false t
  let m := polyhedral_marks s 0 o
  have columns := s.along_corner_paths uses (fun i => FrameColumn G p (o.corners 0) (o.corners i)) .root
    (fun a b c witness before => .step before (Or.inr ⟨nz _,o.corner_stabilizer witness inject⟩))
  apply transport_of_pin_columns (by decide) nz (o.corners 0) _ cover
  intro x hx
  rcases (show o.marks.corner _ ∨ o.marks.middle _ from hx) with yes|mid
  · obtain ⟨i,rfl⟩ := (m.1 _).mp yes
    exact columns i
  · obtain ⟨w,_⟩ := (m.2.1 _).mp mid
    exact Fin.elim0 w.2

end PlanarWL.Article
