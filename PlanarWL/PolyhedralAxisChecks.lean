import PlanarWL.PolyhedralAxisData
import PlanarWL.CornerStabilizers

/-! Certificados exactos de las incidencias del espejo común. Cada
reflexión se comprueba sobre todas las esquinas. La comprobación de
caras usa sus hiperplanos soporte y las dos caras incidentes por arista. -/

namespace PlanarWL.Core.AxisData

def scaleExact (r : Coeff) (v : ExactPoint) : ExactPoint := (times r v.1,times r v.2.1,times r v.2.2)

def parallelCorners (s : Solid) (u : ExactPoint) (r : Fin s.order) : Finset (Fin s.order) :=
  Finset.univ.filter fun i => exactDot u (s.coords i)=exactDot u (s.coords r) ∧
    exactDot (s.coords i) (s.coords i)=exactDot (s.coords r) (s.coords r)

def FourCorner (s : Solid) (i : Fin s.order) : Prop :=
  (s=.octahedron ∨ s=.rhombicDodecahedron) ∧ (s.neighbors i).card=4
instance (s : Solid) (i : Fin s.order) : Decidable (FourCorner s i) := by unfold FourCorner; infer_instance

def supports (s : Solid) (f : Facet s) : Bool :=
  decide (f.pivot∈f.corners ∧ 2<f.corners.card ∧ ConvexCertificate.Positive (exactDot f.normal (s.coords f.pivot)) ∧
    ∀ i, if i∈f.corners then exactDot f.normal (s.coords i)=exactDot f.normal (s.coords f.pivot)
      else ConvexCertificate.Positive (exactDot f.normal (s.coords f.pivot)-exactDot f.normal (s.coords i)))

def reflects (s : Solid) (m : Mirror s) : Bool :=
  decide (m.normal≠0 ∧ ∀ i, m.image (m.image i)=i ∧
    scaleExact (exactDot m.normal m.normal) (s.coords i-s.coords (m.image i)) =
      scaleExact (plus (exactDot m.normal (s.coords i)) (exactDot m.normal (s.coords i))) m.normal)

def inMirror (s : Solid) (x y : ExactPoint) : Prop :=
  ∃ m : Fin (mirrorCount s), exactDot (mirror s m).normal x=0 ∧ exactDot (mirror s m).normal y=0
instance (s : Solid) (x y : ExactPoint) : Decidable (inMirror s x y) := by unfold inMirror; infer_instance

def offAxis (s : Solid) (d : ExactPoint) (r : Fin s.order) : Bool :=
  decide (∀ i∈parallelCorners s d r, ConvexCertificate.cross d (s.coords i)≠0)

def edgeFaces (s : Solid) (a b : Fin s.order) : Finset (Fin (faceCount s)) :=
  Finset.univ.filter fun f => a∈(facet s f).corners ∧ b∈(facet s f).corners

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked_faces (s : Solid) (active : s.usesCornerPaths=false) :
    (∀ f, supports s (facet s f)=true) ∧
    (∀ f g, f≠g → ((facet s f).corners ∩ (facet s g).corners).card≤2) ∧
    (∀ a, ∀ b∈s.neighbors a, 2≤(edgeFaces s a b).card) := by
  cases s <;> first | contradiction | exact ⟨by decide,by decide,by decide⟩

theorem checked_mirrors (s : Solid) :
    (∀ m, reflects s (mirror s m)=true) ∧
    (∀ f, ∀ i∈(facet s f).corners, inMirror s (s.coords i) (facet s f).normal ∧
      ∀ j∈(facet s f).corners, inMirror s (s.coords i) (s.coords j)) := by
  cases s <;> exact ⟨by decide,by decide⟩

theorem checked_latitudes (s : Solid) (active : s.usesCornerPaths=false) :
    (∀ i, let d := s.coords i; let r := cornerLatitude s i
      offAxis s d r=true ∧ (if FourCorner s i then (parallelCorners s d r).card=4 else (parallelCorners s d r).card.Prime)) ∧
    (∀ f, let a := facet s f
      offAxis s a.normal a.latitude=true ∧ (s=.cube ∨ (parallelCorners s a.normal a.latitude).card.Prime)) := by
  cases s <;> first | contradiction | exact ⟨by decide,by decide⟩

end PlanarWL.Core.AxisData
