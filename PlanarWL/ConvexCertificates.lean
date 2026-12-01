import PlanarWL.CoreReflections

/-! Datos exactos para comprobar las aristas de la envolvente convexa.
Para cada par no adyacente desde un vértice representativo se dan tres
vecinos. Los signos de sus determinantes excluyen una arista expuesta. -/

namespace PlanarWL.Core.ConvexCertificate

def edgeNormal : (s : Solid) → ExactPoint
  | .tetrahedron => ((-1,0),(0,0),(0,0))
  | .cube => ((-1,0),(-1,0),(0,0))
  | .octahedron => ((-1,0),(-1,0),(0,0))
  | .icosahedron => ((-3,-1),(-1,-1),(-2,0))
  | .dodecahedron => ((-2,0),(-3,1),(1,-1))
  | .cuboctahedron => ((-2,0),(-1,0),(-1,0))
  | .icosidodecahedron => ((-5,-3),(-2,0),(-1,-1))
  | .rhombicDodecahedron => ((-2,0),(-1,0),(-1,0))
  | .rhombicTriacontahedron => ((0,-2),(-3,1),(1,-1))

def representative : (s : Solid) → Bool → Fin s.order
  | .tetrahedron => fun _ => 0
  | .cube => fun _ => 0
  | .octahedron => fun _ => 0
  | .icosahedron => fun _ => 2
  | .dodecahedron => fun _ => 10
  | .cuboctahedron => fun _ => 0
  | .icosidodecahedron => fun _ => 2
  | .rhombicDodecahedron => fun second => if second then 8 else 0
  | .rhombicTriacontahedron => fun second => if second then 20 else 10

def triple : (s : Solid) → Bool → Fin s.order → Fin s.order × Fin s.order × Fin s.order
  | .tetrahedron => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
  | .cube => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(1,4,2),(0,0,0),(1,4,2),(1,4,2),(1,4,2)]
  | .octahedron => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(1,4,2),(0,0,0),(0,0,0)]
  | .icosahedron => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(0,4,1),(0,0,0),(0,4,1),(0,0,0),(0,4,1),(0,0,0),(0,4,1),(0,4,1),(0,4,1)]
  | .dodecahedron => fun _ => ![(0,0,0),(0,2,16),(0,0,0),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,0,0),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,2,16),(0,0,0),(0,2,16),(0,2,16),(0,2,16)]
  | .cuboctahedron => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,3,2),(1,3,2),(1,3,2),(1,4,2),(1,3,2),(1,3,4),(1,3,2)]
  | .icosidodecahedron => fun _ => ![(0,0,0),(0,0,0),(0,0,0),(0,26,1),(0,26,1),(0,26,1),(0,0,0),(0,6,1),(0,6,1),(0,6,26),(0,6,26),(0,6,26),(0,6,1),(0,6,1),(0,6,1),(0,26,1),(0,6,1),(0,6,1),(0,6,1),(0,6,1),(0,6,1),(0,6,26),(0,6,1),(0,6,1),(0,6,1),(0,6,1),(0,0,0),(0,26,1),(0,6,1),(0,6,1)]
  | .rhombicDodecahedron => fun second =>
    if second then ![(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,2,1),(0,2,1),(0,2,1),(0,2,3),(0,0,0),(0,2,1),(0,2,1),(0,3,1),(0,2,3),(0,2,1)]
    else ![(0,0,0),(8,9,10),(8,9,10),(8,9,10),(8,9,10),(8,9,10),(8,9,10),(8,9,10),(0,0,0),(0,0,0),(0,0,0),(8,9,10),(8,9,10),(8,9,10)]
  | .rhombicTriacontahedron => fun second =>
    if second then ![(0,0,0),(0,0,0),(0,10,1),(0,16,1),(0,1,9),(0,1,9),(0,10,1),(0,10,1),(0,10,1),(0,0,0),(0,0,0),(0,10,1),(0,10,1),(0,10,1),(0,10,1),(0,1,9),(0,0,0),(0,10,1),(0,10,1),(0,10,1),(0,0,0),(0,10,1),(0,1,9),(0,16,1),(0,1,9),(0,10,16),(0,10,1),(0,10,1),(0,1,9),(0,10,1),(0,10,1),(0,10,1)]
    else ![(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(0,0,0),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(0,0,0),(0,0,0),(20,21,25),(20,21,25),(20,21,25),(0,0,0),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25),(20,21,25)]

def cross (u v : ExactPoint) : ExactPoint :=
  (times u.2.1 v.2.2 - times u.2.2 v.2.1, times u.2.2 v.1 - times u.1 v.2.2,
    times u.1 v.2.1 - times u.2.1 v.1)

def det (u v w : ExactPoint) : Coeff := exactDot u (cross v w)

/-- Cota inferior entera para 100000(a+b√5). -/
abbrev Positive (z : Coeff) : Prop := 0 < 100000*z.1 + min (223606*z.2) (223607*z.2)

abbrev Nonnegative (z : Coeff) : Prop := z = 0 ∨ Positive z

abbrev TripleCertificate (s : Solid) (b : Bool) (j : Fin s.order) : Prop :=
  let i := representative s b
  let t := triple s b j
  let u := s.coords t.1 - s.coords i
  let v := s.coords t.2.1 - s.coords i
  let w := s.coords t.2.2 - s.coords i
  let z := s.coords j - s.coords i
  let A := det z v w
  let B := det u z w
  let C := det u v z
  t.1 ∈ s.neighbors i ∧ t.2.1 ∈ s.neighbors i ∧ t.2.2 ∈ s.neighbors i ∧
    Nonnegative A ∧ Nonnegative B ∧ Nonnegative C ∧ (Positive A ∨ Positive B ∨ Positive C)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked (s : Solid) :
    (∑ i, s.coords i) = 0 ∧ (∀ i, 1 < (s.neighbors i).card) ∧
    (∀ i, ∃ b, OrbitCertificate.vertexBase s (s.neighbors i).card = representative s b) ∧
    (let ab := OrbitCertificate.edgeBase s
     ab.2 ∈ s.neighbors ab.1 ∧ exactDot (s.coords ab.1) (edgeNormal s) = exactDot (s.coords ab.2) (edgeNormal s) ∧
       ∀ k, k ≠ ab.1 → k ≠ ab.2 → Positive (exactDot (s.coords ab.1) (edgeNormal s) - exactDot (s.coords k) (edgeNormal s))) ∧
    (∀ b j, j ≠ representative s b → j ∉ s.neighbors (representative s b) → TripleCertificate s b j) := by
  cases s <;> refine ⟨by decide,by decide,by decide,by decide,?_⟩ <;>
    (intro b; cases b <;> decide)

end PlanarWL.Core.ConvexCertificate

