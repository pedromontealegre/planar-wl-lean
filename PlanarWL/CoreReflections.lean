import PlanarWL.Polyhedra

/-! Certificados finitos de las órbitas de los nueve sólidos. Cada fila
es una permutación involutiva de los índices de `Solid.coords`. Las alturas
enteras certifican el descenso a un representante por grado o por arista. -/

namespace PlanarWL.Core.OrbitCertificate

def reflection : (s : Solid) → Fin 5 → Fin s.order → Fin s.order
  | .tetrahedron => ![
    ![0,1,3,2],
    ![0,2,1,3],
    ![1,0,2,3],
    ![0,1,2,3],
    ![0,1,2,3]]
  | .cube => ![
    ![1,0,3,2,5,4,7,6],
    ![0,2,1,3,4,6,5,7],
    ![0,1,4,5,2,3,6,7],
    ![0,1,2,3,4,5,6,7],
    ![0,1,2,3,4,5,6,7]]
  | .octahedron => ![
    ![0,2,1,3,5,4],
    ![2,1,0,5,4,3],
    ![0,4,2,3,1,5],
    ![0,1,2,3,4,5],
    ![0,1,2,3,4,5]]
  | .icosahedron => ![
    ![0,1,7,8,11,6,5,2,3,9,10,4],
    ![4,8,2,3,0,10,6,9,1,7,5,11],
    ![8,1,2,7,6,9,4,3,0,5,10,11],
    ![0,2,1,4,3,5,7,6,8,9,11,10],
    ![0,1,2,3,4,5,6,7,8,9,10,11]]
  | .dodecahedron => ![
    ![0,14,16,12,15,13,11,7,9,8,10,6,3,5,1,4,2,18,17,19],
    ![1,0,3,2,5,4,7,6,11,9,16,8,12,19,17,15,10,14,18,13],
    ![10,1,8,15,12,17,6,19,2,16,0,11,4,18,14,3,9,5,13,7],
    ![16,9,2,8,17,5,18,13,3,1,10,15,14,7,12,11,0,4,6,19],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]]
  | .cuboctahedron => ![
    ![0,3,4,1,2,5,7,6,8,10,9,11],
    ![1,0,2,5,6,3,4,7,9,8,11,10],
    ![0,2,1,4,3,8,9,10,5,6,7,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11]]
  | .icosidodecahedron => ![
    ![0,2,1,26,10,5,25,16,14,15,4,27,24,19,8,9,7,28,18,13,29,21,23,22,12,6,3,11,17,20],
    ![8,7,6,9,11,10,2,1,0,3,5,4,19,18,20,21,22,23,13,12,14,15,16,17,24,28,26,27,25,29],
    ![1,0,2,24,19,8,26,10,5,9,7,28,25,16,14,18,13,29,15,4,27,22,21,23,3,12,6,20,11,17],
    ![10,5,26,3,25,1,6,8,7,24,0,12,11,21,27,16,15,17,22,28,20,13,18,29,9,4,2,14,19,23],
    ![6,26,2,5,4,3,0,12,24,14,25,16,7,28,9,27,11,21,20,19,18,17,29,23,8,10,1,15,13,22]]
  | .rhombicDodecahedron => ![
    ![1,0,3,2,5,4,7,6,8,9,11,10,12,13],
    ![0,2,1,3,4,6,5,7,8,10,9,12,11,13],
    ![0,1,4,5,2,3,6,7,9,8,10,11,13,12],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]]
  | .rhombicTriacontahedron => ![
    ![0,14,16,12,15,13,11,7,9,8,10,6,3,5,1,4,2,18,17,19,21,20,22,26,29,25,23,27,28,24,31,30],
    ![1,0,3,2,5,4,7,6,11,9,16,8,12,19,17,15,10,14,18,13,20,23,24,21,22,25,27,26,28,30,29,31],
    ![10,1,8,15,12,17,6,19,2,16,0,11,4,18,14,3,9,5,13,7,20,21,25,24,23,22,29,28,27,26,30,31],
    ![2,3,0,1,6,7,4,5,14,12,10,17,9,13,8,18,16,11,15,19,25,21,26,23,27,20,22,24,31,29,30,28],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]]

def height : (s : Solid) → Fin s.order → ℕ
  | .tetrahedron => ![0,1,3,4]
  | .cube => ![0,1,2,3,5,6,7,8]
  | .octahedron => ![0,3,2,8,5,6]
  | .icosahedron => ![20,1,0,31,29,61,37,39,7,48,67,68]
  | .dodecahedron => ![1,4,8,10,16,18,22,25,9,3,0,13,14,24,13,12,2,17,23,26]
  | .cuboctahedron => ![0,1,3,2,5,4,7,9,8,10,11,12]
  | .icosidodecahedron => ![6,2,0,4,9,3,4,12,12,14,7,16,14,23,16,18,18,26,27,21,26,24,28,30,13,9,1,17,21,29]
  | .rhombicDodecahedron => ![1,2,4,5,7,8,10,11,0,3,5,7,9,12]
  | .rhombicTriacontahedron => ![6,11,19,24,36,41,49,54,22,11,5,30,31,52,30,29,8,38,49,55,0,11,17,19,22,13,38,43,47,41,49,60]

def vertexBase : (s : Solid) → ℕ → Fin s.order
  | .tetrahedron => fun _ => 0
  | .cube => fun _ => 0
  | .octahedron => fun _ => 0
  | .icosahedron => fun _ => 2
  | .dodecahedron => fun _ => 10
  | .cuboctahedron => fun _ => 0
  | .icosidodecahedron => fun _ => 2
  | .rhombicDodecahedron => fun d => if d = 3 then 0 else 8
  | .rhombicTriacontahedron => fun d => if d = 3 then 10 else 20

def edgeBase : (s : Solid) → Fin s.order × Fin s.order
  | .tetrahedron => (0,1)
  | .cube => (0,1)
  | .octahedron => (0,2)
  | .icosahedron => (1,2)
  | .dodecahedron => (0,10)
  | .cuboctahedron => (0,1)
  | .icosidodecahedron => (2,26)
  | .rhombicDodecahedron => (0,8)
  | .rhombicTriacontahedron => (10,20)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- Las permutaciones preservan las adyacencias y el grado. Cada índice
o arista que no es un representante
admite un paso de altura estrictamente menor. -/
theorem checked (s : Solid) :
    (∀ r i, reflection s r (reflection s r i) = i ∧
      (s.neighbors (reflection s r i)).card = (s.neighbors i).card ∧
      ∀ j ∈ s.neighbors i, reflection s r j ∈ s.neighbors (reflection s r i)) ∧
    (∀ i, i = vertexBase s (s.neighbors i).card ∨ ∃ r, height s (reflection s r i) < height s i) ∧
    (∀ i j, j ∈ s.neighbors i →
      ((i,j) = edgeBase s ∨ (j,i) = edgeBase s) ∨ ∃ r,
        height s (reflection s r i) + height s (reflection s r j) < height s i + height s j) := by
  cases s <;> refine ⟨?_,by decide,by decide⟩ <;>
    (intro r; fin_cases r <;> decide)

end PlanarWL.Core.OrbitCertificate

