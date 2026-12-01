import PlanarWL.ConvexModels

/-! Certificados sobre ℤ[√5] para el corango en los nueve núcleos.
Con G = VVᵀ y E la matriz de aristas con la diagonal fijada por las
traslaciones, las tablas dan R, c y α tales que R E + c G = c α I.
Las entradas de R se indexan por la suma de grados y la entrada de G.
`checked` verifica la identidad entrada por entrada en las coordenadas
del artículo y prueba que los factores de escala son positivos. -/

namespace PlanarWL.Core.PolarRank

def gram (s : Solid) (i j : Fin s.order) : Coeff := exactDot (s.coords i) (s.coords j)

def edgeFactor : Solid → ℕ
  | .rhombicTriacontahedron => 2
  | _ => 1

def factor : Solid → ℕ
  | .cuboctahedron | .rhombicDodecahedron => 1
  | .tetrahedron | .cube | .octahedron => 4
  | .icosahedron | .dodecahedron | .icosidodecahedron => 5
  | .rhombicTriacontahedron => 11

def alpha : Solid → Coeff
  | .tetrahedron => (4,0)
  | .cube => (8,0)
  | .octahedron => (2,0)
  | .icosahedron => (40,8)
  | .dodecahedron => (80,0)
  | .cuboctahedron => (32,0)
  | .icosidodecahedron => (240,80)
  | .rhombicDodecahedron => (64,0)
  | .rhombicTriacontahedron => (12000,800)

def diagonal : Solid → ℕ → Coeff
  | .tetrahedron, _ => (-1,0)
  | .cube, _ => (1,0)
  | .octahedron, _ => (0,0)
  | .icosahedron, _ => (0,1)
  | .dodecahedron, _ => (0,1)
  | .cuboctahedron, _ => (2,0)
  | .icosidodecahedron, _ => (1,1)
  | .rhombicDodecahedron, _ => (2,0)
  | .rhombicTriacontahedron, 3 => (3,1)
  | .rhombicTriacontahedron, _ => (5,1)

private def weight : Solid → ℕ → Coeff → Coeff
  | .tetrahedron, _, (-1,0) => (1,0)
  | .tetrahedron, _, (3,0) => (1,0)
  | .cube, _, (-3,0) => (-3,0)
  | .cube, _, (-1,0) => (3,0)
  | .cube, _, (1,0) => (5,0)
  | .cube, _, (3,0) => (-5,0)
  | .octahedron, _, (-1,0) => (-1,0)
  | .octahedron, _, (0,0) => (1,0)
  | .octahedron, _, (1,0) => (-1,0)
  | .icosahedron, _, (-10,-2) => (10,-10)
  | .icosahedron, _, (-2,-2) => (0,4)
  | .icosahedron, _, (2,2) => (10,6)
  | .icosahedron, _, (10,2) => (0,-20)
  | .dodecahedron, _, (-12,0) => (150,-78)
  | .dodecahedron, _, (-4,0) => (50,-6)
  | .dodecahedron, _, (0,-4) => (-110,50)
  | .dodecahedron, _, (0,4) => (-90,50)
  | .dodecahedron, _, (4,0) => (50,6)
  | .dodecahedron, _, (12,0) => (150,-122)
  | .cuboctahedron, _, (-8,0) => (-2,0)
  | .cuboctahedron, _, (-4,0) => (1,0)
  | .cuboctahedron, _, (0,0) => (4,0)
  | .cuboctahedron, _, (4,0) => (3,0)
  | .cuboctahedron, _, (8,0) => (-6,0)
  | .icosidodecahedron, _, (-24,-8) => (40,-56)
  | .icosidodecahedron, _, (-16,-8) => (-30,6)
  | .icosidodecahedron, _, (-12,-4) => (20,32)
  | .icosidodecahedron, _, (-4,-4) => (50,34)
  | .icosidodecahedron, _, (0,0) => (200,0)
  | .icosidodecahedron, _, (4,4) => (50,66)
  | .icosidodecahedron, _, (12,4) => (80,68)
  | .icosidodecahedron, _, (16,8) => (30,-6)
  | .icosidodecahedron, _, (24,8) => (-240,-144)
  | .rhombicDodecahedron, 6, (-12,0) => (-3,0)
  | .rhombicDodecahedron, 6, (-4,0) => (3,0)
  | .rhombicDodecahedron, 6, (4,0) => (9,0)
  | .rhombicDodecahedron, 6, (12,0) => (-17,0)
  | .rhombicDodecahedron, 7, (-8,0) => (2,0)
  | .rhombicDodecahedron, 7, (8,0) => (6,0)
  | .rhombicDodecahedron, 8, (-16,0) => (-4,0)
  | .rhombicDodecahedron, 8, (0,0) => (8,0)
  | .rhombicDodecahedron, 8, (16,0) => (-12,0)
  | .rhombicTriacontahedron, 6, (-1200,0) => (2550,-2370)
  | .rhombicTriacontahedron, 6, (-400,0) => (-9050,5810)
  | .rhombicTriacontahedron, 6, (0,-400) => (10350,-4650)
  | .rhombicTriacontahedron, 6, (0,400) => (14950,-4150)
  | .rhombicTriacontahedron, 6, (400,0) => (6850,-310)
  | .rhombicTriacontahedron, 6, (1200,0) => (-37750,5670)
  | .rhombicTriacontahedron, 8, (-600,-200) => (1500,-760)
  | .rhombicTriacontahedron, 8, (-200,200) => (750,3030)
  | .rhombicTriacontahedron, 8, (200,-200) => (900,1920)
  | .rhombicTriacontahedron, 8, (600,200) => (5650,-1990)
  | .rhombicTriacontahedron, 10, (-1000,-200) => (3450,-2650)
  | .rhombicTriacontahedron, 10, (-200,-200) => (100,1680)
  | .rhombicTriacontahedron, 10, (200,200) => (4850,1070)
  | .rhombicTriacontahedron, 10, (1000,200) => (-9500,-3400)
  | _, _, _ => 0

def coeff (s : Solid) (i j : Fin s.order) : Coeff :=
  weight s ((s.neighbors i).card + (s.neighbors j).card) (gram s i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem checked (s : Solid) :
    0 < factor s ∧ 0 < edgeFactor s ∧ ConvexCertificate.Positive (alpha s) ∧
    (∀ i, ConvexCertificate.Positive (gram s i i) ∧
      times (diagonal s (s.neighbors i).card) (gram s i i) =
        times (edgeFactor s,0) (∑ j ∈ s.neighbors i, gram s j i)) ∧
    (∀ i j, times (edgeFactor s,0) (∑ k ∈ s.neighbors j, coeff s i k) -
        times (coeff s i j) (diagonal s (s.neighbors j).card) +
        times (factor s,0) (gram s i j) = if i=j then times (factor s,0) (alpha s) else 0) := by
  cases s <;> refine ⟨by decide,by decide,by decide,by decide,?_⟩ <;> decide

end PlanarWL.Core.PolarRank
