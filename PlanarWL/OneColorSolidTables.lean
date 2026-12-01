import PlanarWL.OneColorPolyhedralMaps

/-! Tablas de aristas orientadas en la numeración de los poliedros del artículo.
El núcleo de Lean comprueba las listas de vecinos, las órbitas de giro y
cada transición del certificado de contornos. -/

namespace PlanarWL.Article.FlagMap
open Core

private def wrapFin (n : ℕ) [NeZero n] (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ (NeZero.pos n)⟩

private def decodeWord : ℕ → ℕ → Word
  | 0, _ => []
  | fuel+1, c => if c ≤ 1 then [] else (c % 2 == 1) :: decodeWord fuel (c / 2)

private def dartTable (n q : ℕ) [NeZero n] (across words : Array ℕ) : Table n where
  next b i := wrapFin n (if b then across[i.val]?.getD 0 else (i.val / q)*q+(i.val % q+1)%q)
  word i := decodeWord 32 (words[i.val]?.getD 0)

private def instructions (n : ℕ) [NeZero n] (codes : Array ℕ) : List (Instruction n) :=
  codes.toList.map fun c => ⟨(wrapFin n (c/8),c/4%2 == 1),wrapFin 4 c⟩

private def octahedronTable := dartTable 24 4
  #[22, 6, 10, 18, 15, 11, 1, 21, 14, 19, 2, 5, 20, 16, 8, 4,
    13, 23, 3, 9, 12, 7, 0, 17]
  #[1, 2, 4, 8, 18, 52, 6, 10, 36, 104, 12, 20, 25, 41, 100, 50,
    72, 13, 24, 40, 9, 26, 3, 5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def octahedronAtlas : Atlas .octahedron 4 3 24 where
  table := octahedronTable
  corner i := wrapFin _ (i.val / 4)
  base v := wrapFin _ (v.val * 4)
  at_base := by decide
  turn_corner := by decide
  spins := by decide
  adjacency := by decide
  certified := ⟨instructions 24
    #[0, 4, 8, 12, 16, 20, 25, 28, 36, 48, 54, 56, 60, 68, 80, 86,
    88, 92, 96, 118, 126, 144, 150, 152, 156, 164, 174, 176, 182, 184, 188, 43,
    46, 75, 78, 102, 139, 142, 171, 33, 65, 115, 129, 161, 111, 123, 134, 105],by decide⟩

private def icosahedronTable := dartTable 60 5
  #[28, 39, 5, 11, 32, 2, 38, 19, 44, 12, 33, 3, 9, 43, 23, 37,
    59, 49, 40, 7, 47, 53, 34, 14, 42, 51, 56, 35, 0, 31, 52, 29,
    4, 10, 22, 27, 55, 15, 6, 1, 18, 48, 24, 13, 8, 58, 54, 20,
    41, 17, 57, 25, 30, 21, 46, 36, 26, 50, 45, 16]
  #[1, 2, 4, 8, 16, 12, 20, 36, 68, 104, 101, 24, 40, 72, 136, 98,
    162, 290, 836, 100, 1160, 201, 197, 392, 648, 9, 17, 26, 3, 5, 105, 13,
    21, 37, 69, 10, 18, 34, 52, 6, 324, 580, 1672, 200, 196, 401, 393, 649,
    1604, 802, 209, 25, 41, 73, 137, 50, 49, 81, 145, 418]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def icosahedronAtlas : Atlas .icosahedron 5 3 60 where
  table := icosahedronTable
  corner i := wrapFin _ (i.val / 5)
  base v := wrapFin _ (v.val * 5)
  at_base := by decide
  turn_corner := by decide
  spins := by decide
  adjacency := by decide
  certified := ⟨instructions 60
    #[0, 4, 8, 12, 16, 20, 24, 28, 33, 40, 46, 48, 52, 56, 60, 68,
    88, 94, 96, 100, 104, 108, 116, 120, 128, 132, 140, 158, 184, 190, 192, 196,
    200, 204, 212, 224, 230, 232, 236, 248, 254, 256, 263, 264, 268, 276, 280, 284,
    288, 292, 300, 310, 312, 318, 320, 324, 332, 342, 350, 352, 358, 368, 390, 398,
    408, 414, 416, 420, 424, 428, 436, 446, 448, 454, 456, 460, 468, 475, 478, 38,
    75, 78, 83, 86, 113, 126, 147, 150, 174, 179, 182, 219, 222, 243, 246, 273,
    307, 339, 366, 374, 403, 406, 433, 65, 171, 209, 297, 347, 363, 443, 465, 155,
    161, 329, 383, 395, 137, 166, 379, 385],by decide⟩

private def cubeTable := dartTable 24 3
  #[14, 5, 7, 17, 11, 1, 20, 2, 10, 23, 8, 4, 19, 15, 0, 13,
    21, 3, 22, 12, 6, 16, 18, 9]
  #[1, 2, 4, 10, 18, 6, 36, 12, 20, 82, 52, 50, 5, 9, 3, 25,
    41, 26, 37, 13, 21, 105, 101, 210]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def cubeAtlas : Atlas .cube 3 4 24 where
  table := cubeTable
  corner i := wrapFin _ (i.val / 3)
  base v := wrapFin _ (v.val * 3)
  at_base := by decide
  turn_corner := by decide
  spins := by decide
  adjacency := by decide
  certified := ⟨instructions 24
    #[0, 4, 8, 12, 17, 20, 24, 28, 36, 40, 46, 56, 62, 64, 68, 76,
    86, 88, 94, 96, 100, 108, 112, 118, 120, 126, 132, 142, 148, 152, 158, 160,
    174, 182, 190, 33, 49, 83, 105, 139, 145, 167, 171, 54, 73, 129, 179, 185],by decide⟩

private def dodecahedronTable := dartTable 60 3
  #[25, 29, 31, 28, 35, 48, 37, 44, 30, 52, 38, 49, 40, 45, 24, 59,
    33, 46, 41, 42, 55, 58, 54, 51, 14, 0, 43, 47, 3, 1, 8, 2,
    50, 16, 53, 4, 56, 6, 10, 57, 12, 18, 19, 26, 7, 13, 17, 27,
    5, 11, 32, 23, 9, 34, 22, 20, 36, 39, 21, 15]
  #[1, 2, 4, 50, 82, 212, 164, 53, 100, 660, 1700, 404, 41, 106, 25, 330,
    850, 202, 425, 101, 165, 3369, 3237, 6738, 9, 3, 5, 10, 18, 6, 36, 12,
    20, 338, 594, 210, 1188, 420, 676, 297, 105, 169, 37, 13, 21, 42, 74, 26,
    84, 148, 52, 2642, 1684, 1618, 1189, 421, 677, 809, 1321, 842]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
def dodecahedronAtlas : Atlas .dodecahedron 3 5 60 where
  table := dodecahedronTable
  corner i := wrapFin _ (i.val / 3)
  base v := wrapFin _ (v.val * 3)
  at_base := by decide
  turn_corner := by decide
  spins := by decide
  adjacency := by decide
  certified := ⟨instructions 60
    #[0, 4, 8, 12, 17, 20, 24, 36, 52, 64, 76, 88, 100, 112, 124, 136,
    152, 164, 196, 200, 206, 208, 212, 216, 220, 228, 232, 238, 244, 248, 254, 256,
    260, 264, 268, 276, 280, 286, 296, 302, 304, 308, 316, 320, 326, 328, 332, 340,
    344, 350, 352, 356, 360, 364, 372, 376, 382, 384, 388, 396, 400, 406, 412, 422,
    424, 430, 436, 440, 446, 448, 456, 462, 468, 478, 30, 46, 62, 70, 86, 94,
    110, 118, 134, 142, 150, 158, 174, 182, 190, 193, 225, 241, 273, 289, 313, 337,
    369, 393, 433, 43, 59, 83, 107, 131, 147, 161, 171, 33, 49, 73, 97, 121,
    419, 455, 475, 294, 409, 465, 179, 185],by decide⟩

end PlanarWL.Article.FlagMap
