import PlanarWL.HessianSymmetry

/-! Hipótesis de aplicación del teorema 2.4 de Izmestiev a una lista
de coordenadas. Una arista es una cara expuesta con dos vértices. -/

namespace PlanarWL.Core

open Matrix

/-- Los índices enumeran vértices expuestos, el origen es interior y la
adyacencia coincide con las aristas de su envolvente convexa. -/
structure Solid.PolytopeModel (s : Solid) : Prop where
  origin : (0 : Fin 3 → ℝ) ∈ interior (convexHull ℝ (Set.range s.vertexMatrix))
  vertices : ∀ i, ∃ w, ∀ j, j ≠ i → (s.vertexMatrix *ᵥ w) j < (s.vertexMatrix *ᵥ w) i
  edges : ∀ i j, i ≠ j → (s.graph.Adj i j ↔ ∃ w,
    (s.vertexMatrix *ᵥ w) i = (s.vertexMatrix *ᵥ w) j ∧
    ∀ k, k ≠ i → k ≠ j → (s.vertexMatrix *ᵥ w) k < (s.vertexMatrix *ᵥ w) i)

/-- Izmestiev, teorema 2.4, en la formulación del hessiano del volumen
del polar de Winter, teorema 4.1, restringido a dimensión tres. -/
def IzmestievPolarVolume : Prop := ∀ s : Solid, s.PolytopeModel → IzmestievMatrix s

end PlanarWL.Core
