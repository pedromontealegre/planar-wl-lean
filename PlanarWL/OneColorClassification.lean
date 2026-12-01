import PlanarWL.OneColorQuartic
import PlanarWL.OneColorBipartiteSolids

/-! Teorema 8 de Kiefer y Neuen para el grafo simple subyacente y
clasificación de las componentes usadas en el teorema 30. -/

namespace PlanarWL.Article
open Core
open scoped Classical

/-- Para grado mínimo tres, hay a lo sumo dos colores diagonales.
Con uno solo, Euler deja los grados tres, cuatro y cinco. Con dos, el
grafo auxiliar se reconstruye por incidencia vértice-triángulo. -/
theorem oneColorMinimumDegreeCatalogue : OneColorMinimumDegreeCatalogue := by
  intro V _ J pl con dense one
  obtain ⟨a,b,ab,_⟩ := (show OneEdgeColor J from one)
  by_cases h : profile (uncolored J) a a = profile (uncolored J) b b
  · have same := one.all_diagonals_of_equal_endpoints con ab h
    have hom : OneVertexColor J := fun x y => (same x).trans (same y).symm
    have reg (x) := hom.regular x a
    obtain ⟨_,_,hi,_,_⟩ := hom.short_face pl con dense
    have degrees : J.degree a=3 ∨ J.degree a=4 ∨ J.degree a=5 := by have := hi a; have := dense a; omega
    rcases degrees with k|k|k
    · rcases cubic_classification one con hom pl (fun x => (reg x).trans k) with t|c|d
      · exact ⟨.tetrahedron,t⟩
      · exact ⟨.cube,c⟩
      · exact ⟨.dodecahedron,d⟩
    · rcases quartic_classification one con hom pl (fun x => (reg x).trans k) with o|c|i
      · exact ⟨.octahedron,o⟩
      · exact ⟨.cuboctahedron,c⟩
      · exact ⟨.icosidodecahedron,i⟩
    · exact ⟨.icosahedron,icosahedron_of_degree_five one con hom pl (fun x => (reg x).trans k)⟩
  · have sides := (one.bicolored_side pl con dense ab h).2
    obtain ⟨d⟩ : Nonempty (CubicSide J) := sides.elim
      (fun k => ⟨⟨a,b,ab,k,h,one,con⟩⟩) (fun k => ⟨⟨b,a,ab.symm,k,Ne.symm h,one,con⟩⟩)
    rcases d.classification pl dense with c|r|t
    · exact ⟨.cube,c⟩
    · exact ⟨.rhombicDodecahedron,r⟩
    · exact ⟨.rhombicTriacontahedron,t⟩

/-- Catálogo intrínseco de la sección 3, con todos los valores de la
multiplicidad de la definición 18. -/
theorem kieferNeuenComponentCatalogue : KieferNeuenComponentCatalogue :=
  componentCatalogue_of_minimum_degree oneColorMinimumDegreeCatalogue

/-- Las seis posibilidades del teorema 30 para el soporte activo de tipo III. -/
theorem kieferNeuenTypeIII : KieferNeuenTypeIII :=
  kieferNeuenTypeIII_of_catalogue kieferNeuenComponentCatalogue

end PlanarWL.Article
