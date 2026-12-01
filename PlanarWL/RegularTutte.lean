import PlanarWL.PlanePatch
import PlanarWL.RegularSectors

/-! El polígono regular del artículo cumple la hipótesis de frontera
estrictamente convexa de Tutte. En el lado de índice `i` la suma de los
radios de sus extremos determina la forma lineal de soporte. -/

namespace PlanarWL.Tutte

/-- Los dos extremos de cada cuerda consecutiva son los únicos clavos
que maximizan su forma de soporte, incluido el lado del último al primero. -/
theorem regularRim_strictConvex {n : ℕ} [NeZero n] (size : 3 ≤ n) :
    StrictConvexRim (fun i : ZMod n => Complex.equivRealProdLm (ZMod.stdAddChar i)) := by
  intro i
  obtain ⟨first, last⟩ := regularChord_ends i
  refine ⟨regularChordForm i, first.trans last.symm, ?_⟩
  intro j hi hj
  exact (regularChord_strict size (not_or.mpr ⟨hi, hj⟩)).trans_eq first.symm

/-- El resultado 3 es la especialización del resultado 9 a los clavos
regulares con los mismos pesos unitarios en los vértices interiores. -/
theorem barycentricEmbedding_of_convex (tutte : ConvexBarycentricEmbedding) :
    BarycentricEmbedding := by
  intro X _ n _ size J c rim outer internal p pins mean
  have boundary : p ∘ c = fun i => Complex.equivRealProdLm (ZMod.stdAddChar i) := funext pins
  exact tutte size J c rim outer internal p (boundary ▸ regularRim_strictConvex size) mean

end PlanarWL.Tutte
