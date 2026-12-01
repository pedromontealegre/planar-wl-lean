import PlanarWL.PolarHessianCalculus
import PlanarWL.PolarHessianRank
import PlanarWL.PolarVolumeRegularity

/-! Teorema 2.4 de Izmestiev en los nueve modelos del manuscrito. -/

namespace PlanarWL.Core

/-- El hessiano negativo del volumen del polar es simétrico, se anula en
pares distintos no adyacentes y tiene corango tres en los nueve núcleos. -/
theorem izmestievPolarVolume : IzmestievPolarVolume := by
  intro s model
  have reg := s.polarVolume_contDiffAt
  have sym := s.volumeHessian_symmetric reg
  have off (i j) := @s.volumeHessian_nonedge model reg i j
  exact ⟨sym,off,PolarRank.corank s (s.negativeVolumeHessian_ne_zero reg) sym off⟩

/-- Igualdad de la sección 6.1 en las coordenadas originales del núcleo. -/
theorem Solid.ker_negativeVolumeHessian (s : Solid) :
    LinearMap.ker s.negativeVolumeHessian.mulVecLin = LinearMap.range s.vertexMatrix.mulVecLin := by
  ext v
  exact s.volumeHessian_kernel (izmestievPolarVolume s s.polytopeModel).corank v

end PlanarWL.Core
