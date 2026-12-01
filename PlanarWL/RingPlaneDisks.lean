import PlanarWL.RingGluing
import PlanarWL.RingPolygon
import PlanarWL.PlanePatch

/-! Del contorno de cada cara del esqueleto al dibujo local y al
pegado del anillo completo. Los datos del encaje son independientes de t. -/

namespace PlanarWL.Article

open Filter
open scoped Topology
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

def RingContours.boundaryVertex (s : Bool) (u : Bool × ZMod n) :=
  if u.1 then d.pin s u.2 else o.ringCorner u.2

/-- Subgrafo de la cara con su borde alternante de esquinas e intermedios.
La cobertura solo se exige para los vértices pendientes después de las lentes. -/
structure RingContours.FaceDisk (s : Bool) where
  disk : Tutte.PlanePatch G (markedSet G o.marks.skeleton)
  order : ZMod disk.length ≃ Bool × ZMod n
  boundary : ∀ j, (disk.pin j).val = d.boundaryVertex s (order j)
  step : ∀ j, ∃ i last, (order j = (false,ringEndpoint i last) ∧ order (j+1) = (true,i)) ∨
    (order (j+1) = (false,ringEndpoint i last) ∧ order j = (true,i))
  covers : d.largeInteriors s ⊆ disk.vertices

theorem RingContours.FaceDisk.injective (tutte : Tutte.ConvexBarycentricEmbedding) {s : Bool}
    (face : d.FaceDisk s) (size : 3 ≤ n) (three : ThreeConnected G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Set.InjOn (d.drawing t) (d.largeInteriors s) := by
  filter_upwards [ringPolygon_strict size] with t convex
  let q := ringPins G o.marks o.ringCorner t
  have coord (j : ZMod face.disk.length) : q (face.disk.pin j) = ringPolygon t (face.order j) := by
    rw [face.boundary]
    obtain ⟨b,i⟩ := face.order j
    cases b with
    | false => exact horizontal_corner size i t
    | true => exact d.horizontal_mid size s i t
  have strict : Tutte.StrictConvexRim (fun i => q (face.disk.pin i)) := by
    intro j
    obtain ⟨i,b,h⟩ := face.step j
    obtain ⟨L,eq,lt⟩ := convex i b
    simp only [coord]
    rcases h with ⟨endp,mid⟩ | ⟨endp,mid⟩
    · rw [endp,mid]
      exact ⟨L,eq,fun k first next => (lt _ (endp ▸ face.order.injective.ne first) (mid ▸ face.order.injective.ne next)).trans_eq eq.symm⟩
    · rw [endp,mid]
      exact ⟨L,eq.symm,fun k first next => lt _ (endp ▸ face.order.injective.ne next) (mid ▸ face.order.injective.ne first)⟩
  have draw := face.disk.drawing tutte three q strict
  intro x hx y hy equal
  have hor : harmonicPlacement G (markedSet G o.marks.skeleton) q x =
      harmonicPlacement G (markedSet G o.marks.skeleton) q y :=
    Prod.ext (congrArg (fun p : Point3 => p.1) equal) (congrArg (fun p : Point3 => p.2.1) equal)
  exact congrArg Subtype.val (draw.1 (a₁ := ⟨x,face.covers hx⟩) (a₂ := ⟨y,face.covers hy⟩) hor)

end PlanarWL.Article
