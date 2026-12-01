import PlanarWL.PolygonJordanIndex

/-! Teorema de Jordan para la traza de un ciclo finito dibujado por segmentos.
El índice de cruces distingue dos componentes. Las cartas locales y la
conexidad de la traza determinan su frontera y excluyen terceras componentes. -/

namespace PlanarWL.Tutte

open Set Filter
open scoped Topology
open PolygonSeparation

/-- La traza de un ciclo simple tiene una carta de recta en cada punto. -/
theorem polygon_flat {n : ℕ} [NeZero n] (size : 3 ≤ n) (u : ZMod n → Plane)
    (draw : Drawing (polygonGraph n) u) (x : Plane) (hx : x ∈ boundaryTrace u id) :
    FlatAt (boundaryTrace u id) x := by
  obtain ⟨e, regular⟩ := generic_coordinates size draw
  have drawingV := drawing_coordinates e draw
  obtain ⟨chart, axis, model⟩ := trace_flat size drawingV regular (e x) ((trace_coordinates e x).mpr hx)
  refine ⟨e.toHomeomorph.trans chart, axis, ?_⟩
  filter_upwards [e.continuous.continuousAt.tendsto.eventually model] with w hw
  exact (trace_coordinates e w).symm.trans hw

/-- El complemento de toda poligonal simple cerrada de al menos tres
vértices tiene exactamente dos componentes, ambas con frontera la traza. -/
theorem polygonJordan_two_components {n : ℕ} [NeZero n] (size : 3 ≤ n)
    (u : ZMod n → ℝ × ℝ) (draw : Drawing (polygonGraph n) u) :
    let F := boundaryTrace u id
    ∃ a ∉ F, ∃ b ∉ F,
      Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) ∧
      frontier (connectedComponentIn Fᶜ a) = F ∧ frontier (connectedComponentIn Fᶜ b) = F ∧
      connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b = Fᶜ := by
  obtain ⟨e, regular⟩ := generic_coordinates size draw
  let v := e ∘ u
  have drawingV : Drawing (polygonGraph n) v := drawing_coordinates e draw
  have flat := polygon_flat size u draw
  obtain ⟨p, hp, q, hq, jump⟩ := index_jump size drawingV regular
  obtain ⟨a, rfl⟩ := e.surjective p
  obtain ⟨b, rfl⟩ := e.surjective q
  have ha := fun h => hp ((trace_coordinates e a).mpr h)
  have hb := fun h => hq ((trace_coordinates e b).mpr h)
  refine ⟨a, ha, b, hb, two_components (trace_connected u).nonempty (trace_closed u)
    (trace_connected u).isPreconnected flat ha hb ?_⟩
  intro same
  let C := connectedComponentIn (boundaryTrace u id)ᶜ a
  have aIn : a ∈ C := mem_connectedComponentIn ha
  have bIn : b ∈ C := by change b ∈ connectedComponentIn _ a; rw [same]; exact mem_connectedComponentIn hb
  apply jump
  apply (isPreconnected_connectedComponentIn (F := (boundaryTrace u id)ᶜ) (x := a)).induction₂
    (fun x y => crossingIndex v (e x) = crossingIndex v (e y)) _
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) aIn bIn
  intro x hx
  have off : e x ∉ boundaryTrace v id :=
    fun h => connectedComponentIn_subset _ _ hx ((trace_coordinates e x).mp h)
  have constant := index_locally_constant (u := v) regular off
  exact mem_nhdsWithin_of_mem_nhds ((e.continuous.continuousAt.tendsto.eventually constant).mono
    (fun _ h => h.symm))

/-- La formulación de Jordan que se usa en el corte del artículo. -/
theorem polygonJordan : PolygonJordan := by
  intro n _ size u draw
  obtain ⟨a, ha, b, hb, disj, fa, fb, _⟩ := polygonJordan_two_components size u draw
  exact ⟨a, ha, b, hb, disj, fa, fb⟩

end PlanarWL.Tutte
