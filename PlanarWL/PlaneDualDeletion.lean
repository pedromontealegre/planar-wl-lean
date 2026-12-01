import PlanarWL.PlaneFaceCycles

/-! Dualidad entre borrado y contracción en un mapa plano conexo. Cada
arista del multigrafo se representa por un camino con un intermedio. -/

namespace PlanarWL.Tutte

open scoped Classical

/-- Dos caras se fusionan al borrar aristas si sus vértices duales están
conectados por aristas borradas. Se enuncia la implicación que se usa.
El subgrafo retenido es conexo y contiene todos los vértices originales.
Véase T. Biedl, *Graph-Theoretic Algorithms*, lema 11.6. -/
def PlaneDualDeletion : Prop := ∀ {B E F : Type} [Fintype B] [Fintype E] [Fintype F]
    (K : SimpleGraph (B ⊕ E)) (p : B ⊕ E → ℝ × ℝ), Drawing K p →
    (∀ a b : B, ¬K.Adj (.inl a) (.inl b)) → (∀ e f : E, ¬K.Adj (.inr e) (.inr f)) →
    (∀ e : E, ∃ a b : B, a≠b ∧ ∀ v, K.Adj (.inr e) (.inl v) ↔ v=a ∨ v=b) →
    ∀ {m} (map : SubdivisionFaceMap K p m) (keep : F ↪ E) (J : SimpleGraph (B ⊕ F)),
    J.Preconnected → (∀ x y, J.Adj x y ↔ K.Adj (Sum.map id keep x) (Sum.map id keep y)) →
    let T := drawingTrace J (p ∘ Sum.map id keep)
    ∀ i j z w, z ∈ map.region i → w ∈ map.region j →
      connectedComponentIn Tᶜ z = connectedComponentIn Tᶜ w →
        Relation.ReflTransGen (fun a b => ∃ e ∉ Set.range keep,
          (map.face a).OnRim (.inr e) ∧ (map.face b).OnRim (.inr e)) i j

end PlanarWL.Tutte
