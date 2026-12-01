import PlanarWL.DrawnCycleCut

/-! Enunciado de la descomposición facial de un grafo plano 2-conexo.
Se numeran los vértices de grado dos que subdividen sus aristas.
La demostración se encuentra en el módulo PlanarWL.PlaneFacialCycles. -/

namespace PlanarWL.Tutte

open scoped Classical
variable {B E : Type}

/-- Frontera cíclica de una cara al alternar esquinas y vértices de subdivisión. -/
structure SubdivisionBoundary (K : SimpleGraph (B ⊕ E)) where
  length : ℕ
  two : 2 ≤ length
  corner : ZMod length ↪ B
  middle : ZMod length ↪ E
  incidences : ∀ i, K.Adj (.inr (middle i)) (.inl (corner i)) ∧ K.Adj (.inr (middle i)) (.inl (corner (i+1)))

def SubdivisionBoundary.OnRim {K : SimpleGraph (B ⊕ E)} (face : SubdivisionBoundary K) : B ⊕ E → Prop
  | .inl b => b ∈ Set.range face.corner
  | .inr e => e ∈ Set.range face.middle

/-- Descripción del mapa de un grafo ya dibujado. La región es un lado del
ciclo que la delimita, también cuando se recorre desde otro vértice o en el
orden contrario. Los intermedios tienen grado dos y determinan ambos lados
incidentes del contorno. -/
structure SubdivisionFaceMap (K : SimpleGraph (B ⊕ E)) (p : B ⊕ E → ℝ × ℝ) (m : ℕ) where
  face : Fin m → SubdivisionBoundary K
  region : Fin m → Set (ℝ × ℝ)
  region_injective : Function.Injective region
  twice : ∀ e, (Finset.univ.filter fun f => (face f).OnRim (.inr e)).card = 2
  complete : ∀ z ∉ drawingTrace K p, ∃ f, connectedComponentIn (drawingTrace K p)ᶜ z=region f
  boundary : ∀ f x, p x ∈ frontier (region f) ↔ (face f).OnRim x
  side : ∀ f {l : ℕ} [NeZero l], 3 ≤ l → ∀ u : ZMod l ↪ B ⊕ E,
    (∀ i, K.Adj (u i) (u (i+1))) → (∀ x, x ∈ Set.range u ↔ (face f).OnRim x) →
    ∃ z ∉ drawingTrace K p, region f=connectedComponentIn (drawingTrace K p)ᶜ z ∧
      region f=connectedComponentIn (boundaryTrace p u)ᶜ z

/-- Fórmula de Euler y teorema de los ciclos faciales de un grafo plano
2-conexo, para un multigrafo sin lazos con sus aristas subdivididas una vez.
Cada arista subdividida es incidente a dos caras distintas. Las variables
B y E y el dibujo son arbitrarios (Diestel, §§4.1–4.2). -/
def PlaneSubdivisionFaces : Prop := ∀ {B E : Type} [Fintype B] [Fintype E]
  (K : SimpleGraph (B ⊕ E)) (p : B ⊕ E → ℝ × ℝ), Drawing K p →
  (∀ a b : B, ¬K.Adj (.inl a) (.inl b)) → (∀ e f : E, ¬K.Adj (.inr e) (.inr f)) →
  (∀ e : E, ∃ a b : B, a≠b ∧ ∀ v, K.Adj (.inr e) (.inl v) ↔ v=a ∨ v=b) →
  3 ≤ Fintype.card (B ⊕ E) →
  (∀ D : Finset (B ⊕ E), D.card ≤ 1 → (K.induce {v | v ∉ D}).Preconnected) →
    ∃ m, m + Fintype.card B = Fintype.card E + 2 ∧ Nonempty (SubdivisionFaceMap K p m)

end PlanarWL.Tutte
