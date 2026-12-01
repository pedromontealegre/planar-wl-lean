import PlanarWL.TutteDisks

/-! La hipótesis de conectividad interna y la ecuación de resortes que
aparecen en la versión plana del teorema de Tutte (Kleist et al., §4).
El artículo construye un anillo 3-conexo. Aquí se verifica que satisface
las hipótesis de esa versión para el disco original. -/

namespace PlanarWL.Tutte

open scoped Classical

variable {X I : Type*} [Fintype X] {n : ℕ} [NeZero n]

/-- Después de una separación por dos vértices, ambos están en el ciclo
exterior y toda componente superviviente contiene un vértice de ese ciclo.
En particular, quitar cero o un vértice deja un grafo conexo. -/
def InternallyThreeConnected (J : SimpleGraph X) (c : I ↪ X) : Prop :=
  3 ≤ Fintype.card X ∧ ∀ D : Finset X, D.card ≤ 2 →
    (J.induce {v | v ∉ D}).Preconnected ∨
      (D.card = 2 ∧ (∀ v ∈ D, v ∈ Set.range c) ∧ ∀ x : {v // v ∉ D},
        ∃ (i : I) (hi : c i ∉ D), (J.induce {v | v ∉ D}).Reachable x ⟨c i,hi⟩)

private theorem reaches_rim_of_collar [Fintype I] [Nonempty I]
    (J : SimpleGraph X) (K : SimpleGraph I) (c : I ↪ X) (three : ThreeConnected (collarGraph J K c))
    (D : Finset X) (small : D.card ≤ 2) (x : {v // v ∉ D}) :
    ∃ (i : I) (hi : c i ∉ D), (J.induce {v | v ∉ D}).Reachable x ⟨c i,hi⟩ := by
  classical
  let inc : X ↪ X ⊕ I := ⟨Sum.inl,Sum.inl_injective⟩
  let removed := D.map inc
  have mem (v : X) : inc v ∈ removed ↔ v ∈ D := Finset.mem_map' inc
  let left (v : {w // w ∉ D}) : {z // z ∉ removed} := ⟨inc v,v.property ∘ (mem v).mp⟩
  let i₀ : I := Classical.arbitrary I
  have alive : Sum.inr i₀ ∉ removed := by simp [removed,inc]
  let dest : {z // z ∉ removed} := ⟨Sum.inr i₀,alive⟩
  let A := (collarGraph J K c).induce {z | z ∉ removed}
  let B := J.induce {v | v ∉ D}
  let found := ∃ (i : I) (hi : c i ∉ D), B.Reachable x ⟨c i,hi⟩
  have track (y : {z // z ∉ removed}) (path : Relation.ReflTransGen A.Adj (left x) y) :
      found ∨ ∃ v : {w // w ∉ D}, left v = y ∧ B.Reachable x v := by
    induction path with
    | refl => exact Or.inr ⟨x,rfl,.refl _⟩
    | @tail a b _ edge ih =>
      rcases ih with done | ⟨v,rfl,reach⟩
      · exact Or.inl done
      obtain ⟨w | i,hw⟩ := b
      · let u : {t // t ∉ D} := ⟨w,hw ∘ (mem w).mpr⟩
        exact Or.inr ⟨u,rfl,reach.trans (SimpleGraph.Adj.reachable (show B.Adj v u from edge))⟩
      · have atPin : v.val = c i := edge
        exact Or.inl ⟨i,atPin ▸ v.property,by simpa only [← atPin] using reach⟩
  have path := three.2 removed (by simpa [removed] using small) (left x) dest
  rcases track dest ((A.reachable_iff_reflTransGen _ _).mp path) with done | ⟨v,eq,_⟩
  · exact done
  · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val eq))

theorem internal_of_collar (size : 3 ≤ n) (J : SimpleGraph X) (c : ZMod n ↪ X)
    (K : SimpleGraph (ZMod n)) (steps : ∀ i, K.Adj i (i+1))
    (rim : ∀ i j, K.Adj i j → J.Adj (c i) (c j)) (three : ThreeConnected (collarGraph J K c)) :
    InternallyThreeConnected J c := by
  classical
  have enough : 3 ≤ Fintype.card (ZMod n) := by simpa only [ZMod.card] using size
  refine ⟨enough.trans (Fintype.card_le_of_injective c c.injective),?_⟩
  intro D small
  let lost := Finset.univ.filter fun i => c i ∈ D
  have mem (i : ZMod n) : i ∈ lost ↔ c i ∈ D := by simp [lost]
  have subset : lost.map c ⊆ D := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    exact (mem i).mp hi
  have bound : lost.card ≤ D.card := by simpa using Finset.card_le_card subset
  have escape := reaches_rim_of_collar J K c three D small
  by_cases few : lost.card ≤ 1
  · left
    let hom : (K.induce {i | i ∉ lost}) →g (J.induce {v | v ∉ D}) :=
      ⟨fun i => ⟨c i,i.property ∘ (mem i).mpr⟩,fun {i j} h => rim i j h⟩
    intro x y
    obtain ⟨i,hi,reachX⟩ := escape x
    obtain ⟨j,hj,reachY⟩ := escape y
    have path := (cycle_delete_one size K steps lost few) ⟨i,hi ∘ (mem i).mp⟩ ⟨j,hj ∘ (mem j).mp⟩
    exact reachX.trans ((path.map hom).trans reachY.symm)
  · right
    have eq := Finset.eq_of_subset_of_card_le subset (by simpa using (show D.card ≤ lost.card by omega))
    refine ⟨by omega,?_,escape⟩
    intro v hv
    obtain ⟨i,_,e⟩ := Finset.mem_map.mp (eq.symm ▸ hv : v ∈ lost.map c)
    exact ⟨i,e⟩

/-- Teorema baricéntrico para grafos planos internamente 3-conexos, con
pesos unitarios y polígono exterior regular. La ecuación equivale a que
cada punto interior esté en el promedio de sus vecinos. -/
def BarycentricEmbedding : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ (J : SimpleGraph X) (c : ZMod n ↪ X), (∀ i, J.Adj (c i) (c (i+1))) → OuterCycle J c →
    InternallyThreeConnected J c → ∀ p : X → ℝ × ℝ,
    (∀ i, p (c i) = Complex.equivRealProdLm (ZMod.stdAddChar i)) →
    (∀ x ∉ Set.range c, (J.degree x : ℝ) • p x = ∑ y ∈ J.neighborFinset x, p y) → Drawing J p

theorem degree_smul_of_transition (J : SimpleGraph X) (p : X → ℝ × ℝ) (x : X)
    (mean : p x = ∑ y, transition (uncolored J) x y • p y) :
    (J.degree x : ℝ) • p x = ∑ y ∈ J.neighborFinset x, p y := by
  classical
  have val : valency (uncolored J) x = (J.degree x : ℝ) := by
    simp [valency,indicator,uncolored,← J.card_neighborFinset_eq_degree,J.neighborFinset_eq_filter]
  by_cases zero : J.degree x = 0
  · have empty : J.neighborFinset x = ∅ := Finset.card_eq_zero.mp zero
    simp [zero,empty]
  · have real_ne : (J.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr zero
    conv_lhs => rw [mean,Finset.smul_sum]
    rw [J.neighborFinset_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    simp only [transition,val,if_neg real_ne]
    by_cases edge : J.Adj x y <;>
      simp [real_ne,indicator,uncolored,edge,smul_smul]

/-- La aplicación al disco de la demostración se deduce del teorema
publicado y de las propiedades del anillo y del paseo simple. -/
theorem regularDiskTutte_of_barycentric (tutte : BarycentricEmbedding) : RegularDiskTutte := by
  intro X _ n _ size J c K steps _ rim outer three p pins mean
  exact tutte size J c (fun i => rim _ _ (steps i)) outer (internal_of_collar size J c K steps rim three)
    p pins (fun x off => degree_smul_of_transition J p x (mean x off))

end PlanarWL.Tutte
