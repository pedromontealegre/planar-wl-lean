import PlanarWL.ContactSeparation
import PlanarWL.MinorModel

/-! El menor de la sección 3 se obtiene contrayendo las tres componentes
y conservando tres clavos como vértices unitarios de la otra orilla. -/

namespace PlanarWL

abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

theorem contact_minor {V : Type*} {J : SimpleGraph V} (model : HasK33ContactModel J) :
    Nonempty (MinorModel K33 J) := by
  classical
  obtain ⟨A,B,C,P,hA,hB,hC,hAB,hAC,hBC,three,touches⟩ := model
  let side : Fin 3 → Set V := ![A,B,C]
  have con (i : Fin 3) : (J.induce (side i)).Connected := by fin_cases i <;> assumption
  have dis (i j : Fin 3) (ne : i ≠ j) : Disjoint (side i) (side j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption | symm; assumption
  obtain ⟨choose⟩ : Nonempty (Fin 3 ↪ P) := Function.Embedding.nonempty_of_card_le (by simpa using three)
  let pin (i : Fin 3) := (choose i).val
  have hit (i j : Fin 3) : pin j ∈ contacts J (side i) := by
    obtain ⟨ha,hb,hc⟩ := touches (pin j) (choose j).property
    fin_cases i <;> assumption
  have cross (i j : Fin 3) : Disjoint (side i) {pin j} := Set.disjoint_singleton_right.mpr (hit i j).1
  let branch : Fin 3 ⊕ Fin 3 → Set V := Sum.elim side (fun i => {pin i})
  have edge (i j : Fin 3) : ∃ u ∈ side i, J.Adj u (pin j) := (hit i j).2
  refine ⟨⟨branch,?_,?_,?_⟩⟩
  · rintro (i | j)
    · exact con i
    · let x : branch (.inr j) := ⟨pin j,rfl⟩
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      exact ⟨x,fun y => (show x = y from Subtype.ext (Set.mem_singleton_iff.mp y.property).symm) ▸ .refl _⟩
  · rintro (i | i) (j | j) ne
    · exact dis _ _ (fun h => ne (congrArg Sum.inl h))
    · exact cross i j
    · exact (cross j i).symm
    · apply Set.disjoint_singleton_right.mpr
      exact fun h => ne (congrArg Sum.inr (choose.injective (Subtype.ext (Set.mem_singleton_iff.mp h).symm)))
  · rintro (i | i) (j | j) adj
    · simp [K33,completeBipartiteGraph] at adj
    · obtain ⟨u,hu,e⟩ := edge i j
      exact ⟨u,hu,pin j,rfl,e⟩
    · obtain ⟨u,hu,e⟩ := edge j i
      exact ⟨pin i,rfl,u,hu,e.symm⟩
    · simp [K33,completeBipartiteGraph] at adj

/-- Exclusión del menor bipartito completo en cada entrada planar. -/
def ForbidsK33Minor : Prop := ∀ {V : Type} [Fintype V] (J : SimpleGraph V),
  Planar J → ¬ Nonempty (MinorModel K33 J)

theorem forbidsK33_of_minor_closure (closure : PlanarMinorClosure) (nonplanar : ¬ Planar K33) :
    ForbidsK33Minor := fun J planar ⟨m⟩ => nonplanar (closure K33 J planar m)

end PlanarWL
