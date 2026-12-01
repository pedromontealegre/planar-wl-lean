import PlanarWL.Cycles
import Mathlib.Data.Set.Finite.Lemmas

namespace PlanarWL
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Etiquetas que aparecen en las dos entradas finitas. -/
def palette (G : Graph V) (H : Graph W) : Set StableColor :=
  Set.range (fun t : V × V => profile G t.1 t.2) ∪ Set.range (fun t : W × W => profile H t.1 t.2)

theorem source_in_palette (G : Graph V) (H : Graph W) (x y : V) : profile G x y ∈ palette G H :=
  Or.inl ⟨(x,y),rfl⟩

theorem target_in_palette (G : Graph V) (H : Graph W) (x y : W) : profile H x y ∈ palette G H :=
  Or.inr ⟨(x,y),rfl⟩

theorem exists_profile_code (G : Graph V) (H : Graph W) :
    ∃ code : StableColor → ℕ, Set.InjOn code (palette G H) := by
  classical
  let colors := palette G H
  letI : Fintype colors := ((Set.finite_range _).union (Set.finite_range _)).fintype
  let code (c : StableColor) := if hc : c ∈ colors then ((Fintype.equivFin colors) ⟨c,hc⟩).val else 0
  refine ⟨code,fun c hc d hd eq => ?_⟩
  change c ∈ colors at hc
  change d ∈ colors at hd
  simp only [code,dif_pos hc,dif_pos hd] at eq
  exact congrArg Subtype.val ((Fintype.equivFin colors).injective (Fin.ext eq))

end PlanarWL
