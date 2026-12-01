import PlanarWL.TerminalSelection
import PlanarWL.SeriesComponents

/-! Fragmentos mínimos de una separación por dos vértices. La submodularidad
de la vecindad cerrada permite comparar fragmentos que se cruzan. -/

namespace PlanarWL
namespace Fragments
open scoped Classical
variable {V : Type*} [Fintype V] (K : SimpleGraph V)

noncomputable def closed (A : Finset V) := Finset.univ.filter (fun y => y ∈ A ∨ ∃ x ∈ A, K.Adj x y)
noncomputable def boundary (A : Finset V) := closed K A \ A
noncomputable def exterior (A : Finset V) := (closed K A)ᶜ

theorem mem_closed {A : Finset V} {y : V} : y ∈ closed K A ↔ y ∈ A ∨ ∃ x ∈ A, K.Adj x y := by simp [closed]

theorem subset_closed (A : Finset V) : A ⊆ closed K A := fun _ h => (mem_closed K).mpr (Or.inl h)

theorem mem_boundary {A : Finset V} {y : V} : y ∈ boundary K A ↔ y ∉ A ∧ ∃ x ∈ A, K.Adj x y := by
  simp only [boundary,Finset.mem_sdiff,mem_closed]
  tauto

theorem mem_exterior {A : Finset V} {y : V} : y ∈ exterior K A ↔ y ∉ closed K A := Finset.mem_compl

theorem not_boundary_of_mem {A : Finset V} {v : V} (h : v ∈ A) : v ∉ boundary K A := fun b => ((mem_boundary K).mp b).1 h

theorem not_boundary_of_exterior {A : Finset V} {v : V} (h : v ∈ exterior K A) : v ∉ boundary K A :=
  fun b => (mem_exterior K).mp h (Finset.mem_sdiff.mp b).1

theorem exterior_not_mem {A : Finset V} {v : V} (h : v ∈ exterior K A) : v ∉ A :=
  fun b => (mem_exterior K).mp h (subset_closed K A b)

theorem partition (A : Finset V) (v : V) : v ∈ A ∨ v ∈ boundary K A ∨ v ∈ exterior K A := by
  by_cases h : v ∈ A
  · exact Or.inl h
  by_cases c : v ∈ closed K A
  · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨c,h⟩))
  · exact Or.inr (Or.inr ((mem_exterior K).mpr c))

theorem closed_union (A B : Finset V) : closed K (A ∪ B) = closed K A ∪ closed K B := by
  ext x
  simp only [mem_closed,Finset.mem_union]
  aesop

theorem closed_mono {A B : Finset V} (sub : A ⊆ B) : closed K A ⊆ closed K B := by
  intro x hx
  exact (mem_closed K).mpr (((mem_closed K).mp hx).imp (@sub _) (fun ⟨v,h,e⟩ => ⟨v,sub h,e⟩))

theorem boundary_submodular (A B : Finset V) :
    (boundary K (A ∩ B)).card + (boundary K (A ∪ B)).card ≤ (boundary K A).card + (boundary K B).card := by
  have sub : closed K (A ∩ B) ⊆ closed K A ∩ closed K B :=
    Finset.subset_inter (closed_mono K Finset.inter_subset_left) (closed_mono K Finset.inter_subset_right)
  have le := Finset.card_le_card sub
  have cards (D : Finset V) : (boundary K D).card + D.card = (closed K D).card :=
    Finset.card_sdiff_add_card_eq_card (subset_closed K D)
  have h := cards (A ∪ B)
  rw [closed_union] at h
  have ha := cards A
  have hb := cards B
  have hi := cards (A ∩ B)
  have := Finset.card_inter_add_card_union A B
  have := Finset.card_inter_add_card_union (closed K A) (closed K B)
  omega

theorem stays_after_boundary (A : Finset V) (D : Set V) (sub : ∀ v ∈ boundary K A, v ∈ D)
    {x y : (Dᶜ : Set V)} (hx : x.val ∈ A) (path : (K.induce Dᶜ).Reachable x y) : y.val ∈ A := by
  have step {v : (Dᶜ : Set V)} (p : Relation.ReflTransGen (K.induce Dᶜ).Adj x v) : v.val ∈ A := by
    induction p with
    | refl => exact hx
    | @tail u v _ e ih =>
      exact by_contra fun out => v.property (sub v.val ((mem_boundary K).mpr ⟨out,u,ih,e⟩))
  exact step (((K.induce Dᶜ).reachable_iff_reflTransGen _ _).mp path)

theorem boundary_two_le (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    {A : Finset V} (ha : A.Nonempty) (he : (exterior K A).Nonempty) : 2 ≤ (boundary K A).card := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := he
  let D : Set V := ↑(boundary K A)
  have broken : ¬ (K.induce Dᶜ).Preconnected := fun con => exterior_not_mem K hy
    (stays_after_boundary K A D (fun _ h => h) (x := ⟨x,not_boundary_of_mem K hx⟩)
      (y := ⟨y,not_boundary_of_exterior K hy⟩) hx (con _ _))
  by_contra! small
  rcases (show (boundary K A).card = 0 ∨ (boundary K A).card = 1 by omega) with z | o
  · have emp := Finset.card_eq_zero.mp z
    have eq : Dᶜ = Set.univ := by simp [D,emp]
    exact broken (eq ▸ K.induceUnivIso.preconnected_iff.mpr pre)
  · obtain ⟨a,one⟩ := Finset.card_eq_one.mp o
    have eq : Dᶜ = {v | v ≠ a} := by ext; simp [D,one]
    exact broken (eq ▸ cut a)

structure Fragment (A : Finset V) : Prop where
  inside : A.Nonempty
  outside : (exterior K A).Nonempty
  order : (boundary K A).card = 2

theorem exterior_separated {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ exterior K A) : ¬ K.Adj x y :=
  fun e => (mem_exterior K).mp hy ((mem_closed K).mpr (Or.inr ⟨x,hx,e⟩))

theorem boundary_exterior_subset (A : Finset V) : boundary K (exterior K A) ⊆ boundary K A := by
  intro v hv
  obtain ⟨out,u,hu,edge⟩ := (mem_boundary K).mp hv
  rcases partition K A v with ha | hb | hf
  · exact (exterior_separated K ha hu edge.symm).elim
  · exact hb
  · exact (out hf).elim

theorem subset_double_exterior (A : Finset V) : A ⊆ exterior K (exterior K A) := by
  intro v h
  apply (mem_exterior K).mpr
  rintro mem
  rcases (mem_closed K).mp mem with out | ⟨y,hy,edge⟩
  · exact exterior_not_mem K out h
  · exact exterior_separated K h hy edge.symm

theorem fragment_exterior (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    {A : Finset V} (frag : Fragment K A) : Fragment K (exterior K A) := by
  have nonempty := frag.inside.mono (subset_double_exterior K A)
  exact ⟨frag.outside,nonempty,le_antisymm ((Finset.card_le_card (boundary_exterior_subset K A)).trans_eq frag.order)
    (boundary_two_le K pre cut frag.outside nonempty)⟩

theorem uncross (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    {A B : Finset V} (fa : Fragment K A) (fb : Fragment K B) (inside : (A ∩ B).Nonempty)
    (far : (exterior K A ∩ exterior K B).Nonempty) : Fragment K (A ∩ B) := by
  obtain ⟨z,hz⟩ := far
  obtain ⟨za,zb⟩ := Finset.mem_inter.mp hz
  have avoid : z ∈ exterior K (A ∪ B) := by
    rw [mem_exterior,closed_union,Finset.mem_union,not_or]
    exact ⟨(mem_exterior K).mp za,(mem_exterior K).mp zb⟩
  have outside : z ∈ exterior K (A ∩ B) := (mem_exterior K).mpr (fun h => (mem_exterior K).mp za
    (closed_mono K Finset.inter_subset_left h))
  have lower := boundary_two_le K pre cut inside ⟨z,outside⟩
  have lower' := boundary_two_le K pre cut (fa.inside.mono Finset.subset_union_left) ⟨z,avoid⟩
  have sub := boundary_submodular K A B
  rw [fa.order,fb.order] at sub
  exact ⟨inside,⟨z,outside⟩,by omega⟩

end Fragments
end PlanarWL
