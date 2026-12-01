import PlanarWL.FragmentSeparators

/-! Un fragmento de cardinalidad mínima no contiene extremos de ningún
separador de dos vértices si el grafo no tiene vértices de grado dos. -/

namespace PlanarWL
namespace Fragments
open scoped Classical
variable {V : Type*} [Fintype V] {K : SimpleGraph V}

private theorem crosses {A B : Finset V} (avoid : ¬ A ⊆ boundary K B) :
    (A ∩ B).Nonempty ∨ (A ∩ exterior K B).Nonempty := by
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp avoid
  rcases partition K B x with h | h | h
  · exact Or.inl ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
  · exact (out h).elim
  · exact Or.inr ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩

theorem minimal_avoids_separators (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (dense : ∀ x, ¬ DegreeTwo.Bivalent K x) {A : Finset V} (fa : Fragment K A)
    (least : ∀ B, Fragment K B → A.card ≤ B.card) {x : V} (hx : x ∈ A) : x ∉ PairDetection.separatorVertices K := by
  rintro ⟨y,sep⟩
  obtain ⟨B,fb,eqB⟩ := fragment_of_separates pre cut sep
  obtain ⟨a,b,ab,eqA⟩ := Finset.card_eq_two.mp fa.order
  have sepA := separates_of_boundary fa ab eqA
  have row {C : Finset V} (f : Fragment K C) : ¬ C ⊆ boundary K B := eqB ▸ not_subset_separator cut dense f sep
  have col {C : Finset V} (f : Fragment K C) : ¬ C ⊆ boundary K A := eqA ▸ not_subset_separator cut dense f sepA
  have ea := fragment_exterior K pre cut fa
  have eb := fragment_exterior K pre cut fb
  have r₁ := crosses (row fa)
  have r₂ := crosses (row ea)
  have c₁ := crosses (col fb)
  have c₂ := crosses (col eb)
  have inCut : x ∈ boundary K B := by simp [eqB]
  have smaller {Z : Finset V} (fz : Fragment K Z) (xz : x ∉ Z)
      (inside : (A ∩ Z).Nonempty) (outside : (exterior K A ∩ exterior K Z).Nonempty) : False := by
    have sub : A ∩ Z ⊂ A := Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr ⟨x,hx,fun h => xz (Finset.mem_inter.mp h).2⟩
    exact (not_le_of_gt (Finset.card_lt_card sub)) (least _ (uncross K pre cut fa fz inside outside))
  have left (inside : (A ∩ B).Nonempty) (outside : (exterior K A ∩ exterior K B).Nonempty) : False :=
    smaller fb ((mem_boundary K).mp inCut).1 inside outside
  have right (inside : (A ∩ exterior K B).Nonempty) (outside : (exterior K A ∩ B).Nonempty) : False := by
    apply smaller eb (fun h => not_boundary_of_exterior K h inCut) inside
    exact outside.mono (Finset.inter_subset_inter_left (subset_double_exterior K B))
  rw [Finset.inter_comm B A,Finset.inter_comm B (exterior K A)] at c₁
  rw [Finset.inter_comm (exterior K B) A,Finset.inter_comm (exterior K B) (exterior K A)] at c₂
  tauto

/-- Existen dos contactos con el conjunto de todos los extremos de
separadores, tomados desde un vértice exterior a ese conjunto. -/
theorem exists_two_contacts (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (dense : ∀ x, ¬ DegreeTwo.Bivalent K x) (split : ∃ a b, PairDetection.Separates K a b) :
    ∃ x, TerminalSelection.TwoContacts K (PairDetection.separatorVertices K) x := by
  obtain ⟨u,v,sep⟩ := split
  obtain ⟨B,fb,_⟩ := fragment_of_separates pre cut sep
  let choices := Finset.univ.filter (Fragment K)
  have mem (D : Finset V) : D ∈ choices ↔ Fragment K D := by simp [choices]
  obtain ⟨A,ha,minimal⟩ := Finset.exists_min_image choices Finset.card ⟨B,(mem B).mpr fb⟩
  have fa := (mem A).mp ha
  have least (D : Finset V) (f : Fragment K D) := minimal D ((mem D).mpr f)
  obtain ⟨x,hx⟩ := fa.inside
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp fa.order
  have sepAB := separates_of_boundary fa ab eq
  let R := PairDetection.separatorVertices K
  let l : R := ⟨a,b,sepAB⟩
  let r : R := ⟨b,a,sepAB.symm⟩
  have lr : l ≠ r := fun h => ab (congrArg Subtype.val h)
  have bd {t : V} : t ∈ boundary K A ↔ t = a ∨ t = b := by simp [eq]
  have bdR (t : V) (h : t ∈ boundary K A) : t ∈ R := (bd.mp h).elim (fun e => e ▸ l.property) (fun e => e ▸ r.property)
  have clean (z : V) (h : z ∈ A) : z ∉ R := minimal_avoids_separators pre cut dense fa least h
  let z : (Rᶜ : Set V) := ⟨x,clean x hx⟩
  have endpoints (t : V) (hit : HitWalk K (· ∈ R) t x) : t = a ∨ t = b := by
    obtain ⟨ht,w,p,edge⟩ := (hitWalk_iff_contact z.property).mp hit
    have inside := stays_after_boundary K A R bdR hx p
    exact bd.mp ((mem_boundary K).mpr ⟨fun h => clean t h ht,w,inside,edge⟩)
  obtain ⟨l',hl,hitL⟩ := DegreeTwo.hit_away cut r l lr.symm z
  obtain ⟨r',hr,hitR⟩ := DegreeTwo.hit_away cut l r lr z
  have el := (endpoints l' hitL).resolve_right (fun h => hl (Subtype.ext h))
  have er := (endpoints r' hitR).resolve_left (fun h => hr (Subtype.ext h))
  have leftHit : HitWalk K (· ∈ R) a x := el ▸ hitL
  have rightHit : HitWalk K (· ∈ R) b x := er ▸ hitR
  exact ⟨x,z.property,l,r,lr,fun t => ⟨endpoints t,fun choice => choice.elim
    (fun h => h ▸ leftHit) (fun h => h ▸ rightHit)⟩⟩

end Fragments
end PlanarWL
