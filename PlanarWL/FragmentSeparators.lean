import PlanarWL.Fragments

namespace PlanarWL
namespace Fragments
open scoped Classical
variable {V : Type*} [Fintype V] {K : SimpleGraph V}

theorem separates_of_boundary {A : Finset V} (frag : Fragment K A) {a b : V} (ab : a ≠ b)
    (bd : boundary K A = {a,b}) : PairDetection.Separates K a b := by
  let D : Set V := {a,b}
  have same (v : V) : v ∈ boundary K A ↔ v ∈ D := by simp [D,bd]
  obtain ⟨x,hx⟩ := frag.inside
  obtain ⟨y,hy⟩ := frag.outside
  refine ⟨ab,fun pre => exterior_not_mem K hy (stays_after_boundary K A D (fun v h => (same v).mp h)
    (x := ⟨x,(same x).not.mp (not_boundary_of_mem K hx)⟩)
    (y := ⟨y,(same y).not.mp (not_boundary_of_exterior K hy)⟩) hx (pre _ _))⟩

theorem fragment_of_separates (pre : K.Preconnected) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    {a b : V} (sep : PairDetection.Separates K a b) : ∃ B : Finset V, Fragment K B ∧ boundary K B = {a,b} := by
  let D : Set V := {a,b}
  let J := K.induce Dᶜ
  have fail : ¬ ∀ x y, J.Reachable x y := sep.2
  obtain ⟨x,y,apart⟩ := not_forall.mp fail |>.imp (fun _ h => not_forall.mp h)
  let B := Finset.univ.filter fun v => ∃ hv : v ∉ D, J.Reachable x ⟨v,hv⟩
  have mem (v : V) : v ∈ B ↔ ∃ hv : v ∉ D, J.Reachable x ⟨v,hv⟩ := by simp [B]
  have sub : boundary K B ⊆ ({a,b} : Finset V) := by
    intro v hv
    obtain ⟨outside,u,hu,uv⟩ := (mem_boundary K).mp hv
    obtain ⟨ou,path⟩ := (mem u).mp hu
    by_contra h
    have ov : v ∉ D := by simpa [D] using h
    exact outside ((mem v).mpr ⟨ov,path.trans (SimpleGraph.Adj.reachable (show J.Adj ⟨u,ou⟩ ⟨v,ov⟩ from uv))⟩)
  have hy : y.val ∈ exterior K B := by
    rcases partition K B y.val with h | h | h
    · exact (apart ((mem _).mp h).choose_spec).elim
    · exact (y.property (show y.val ∈ D by simpa [D] using sub h)).elim
    · exact h
  have nonempty : B.Nonempty := ⟨x.val,(mem _).mpr ⟨x.property,.refl _⟩⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair sep.1]; exact boundary_two_le K pre cut nonempty ⟨y,hy⟩)
  exact ⟨B,⟨nonempty,⟨y,hy⟩,eq ▸ Finset.card_pair sep.1⟩,eq⟩

private theorem reach_avoids_side {A : Finset V} {u p : V} (hu : u ∉ A) (hp : p ∉ A)
    (path : HitWalk K (· ∈ boundary K A) p u) : (K.induce (↑A : Set V)ᶜ).Reachable ⟨u,hu⟩ ⟨p,hp⟩ := by
  induction path with
  | finish _ => exact .refl _
  | @step x y unmarked xy _ ih =>
    have hy : y ∉ A := fun h => unmarked ((mem_boundary K).mpr ⟨hu,y,h,xy.symm⟩)
    exact (SimpleGraph.Adj.reachable (show (K.induce (↑A : Set V)ᶜ).Adj ⟨x,hu⟩ ⟨y,hy⟩ from xy)).trans (ih hy)

/-- Borrar un lado completo de una separación de orden dos deja conexo
por caminos el resto. Cada componente del otro lado alcanza ambos extremos. -/
theorem delete_side_preconnected (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected) {A : Finset V}
    (frag : Fragment K A) : (K.induce (↑A : Set V)ᶜ).Preconnected := by
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp frag.order
  let S : Set V := ↑(boundary K A)
  have mem (v : V) : v ∈ S ↔ v = a ∨ v = b := by simp [S,eq]
  let l : S := ⟨a,(mem _).mpr (Or.inl rfl)⟩
  let r : S := ⟨b,(mem _).mpr (Or.inr rfl)⟩
  have lr : l ≠ r := fun h => ne (congrArg Subtype.val h)
  have la := ((mem_boundary K).mp l.property).1
  have rb := ((mem_boundary K).mp r.property).1
  let J := K.induce (↑A : Set V)ᶜ
  let al : {t : V // t ∉ A} := ⟨a,la⟩
  let ar : {t : V // t ∉ A} := ⟨b,rb⟩
  have hits (w : (Sᶜ : Set V)) : HitWalk K (· ∈ S) a w ∧ HitWalk K (· ∈ S) b w := by
    obtain ⟨c,hc,path⟩ := DegreeTwo.hit_away cut r l lr.symm w
    obtain ⟨d,hd,path'⟩ := DegreeTwo.hit_away cut l r lr w
    have ca := ((mem _).mp c.property).resolve_right (fun h => hc (Subtype.ext h))
    have db := ((mem _).mp d.property).resolve_left (fun h => hd (Subtype.ext h))
    exact ⟨ca ▸ path,db ▸ path'⟩
  obtain ⟨z,hz⟩ := frag.outside
  obtain ⟨za,zb⟩ := hits ⟨z,not_boundary_of_exterior K hz⟩
  have ab : J.Reachable al ar :=
    (reach_avoids_side (exterior_not_mem K hz) la za).symm.trans (reach_avoids_side (exterior_not_mem K hz) rb zb)
  have conn (v : {t : V // t ∉ A}) : J.Reachable al v := by
    by_cases hv : v.val ∈ S
    · rcases (mem v).mp hv with h | h
      · exact (Subtype.ext h : v = al) ▸ .refl _
      · exact (Subtype.ext h : v = ar) ▸ ab
    · exact (reach_avoids_side v.property la (hits ⟨v.val,hv⟩).1).symm
  exact fun x y => (conn x).symm.trans (conn y)

theorem two_le_fragment (dense : ∀ x, ¬ DegreeTwo.Bivalent K x) {A : Finset V}
    (frag : Fragment K A) : 2 ≤ A.card := by
  obtain ⟨x,hx⟩ := frag.inside
  by_contra! small
  have one : A.card = 1 := by have := Finset.card_pos.mpr ⟨x,hx⟩; omega
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp frag.order
  exact dense z ⟨a,b,ne,fun y => by
    have h := congrArg (fun F : Finset V => y ∈ F) eq
    simpa [mem_boundary,K.adj_comm z y,show (y ≠ z ∧ K.Adj y z) ↔ K.Adj y z from ⟨And.right,fun e => ⟨e.ne,e⟩⟩] using Iff.of_eq h⟩

theorem not_subset_separator (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (dense : ∀ x, ¬ DegreeTwo.Bivalent K x) {A : Finset V} (frag : Fragment K A)
    {a b : V} (sep : PairDetection.Separates K a b) : ¬ A ⊆ ({a,b} : Finset V) := by
  intro sub
  have equal := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair sep.1]; exact two_le_fragment dense frag)
  have sets : (↑A : Set V) = {a,b} := by simp [equal]
  exact sep.2 (sets ▸ delete_side_preconnected cut frag)

end Fragments
end PlanarWL
