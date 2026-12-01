import PlanarWL.TerminalReduction

/-! Selección simultánea de componentes con exactamente dos contactos
respecto de un conjunto visible. La selección se reconoce por colores diagonales. -/

namespace PlanarWL
namespace TerminalSelection
open scoped Classical
open PairGluing TwoBoundary
variable {V W : Type*} {K : SimpleGraph V} {R : Set V}

def TwoContacts (K : SimpleGraph V) (R : Set V) (x : V) : Prop :=
  x ∉ R ∧ ∃ a b : R, a ≠ b ∧ ∀ t, HitWalk K (· ∈ R) t x ↔ t = a.val ∨ t = b.val

def retained (K : SimpleGraph V) (R : Set V) : Set V := {x | ¬ TwoContacts K R x}

theorem subset_retained : R ⊆ retained K R := fun _ h two => two.1 h

private theorem contacts_transfer [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {T : Set W}
    (mark : MarkedTogether G H R T) {x : V} {u : W} (diag : profile G x x = profile H u u)
    (contacts : TwoContacts G.graph R x) : TwoContacts H.graph T u := by
  obtain ⟨outside,a,b,ne,hits⟩ := contacts
  obtain ⟨f,hf⟩ := match_witnesses diag
  let k := f.subtypeEquiv (p := (· ∈ R)) (q := (· ∈ T)) fun z => mark (profile_right_endpoint (hf z).1)
  refine ⟨(mark diag).not.mp outside,k a,k b,k.injective.ne ne,fun z => ?_⟩
  obtain ⟨v,rfl⟩ := f.surjective z
  change HitWalk H.graph (· ∈ T) (f v) u ↔ f v = f a ∨ f v = f b
  rw [← PairDetection.firstHit_agrees mark (hf v).1,hits]
  simp

theorem retained_marked [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {T : Set W}
    (mark : MarkedTogether G H R T) : MarkedTogether G H (retained G.graph R) (retained H.graph T) := by
  intro x u h
  exact not_congr ⟨contacts_transfer mark h,contacts_transfer (fun {_ _} p => (mark p.symm).symm) h.symm⟩

private theorem reaches_selected {x v : (Rᶜ : Set V)} (hx : TwoContacts K R x) (path : (K.induce Rᶜ).Reachable x v) :
    TwoContacts K R v := by
  obtain ⟨_,a,b,ne,hits⟩ := hx
  exact ⟨v.property,a,b,ne,fun t => (hits_congr path t).symm.trans (hits t)⟩

private theorem retained_hits {x : V} (hx : TwoContacts K R x) (t : V) :
    HitWalk K (· ∈ retained K R) t x ↔ HitWalk K (· ∈ R) t x := by
  let S := retained K R
  let z : (Rᶜ : Set V) := ⟨x,hx.1⟩
  let z' : (Sᶜ : Set V) := ⟨x,not_not.mpr hx⟩
  let inc : (K.induce Sᶜ) →g (K.induce Rᶜ) :=
    ⟨fun v => ⟨v.val,fun h => v.property (subset_retained h)⟩,fun h => h⟩
  rw [hitWalk_iff_contact (F := (· ∈ S)) z'.property,hitWalk_iff_contact z.property]
  constructor
  · rintro ⟨ht,v,path,edge⟩
    have pre : (K.induce Rᶜ).Reachable z (inc v) := path.map inc
    refine ⟨?_,inc v,pre,edge⟩
    by_contra hr
    exact ht (reaches_selected hx (pre.trans (SimpleGraph.Adj.reachable
      (show (K.induce Rᶜ).Adj (inc v) ⟨t,hr⟩ from edge))))
  · rintro ⟨ht,v,path,edge⟩
    have stay {w : (Rᶜ : Set V)} (p : Relation.ReflTransGen (K.induce Rᶜ).Adj z w) :
        ∃ h : w.val ∉ S, (K.induce Sᶜ).Reachable z' ⟨w.val,h⟩ := by
      induction p with
      | refl => exact ⟨z'.property,.refl _⟩
      | @tail u w previous uw ih =>
        obtain ⟨hu,reach⟩ := ih
        have hw : w.val ∉ S := not_not.mpr (reaches_selected hx (((K.induce Rᶜ).reachable_iff_reflTransGen _ _).mpr
          (previous.tail uw)))
        exact ⟨hw,reach.trans (SimpleGraph.Adj.reachable
          (show (K.induce Sᶜ).Adj ⟨u.val,hu⟩ ⟨w.val,hw⟩ from uw))⟩
    obtain ⟨hv,reach⟩ := stay (((K.induce Rᶜ).reachable_iff_reflTransGen _ _).mp path)
    exact ⟨subset_retained ht,⟨v.val,hv⟩,reach,edge⟩

theorem selected_part (C : (K.induce (retained K R)ᶜ).ConnectedComponent) :
    ∃ P : Piece K (retained K R), P.comp = C ∧ P.left.val ∈ R ∧ P.right.val ∈ R := by
  obtain ⟨z,hz⟩ := C.nonempty_supp
  have two : TwoContacts K R z.val := not_not.mp z.property
  obtain ⟨outside,a,b,ne,hits⟩ := two
  let l : retained K R := ⟨a.val,subset_retained a.property⟩
  let r : retained K R := ⟨b.val,subset_retained b.property⟩
  let P := pieceAt C ⟨z,hz⟩ l r (fun h => ne (Subtype.ext h)) fun t =>
    (retained_hits (show TwoContacts K R z.val from ⟨outside,a,b,ne,hits⟩) t).trans (hits t)
  exact ⟨P,rfl,a.property,b.property⟩

end TerminalSelection
end PlanarWL
