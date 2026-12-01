import PlanarWL.TerminalConnectivity
import PlanarWL.MinorModel

/-! Modelos de menor para los torsos. Los conjuntos de contracción son
explícitos, conexos y dos a dos disjuntos. -/

namespace PlanarWL
open scoped Classical

namespace TwoBoundary
variable {V : Type*} {K : SimpleGraph V} {S : Set V}

private def branchFor (P : (K.induce Sᶜ).ConnectedComponent → Piece K S) (a : S) : Set V :=
  {v | v = a.val ∨ ∃ h : v ∉ S, (P ((K.induce Sᶜ).connectedComponentMk ⟨v,h⟩)).left = a}

private def branchInclusion (P : (K.induce Sᶜ).ConnectedComponent → Piece K S) (C : (K.induce Sᶜ).ConnectedComponent) :
    ((K.induce Sᶜ).induce C.supp) →g (K.induce (branchFor P (P C).left)) where
  toFun x := ⟨x.val.val,Or.inr ⟨x.val.property,congrArg (fun c => (P c).left) x.property⟩⟩
  map_rel' h := h

private theorem branches_connected (P : (K.induce Sᶜ).ConnectedComponent → Piece K S) (covers : ∀ C, (P C).comp = C)
    (a : S) : (K.induce (branchFor P a)).Connected := by
  have walk (v : V) (out : v ∉ S) (i : S) (owner : (P ((K.induce Sᶜ).connectedComponentMk ⟨v,out⟩)).left = i) :
      (K.induce (branchFor P i)).Reachable ⟨i,Or.inl rfl⟩ ⟨v,Or.inr ⟨out,owner⟩⟩ := by
    subst i
    let x : (Sᶜ : Set V) := ⟨v,out⟩
    let C := (K.induce Sᶜ).connectedComponentMk x
    have inside : (P C).Inside v := ⟨out,(covers C).symm⟩
    obtain ⟨_,y,path,adj⟩ := (hitWalk_iff_contact out).mp (((P C).firstHits inside (P C).left).mpr (Or.inl rfl))
    let z : C.supp := ⟨y,(SimpleGraph.ConnectedComponent.sound path).symm⟩
    let w : C.supp := ⟨x,rfl⟩
    have start : (K.induce (branchFor P (P C).left)).Adj ⟨(P C).left,Or.inl rfl⟩ (branchInclusion P C z) := adj.symm
    exact start.reachable.trans ((C.connected_induce_supp.preconnected z w).map (branchInclusion P C))
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,Or.inl rfl⟩,fun v => ?_⟩
  rcases v.property with h | ⟨out,owner⟩
  · exact (Subtype.ext h : v = ⟨a,Or.inl rfl⟩) ▸ .refl _
  · exact walk v out a owner

private theorem branch_edges (P : (K.induce Sᶜ).ConnectedComponent → Piece K S) (covers : ∀ C, (P C).comp = C)
    (a b : S) (adj : (ContactTorso.graph K S).Adj a b) :
    ∃ x ∈ branchFor P a, ∃ y ∈ branchFor P b, K.Adj x y := by
  rcases adj with ⟨ne,edge | ⟨x,y,ax,path,yb⟩⟩
  · exact ⟨a,Or.inl rfl,b,Or.inl rfl,edge⟩
  · let C := (K.induce Sᶜ).connectedComponentMk x
    have cy : (K.induce Sᶜ).connectedComponentMk y = C := (SimpleGraph.ConnectedComponent.sound path).symm
    have ix : (P C).Inside x.val := ⟨x.property,(covers C).symm⟩
    have iy : (P C).Inside y.val := ⟨y.property,cy.trans (covers C).symm⟩
    have la := ((P C).firstHits ix a).mp (.step x.property ax.symm (.finish a.property))
    have lb := ((P C).firstHits iy b).mp (.step y.property yb (.finish b.property))
    rcases la with al | ar
    · exact ⟨y,Or.inr ⟨y.property,(congrArg (fun c => (P c).left) cy).trans (Subtype.ext al.symm)⟩,b,Or.inl rfl,yb⟩
    · have bl := lb.resolve_right (fun br => ne (Subtype.ext (ar.trans br.symm)))
      exact ⟨a,Or.inl rfl,x,Or.inr ⟨x.property,Subtype.ext bl.symm⟩,ax⟩

def torsoMinor (P : (K.induce Sᶜ).ConnectedComponent → Piece K S) (covers : ∀ C, (P C).comp = C) :
    MinorModel (ContactTorso.graph K S) K where
  branch := branchFor P
  connected := branches_connected P covers
  disjoint a b ne := Set.disjoint_left.mpr (by
    rintro x (ha | ⟨oa,sa⟩) (hb | ⟨ob,sb⟩)
    · exact ne (Subtype.ext (ha.symm.trans hb))
    · exact ob (ha ▸ a.property)
    · exact oa (hb ▸ b.property)
    · exact ne (sa.symm.trans sb))
  edge := branch_edges P covers

private theorem exterior_part (P : Piece K S) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (C : (K.induce P.domᶜ).ConnectedComponent) :
    ∃ Q : Piece K P.dom, Q.comp = C ∧ Q.left = P.leftVertex ∧ Q.right = P.rightVertex := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have lr : P.leftVertex ≠ P.rightVertex := fun h => P.distinct (congrArg (fun t : P.dom => t.val) h)
  have pin {t : V} (hit : HitWalk K (· ∈ P.dom) t x.val) : P.Pins t := by
    obtain ⟨ht,v,_,edge⟩ := (hitWalk_iff_contact x.property).mp hit
    exact ht.resolve_left (fun h => v.property (P.neighbor_mem h edge.symm))
  obtain ⟨l,nr,hit₁⟩ := DegreeTwo.hit_away cut P.rightVertex P.leftVertex lr.symm x
  obtain ⟨r,nl,hit₂⟩ := DegreeTwo.hit_away cut P.leftVertex P.rightVertex lr x
  have la := (pin hit₁).resolve_right (fun h => nr (Subtype.ext h))
  have rb := (pin hit₂).resolve_left (fun h => nl (Subtype.ext h))
  have ha : HitWalk K (· ∈ P.dom) P.left.val x.val := la ▸ hit₁
  have hb : HitWalk K (· ∈ P.dom) P.right.val x.val := rb ▸ hit₂
  let Q := pieceAt C ⟨x,hx⟩ P.leftVertex P.rightVertex P.distinct (fun _ =>
    ⟨pin,fun h => h.elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)⟩)
  exact ⟨Q,rfl,rfl,rfl⟩

theorem augmented_minor (P : Piece K S) (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (outside : ∃ v, v ∉ P.dom) : Nonempty (MinorModel P.augmented K) := by
  choose Q covers left right using exterior_part P cut
  obtain ⟨v,hv⟩ := outside
  let C := (K.induce P.domᶜ).connectedComponentMk ⟨v,hv⟩
  have link := linked_pins (G := uncolored K) (Q C)
  rw [left,right] at link
  have eq : ContactTorso.graph K P.dom = P.augmented := by
    apply le_antisymm (TerminalSelection.trace_le_augmented P)
    rintro u w (edge | ⟨ne,hu,hw⟩)
    · exact ⟨fun h => edge.ne (congrArg Subtype.val h),Or.inl edge⟩
    · have pu := u.property.resolve_left (fun h => h.choose hu)
      have pw := w.property.resolve_left (fun h => h.choose hw)
      rcases pu with l | r <;> rcases pw with l' | r'
      · exact (ne (Subtype.ext (l.trans l'.symm))).elim
      · exact (Subtype.ext l : u = P.leftVertex) ▸ (Subtype.ext r' : w = P.rightVertex) ▸ link
      · exact (Subtype.ext r : u = P.rightVertex) ▸ (Subtype.ext l' : w = P.leftVertex) ▸ link.symm
      · exact (ne (Subtype.ext (r.trans r'.symm))).elim
  exact ⟨eq ▸ torsoMinor Q covers⟩

theorem outside_of_clean (P : Piece K S) {a b : V} (sep : PairDetection.Separates K a b)
    (clean : ∀ v, P.Inside v → v ∉ PairDetection.separatorVertices K) : ∃ v, v ∉ P.dom := by
  by_contra! full
  have pa := (full a).resolve_left (fun h => clean a h ⟨b,sep⟩)
  have pb := (full b).resolve_left (fun h => clean b h ⟨a,sep.symm⟩)
  have members (z : V) : P.Pins z ↔ z = a ∨ z = b := by
    rcases pa with al | ar <;> rcases pb with bl | br
    · exact (sep.1 (al.trans bl.symm)).elim
    · rw [al,br]; rfl
    · rw [ar,bl]; exact or_comm
    · exact (sep.1 (ar.trans br.symm)).elim
  let D : Set V := {a,b}
  have avoid (t : P.comp.supp) : t.val.val ∉ D := by
    intro h
    exact t.val.property (P.pin_mem ((members _).mpr (by simpa only [D,Set.mem_insert_iff,Set.mem_singleton_iff] using h)))
  let inc : ((K.induce Sᶜ).induce P.comp.supp) →g (K.induce Dᶜ) := ⟨fun t => ⟨t.val.val,avoid t⟩,fun h => h⟩
  apply sep.2
  intro x y
  have inside (v : (Dᶜ : Set V)) : P.Inside v.val := (full v.val).resolve_right (fun h => v.property ((members _).mp h))
  exact (P.comp.connected_induce_supp.preconnected ⟨⟨x.val,(inside x).choose⟩,(inside x).choose_spec⟩
    ⟨⟨y.val,(inside y).choose⟩,(inside y).choose_spec⟩).map inc

theorem selected_members_of_minor_closed {M : {I : Type} → SimpleGraph I → Prop} (closed : MinorClosed M) :
    TerminalSelection.SelectedMembers M := by
  intro I fi A source _ cut sep
  let R := PairDetection.separatorVertices A
  let S := TerminalSelection.retained A R
  choose P covers _ _ using fun C : (A.induce Sᶜ).ConnectedComponent => TerminalSelection.selected_part C
  refine ⟨closed _ A source (torsoMinor P covers),fun Q => ?_⟩
  obtain ⟨a,b,h⟩ := sep
  have outside := outside_of_clean Q h (fun _ i hr => i.choose (TerminalSelection.subset_retained hr))
  exact closed _ A source (augmented_minor Q (fun z => not_not.mp (cut z)) outside).some

theorem selected_drawings_of_minor_closure (minor : PlanarMinorClosure) : TerminalSelection.SelectedDrawings :=
  selected_members_of_minor_closed minor

end TwoBoundary
end PlanarWL
