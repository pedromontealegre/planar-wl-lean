import PlanarWL.PairSeparatorTheorem
import PlanarWL.TerminalSelection
import PlanarWL.SeriesReduction

/-! Conectividad de la pieza aumentada cuando ningún vértice de su interior
pertenece a un separador de tamaño dos del grafo original. -/

namespace PlanarWL
namespace TerminalSelection
open scoped Classical
open TwoBoundary
variable {V : Type*} {K : SimpleGraph V} {S : Set V}

theorem trace_le_augmented (P : Piece K S) : ContactTorso.graph K P.dom ≤ P.augmented := by
  rintro a b ⟨ne,edge | ⟨v,w,av,_,wb⟩⟩
  · exact Or.inl edge
  · exact Or.inr ⟨ne,P.pin_mem (a.property.resolve_left (fun h => v.property (P.neighbor_mem h av))),
      P.pin_mem (b.property.resolve_left (fun h => w.property (P.neighbor_mem h wb.symm)))⟩

theorem preconnected_restriction (P : Piece K S) (D : Set V) (sub : D ⊆ P.dom) (ok : (K.induce Dᶜ).Preconnected) :
    (P.augmented.induce {v : P.dom | v.val ∉ D}).Preconnected := by
  intro x y
  let f : ((ContactTorso.graph K P.dom).induce {v : P.dom | v.val ∉ D}) →g
      (P.augmented.induce {v : P.dom | v.val ∉ D}) := ⟨id,fun h => trace_le_augmented P h⟩
  exact ((ContactTorso.reachable_iff sub x y).mpr (ok _ _)).map f

private theorem without_pins (P : Piece K S) :
    (P.augmented.induce {z : P.dom | ¬ P.Pins z.val}).Preconnected := by
  let f : ((K.induce Sᶜ).induce P.comp.supp) →g (P.augmented.induce {z : P.dom | ¬ P.Pins z.val}) :=
    ⟨fun t => ⟨⟨t.val.val,Or.inl ⟨t.val.property,t.property⟩⟩,fun pin => t.val.property (P.pin_mem pin)⟩,
      fun h => Or.inl h⟩
  intro x y
  have hx := x.val.property.resolve_right x.property
  have hy := y.val.property.resolve_right y.property
  exact (P.comp.connected_induce_supp.preconnected ⟨⟨x.val.val,hx.choose⟩,hx.choose_spec⟩
    ⟨⟨y.val.val,hy.choose⟩,hy.choose_spec⟩).map f

private theorem no_separation_at (P : Piece K S) (clean : ∀ v, P.Inside v → v ∉ PairDetection.separatorVertices K)
    (a b : P.dom) (ne : a ≠ b) (inside : P.Inside a.val) :
    (P.augmented.induce {x : P.dom | x ≠ a ∧ x ≠ b}).Preconnected := by
  let D : Set V := {a.val,b.val}
  have pre : (K.induce Dᶜ).Preconnected := by
    by_contra h
    exact clean a inside ⟨b.val,fun eq => ne (Subtype.ext eq),h⟩
  have sub : D ⊆ P.dom := by rintro _ (rfl | h); exact a.property; exact h ▸ b.property
  have sets : {x : P.dom | x ≠ a ∧ x ≠ b} = {x : P.dom | x.val ∉ D} := by ext; simp [D,Subtype.ext_iff]
  rw [sets]
  exact preconnected_restriction P D sub pre

private theorem pair_preconnected (P : Piece K S) (clean : ∀ v, P.Inside v → v ∉ PairDetection.separatorVertices K)
    (a b : P.dom) (ne : a ≠ b) : (P.augmented.induce {x : P.dom | x ≠ a ∧ x ≠ b}).Preconnected := by
  rcases a.property with ia | pa
  · exact no_separation_at P clean a b ne ia
  rcases b.property with ib | pb
  · rw [show {x : P.dom | x ≠ a ∧ x ≠ b} = {x | x ≠ b ∧ x ≠ a} by ext; exact and_comm]
    exact no_separation_at P clean b a ne.symm ib
  have side : (a = P.leftVertex ∧ b = P.rightVertex) ∨ (a = P.rightVertex ∧ b = P.leftVertex) := by
    rcases pa with l | r <;> rcases pb with l' | r'
    · exact (ne (Subtype.ext (l.trans l'.symm))).elim
    · exact Or.inl ⟨Subtype.ext l,Subtype.ext r'⟩
    · exact Or.inr ⟨Subtype.ext r,Subtype.ext l'⟩
    · exact (ne (Subtype.ext (r.trans r'.symm))).elim
  have sets : {x : P.dom | x ≠ a ∧ x ≠ b} = {x : P.dom | ¬ P.Pins x.val} := by
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      ext x <;> simp [Piece.Pins,Piece.leftVertex,Piece.rightVertex,Subtype.ext_iff,and_comm]
  rw [sets]
  exact without_pins P

theorem augmented_three_connected [Fintype V] (P : Piece K S) (size : 4 ≤ Fintype.card P.dom)
    (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (clean : ∀ v, P.Inside v → v ∉ PairDetection.separatorVertices K) : ThreeConnected P.augmented := by
  refine ⟨size,fun D small => ?_⟩
  rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 by omega) with z | o | t
  · obtain rfl := Finset.card_eq_zero.mp z
    rw [show {v : P.dom | v ∉ (∅ : Finset P.dom)} = Set.univ by ext; simp]
    exact P.augmented.induceUnivIso.preconnected_iff.mpr (DegreeTwo.augmented_connected P).preconnected
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp o
    have sets : {v : P.dom | v ∉ ({a} : Finset P.dom)} = {v : P.dom | v.val ∉ ({a.val} : Set V)} := by
      ext; simp [Subtype.ext_iff]
    rw [sets]
    exact preconnected_restriction P _ (Set.singleton_subset_iff.mpr a.property) (cut a)
  · obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp t
    rw [show {v : P.dom | v ∉ ({a,b} : Finset P.dom)} = {v | v ≠ a ∧ v ≠ b} by ext; simp]
    exact pair_preconnected P clean a b ne

theorem augmented_size [Fintype V] (P : Piece K S) (pre : K.Preconnected)
    (cut : ∀ a, ¬ CutBlocks.Cut K a) (dense : ∀ v, ¬ DegreeTwo.Bivalent K v) : 4 ≤ Fintype.card P.dom := by
  obtain ⟨z,hz⟩ := P.comp.nonempty_supp
  let x := z.val
  have inside : P.Inside x := ⟨z.property,hz⟩
  have l : x ≠ P.left.val := fun h => inside.choose (h ▸ P.left.property)
  have r : x ≠ P.right.val := fun h => inside.choose (h ▸ P.right.property)
  have three := Finset.card_le_card (Finset.subset_univ ({x,P.left.val,P.right.val} : Finset V))
  simp [l,r,P.distinct] at three
  obtain ⟨a,b,ab,xa,xb⟩ := two_distinct_neighbors three pre cut x
  have more : ∃ c, K.Adj x c ∧ c ≠ a ∧ c ≠ b := by
    by_contra h
    apply dense x
    refine ⟨a,b,ab,fun y => ⟨fun e => ?_,fun t => t.elim (fun eq => eq ▸ xa) (fun eq => eq ▸ xb)⟩⟩
    exact Classical.or_iff_not_imp_left.mpr (fun na => by_contra fun nb => h ⟨y,e,na,nb⟩)
  obtain ⟨c,xc,ca,cb⟩ := more
  let x' : P.dom := ⟨x,Or.inl inside⟩
  let a' : P.dom := ⟨a,P.neighbor_mem inside xa⟩
  let b' : P.dom := ⟨b,P.neighbor_mem inside xb⟩
  let c' : P.dom := ⟨c,P.neighbor_mem inside xc⟩
  have four := Finset.card_le_card (Finset.subset_univ ({x',a',b',c'} : Finset P.dom))
  simpa [x',a',b',c',Subtype.ext_iff,xa.ne,xb.ne,xc.ne,ab,ca.symm,cb.symm] using four

/-- Pertenencia a la clase del torso central y de las piezas aumentadas
de la descomposición canónica por parejas. -/
def SelectedMembers (M : {I : Type} → SimpleGraph I → Prop) : Prop :=
  ∀ {I : Type} [Fintype I] (A : SimpleGraph I), M A → A.Connected →
    (∀ a, ¬ CutBlocks.Cut A a) → (∃ a b, PairDetection.Separates A a b) →
    let S := retained A (PairDetection.separatorVertices A)
    M (ContactTorso.graph A S) ∧ ∀ P : Piece A S, M P.augmented

abbrev SelectedDrawings := SelectedMembers (@Planar)

/-- La existencia de una componente con dos contactos respecto del conjunto
de extremos de separadores basta para seleccionar y ensamblar todas ellas. -/
theorem terminal_family_from_contacts {M : {I : Type} → SimpleGraph I → Prop}
    {I : Type} [Fintype I] (G : Graph I) (source : M G.graph)
    (con : G.graph.Connected) (cut : ∀ a, ¬ CutBlocks.Cut G.graph a)
    (sep : ∃ a b, PairDetection.Separates G.graph a b) (dense : ∀ x, ¬ DegreeTwo.Bivalent G.graph x)
    (members : SelectedMembers M)
    (existsPart : ∃ x, TwoContacts G.graph (PairDetection.separatorVertices G.graph) x) : TerminalFamilyFor M G := by
  let R := PairDetection.separatorVertices G.graph
  let S := retained G.graph R
  have mark := retained_marked (PairDetection.separator_vertices_stable G)
  let keep (c : StableColor) := ∃ x ∈ S, profile G x x = c
  have sets : {v | keep (profile G v v)} = S := by
    ext v
    exact ⟨fun ⟨u,hu,h⟩ => (mark h).mp hu,fun hv => ⟨v,hv,rfl⟩⟩
  obtain ⟨x,hx⟩ := existsPart
  obtain ⟨central,localMember⟩ := members _ source con cut sep
  refine ⟨keep,?_⟩
  dsimp only
  rw [sets]
  refine ⟨⟨x,not_not.mpr hx⟩,central,fun C => ?_⟩
  obtain ⟨P,comp,_,_⟩ := selected_part C
  have clean (v) (inside : P.Inside v) : v ∉ R := fun h => inside.choose (subset_retained h)
  exact ⟨P,comp,Or.inr ⟨localMember P,augmented_three_connected P (augmented_size P con.preconnected cut dense)
    (fun a => not_not.mp (cut a)) clean⟩⟩

theorem terminal_family_of_contacts_for {M : {I : Type} → SimpleGraph I → Prop}
    {I : Type} [Fintype I] (G : Graph I) (source : M G.graph)
    (con : G.graph.Connected) (cut : ∀ a, ¬ CutBlocks.Cut G.graph a)
    (sep : ∃ a b, PairDetection.Separates G.graph a b) (dense : ∀ x, ¬ DegreeTwo.Bivalent G.graph x)
    (_rigid : PairDetection.TwoColorCycleRigidity) (members : SelectedMembers M)
    (existsPart : ∃ x, TwoContacts G.graph (PairDetection.separatorVertices G.graph) x) : TerminalFamilyFor M G :=
  terminal_family_from_contacts G source con cut sep dense members existsPart

theorem terminal_family_of_contacts {I : Type} [Fintype I] (G : Graph I) (pl : Planar G.graph)
    (con : G.graph.Connected) (cut : ∀ a, ¬ CutBlocks.Cut G.graph a)
    (sep : ∃ a b, PairDetection.Separates G.graph a b) (dense : ∀ x, ¬ DegreeTwo.Bivalent G.graph x)
    (rigid : PairDetection.TwoColorCycleRigidity) (draw : SelectedDrawings)
    (existsPart : ∃ x, TwoContacts G.graph (PairDetection.separatorVertices G.graph) x) : TerminalFamily G :=
  terminal_family_of_contacts_for G pl con cut sep dense rigid draw existsPart

end TerminalSelection
end PlanarWL
