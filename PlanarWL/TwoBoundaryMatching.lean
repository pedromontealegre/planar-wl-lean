import PlanarWL.TwoBoundaryPiece

/-! Emparejamiento con multiplicidad de las componentes que tienen dos
contactos. El orden de cada par de contactos viene del isomorfismo central. -/

namespace PlanarWL
namespace TwoBoundary
open scoped Classical
open PairGluing

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W} {S : Set V} {T : Set W}

noncomputable def rowLabel {I : Type*} (G : Graph V) (S : Set V) (i : I ≃ S) (x : {v // v ∉ S}) (j : I) :=
  if HitWalk G.graph (· ∈ S) (i j) x then some (profile G x (i j)) else none

private theorem label_at {k : S ≃ T} {x : {v // v ∉ S}} {u : {w // w ∉ T}}
    (eq : rowLabel G S (Equiv.refl S) x = rowLabel H T k u) (a : S) :
    (HitWalk G.graph (· ∈ S) a x ↔ HitWalk H.graph (· ∈ T) (k a) u) ∧
      (HitWalk G.graph (· ∈ S) a x → profile G x a = profile H u (k a)) := by
  have part := congrFun eq a
  by_cases h : HitWalk G.graph (· ∈ S) a x <;> by_cases t : HitWalk H.graph (· ∈ T) (k a) u <;>
    simp_all [rowLabel]

private theorem aligned_label {P : Piece G.graph S} {k : S ≃ T} {x : {v // v ∉ S}} {u : {w // w ∉ T}}
    (hx : P.Inside x) (contacts : ∀ t : W, HitWalk H.graph (· ∈ T) t u ↔ t = (k P.left).val ∨ t = (k P.right).val)
    (cols : ∀ a : S, P.Pins a → profile G x a = profile H u (k a)) :
    rowLabel G S (Equiv.refl S) x = rowLabel H T k u := by
  funext a
  have iff : HitWalk G.graph (· ∈ S) a x ↔ HitWalk H.graph (· ∈ T) (k a) u := by
    rw [P.firstHits hx,contacts]
    simp only [Piece.Pins,Subtype.coe_inj,k.injective.eq_iff]
  by_cases hit : HitWalk G.graph (· ∈ S) a x
  · simp [rowLabel,hit,iff.mp hit,cols a ((P.firstHits hx a).mp hit)]
  · simp [rowLabel,hit,iff.not.mp hit]

/-- Equivalencia del soporte y de ambas etiquetas de fila después de
transportar los dos contactos mediante el emparejamiento central. -/
private theorem target_contacts {P : Piece G.graph S} {k : S ≃ T} {x : {v // v ∉ S}} {u : {w // w ∉ T}}
    (hx : P.Inside x) (labels : rowLabel G S (Equiv.refl S) x = rowLabel H T k u) (t : W) :
    HitWalk H.graph (· ∈ T) t u ↔ t = (k P.left).val ∨ t = (k P.right).val := by
  by_cases ht : t ∈ T
  · let j := k.symm ⟨t,ht⟩
    have ej : (k j).val = t := congrArg Subtype.val (k.apply_symm_apply ⟨t,ht⟩)
    rw [← ej,← (label_at labels j).1,P.firstHits hx]
    simp only [Piece.Pins,Subtype.coe_inj,k.injective.eq_iff]
  · exact iff_of_false (fun h => ht h.target_mem) (fun e => e.elim
      (fun h => ht (h ▸ (k P.left).property)) (fun h => ht (h ▸ (k P.right).property)))

omit [Fintype V] in
theorem linked_pins (P : Piece G.graph S) : (ContactTorso.graph G.graph S).Adj P.left P.right := by
  obtain ⟨z,hz⟩ := P.comp.nonempty_supp
  have x : P.Inside z := ⟨z.property,hz⟩
  obtain ⟨_,u,ru,ua⟩ := (hitWalk_iff_contact z.property).mp
    ((P.firstHits x P.left).mpr (Or.inl rfl))
  obtain ⟨_,v,rv,vb⟩ := (hitWalk_iff_contact z.property).mp
    ((P.firstHits x P.right).mpr (Or.inr rfl))
  exact ⟨fun h => P.distinct (congrArg Subtype.val h),Or.inr ⟨u,v,ua.symm,ru.symm.trans rv,vb⟩⟩

private theorem match_labels {I J L : Type*} [Fintype I] [Fintype J] (a : I → L) (b : J → L)
    (card : Fintype.card I = Fintype.card J)
    (chooseMatch : ∀ r : I, ∃ f : I ≃ J, ∀ x, a x = a r → a x = b (f x)) :
    ∃ e : I ≃ J, ∀ x, a x = b (e x) := by
  classical
  let tag (x : I) : Set.range a := ⟨a x,x,rfl⟩
  have one (t : Set.range a) : ∃ f : I ≃ J, ∀ x, a x = t.val → a x = b (f x) := by
    obtain ⟨r,hr⟩ := t.property
    obtain ⟨f,hf⟩ := chooseMatch r
    exact ⟨f,fun x h => hf x (h.trans hr.symm)⟩
  choose f hf using one
  let g (x : I) := f (tag x) x
  have labels (x : I) : a x = b (g x) := hf (tag x) x rfl
  have inj : Function.Injective g := by
    intro x y h
    have tags : tag x = tag y := Subtype.ext ((labels x).trans ((congrArg b h).trans (labels y).symm))
    change (f (tag x)) x = (f (tag y)) y at h
    rw [tags] at h
    exact (f (tag y)).injective h
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩),labels⟩

theorem exterior_matching (mark : MarkedTogether G H S T) (eqv : TwoEquivalent G H) (k : S ≃ T)
    (known : ∀ a b : S, (ContactTorso.graph G.graph S).Adj a b → profile G a b = profile H (k a) (k b))
    (pieces : ∀ x : {v // v ∉ S}, ∃ P : Piece G.graph S, P.Inside x) :
    ∃ e : {v // v ∉ S} ≃ {w // w ∉ T}, ∀ x, rowLabel G S (Equiv.refl S) x = rowLabel H T k (e x) := by
  obtain ⟨m,hm⟩ := diagonal_matching eqv
  have card := Fintype.card_congr (m.subtypeEquiv (p := fun v => v ∉ S) (q := fun w => w ∉ T)
    (fun x => (mark (hm x)).not))
  apply match_labels _ _ card
  intro z
  obtain ⟨P,hz⟩ := pieces z
  obtain ⟨f,hf⟩ := match_witnesses (known _ _ (linked_pins P))
  let e := f.subtypeEquiv (p := fun v => v ∉ S) (q := fun w => w ∉ T)
    fun x => (mark (profile_right_endpoint (hf x).1)).not
  refine ⟨e,fun x same => ?_⟩
  have source (t : V) : HitWalk G.graph (· ∈ S) t x ↔ P.Pins t := by
    by_cases ht : t ∈ S
    · exact ((label_at (k := Equiv.refl S) same ⟨t,ht⟩).1).trans (P.firstHits hz t)
    · exact iff_of_false (fun h => ht h.target_mem) (fun h => ht (P.pin_mem h))
  let Px := pieceAt ((G.graph.induce Sᶜ).connectedComponentMk x) ⟨x,rfl⟩ P.left P.right P.distinct source
  have leak : Px.Inside x := ⟨x.property,rfl⟩
  have l := profile_reverse (hf x).1
  have r := (hf x).2
  have ne : (k P.left).val ≠ (k P.right).val := fun h => P.distinct (congrArg Subtype.val (k.injective (Subtype.ext h)))
  obtain ⟨g,gl,gr,hg⟩ := PairDetection.match_row_at_two P.distinct ne l r
  apply aligned_label (P := Px) leak
  · intro w
    obtain ⟨t,rfl⟩ := g.surjective w
    change HitWalk H.graph (· ∈ T) (g t) (f x) ↔ g t = (k P.left).val ∨ g t = (k P.right).val
    rw [← PairDetection.firstHit_agrees mark (hg t),source]
    change (t = P.left.val ∨ t = P.right.val) ↔ g t = (k P.left).val ∨ g t = (k P.right).val
    rw [← gl,← gr]
    simp
  · intro i pi
    rcases pi with h | h
    · exact (Subtype.ext h : i = P.left) ▸ l
    · exact (Subtype.ext h : i = P.right) ▸ r

/-- Una etiqueta orientada común en dos componentes determina la misma
bolsa completa de etiquetas respecto del torso. -/
private theorem matched_bag (k : S ≃ T) (mark : MarkedTogether G H S T)
    (P : Piece G.graph S) (D : (H.graph.induce Tᶜ).ConnectedComponent)
    (x : P.comp.supp) (u : D.supp) (labels : rowLabel G S (Equiv.refl S) x.val = rowLabel H T k u.val) :
    componentBag (G.graph.induce Sᶜ) (rowLabel G S (Equiv.refl S)) P.comp =
      componentBag (H.graph.induce Tᶜ) (rowLabel H T k) D := by
  have hx : P.Inside x.val := ⟨x.val.property,x.property⟩
  have ne : (k P.left).val ≠ (k P.right).val := fun h => P.distinct (congrArg Subtype.val (k.injective (Subtype.ext h)))
  let Q := pieceAt D u (k P.left) (k P.right) ne (target_contacts hx labels)
  have hu : Q.Inside u.val := ⟨u.val.property,u.property⟩
  have root : RootMatch G H P Q P.left Q.left :=
    ⟨x.val,u.val,hx,hu,(label_at labels P.left).2 ((P.firstHits hx _).mpr (Or.inl rfl))⟩
  obtain ⟨f,fl,dom,pins,_,cols⟩ := boundary_columns (P := P) (Q := Q) mark (by left; rfl) (by left; rfl) root
  have fr : f P.right = Q.right.val := ((pins _).mp (Or.inr rfl)).resolve_left
    (fun h => P.distinct (f.injective (fl.trans h.symm)))
  let inside := f.subtypeEquiv (p := P.Inside) (q := Q.Inside) fun t => by
    rw [P.inside_iff,Q.inside_iff]
    exact and_congr (dom t) (pins t).not
  let e := P.interior.trans (inside.trans Q.interior.symm)
  refine (componentBag_eq_iff _ _ _ _ _ _).mpr ⟨e,?_⟩
  intro z
  have h : P.Inside z.val := ⟨z.val.property,z.property⟩
  have h' : Q.Inside (e z).val := ⟨(e z).val.property,(e z).property⟩
  apply aligned_label (P := P) (k := k) h (Q.firstHits h')
  intro a hit
  rcases hit with same | same
  · obtain rfl : a = P.left := Subtype.ext same
    change profile G z.val.val P.left = profile H (f z.val.val) Q.left
    simpa only [fl] using cols z.val (Or.inl h) P.left (Or.inl rfl)
  · obtain rfl : a = P.right := Subtype.ext same
    change profile G z.val.val P.right = profile H (f z.val.val) Q.right
    simpa only [fr] using cols z.val (Or.inl h) P.right (Or.inr rfl)

set_option maxHeartbeats 800000 in
/-- Se emparejan las componentes completas, aunque varias tengan la misma
pareja de contactos y haya componentes isomorfas repetidas en ambas entradas. -/
theorem match_pieces (mark : MarkedTogether G H S T) (eqv : TwoEquivalent G H) (k : S ≃ T)
    (known : ∀ a b : S, (ContactTorso.graph G.graph S).Adj a b → profile G a b = profile H (k a) (k b))
    (P : (G.graph.induce Sᶜ).ConnectedComponent → Piece G.graph S) (parts : ∀ C, (P C).comp = C) :
    ∃ e : (G.graph.induce Sᶜ).ConnectedComponent ≃ (H.graph.induce Tᶜ).ConnectedComponent,
      ∀ C, ∃ Q : Piece H.graph T, Q.comp = e C ∧ Q.left = k (P C).left ∧ Q.right = k (P C).right ∧
        RootMatch G H (P C) Q (P C).left Q.left := by
  let A := G.graph.induce Sᶜ
  let B := H.graph.induce Tᶜ
  obtain ⟨f,hf⟩ := exterior_matching mark eqv k known (fun x => ⟨P (A.connectedComponentMk x),x.property,(parts _).symm⟩)
  obtain ⟨e,he⟩ := match_component_bags A B _ _ f (fun x => by
    let C := A.connectedComponentMk x
    have hx : x ∈ (P C).comp.supp := (parts C).symm
    have h := matched_bag k mark (P C) (B.connectedComponentMk (f x)) ⟨x,hx⟩ ⟨f x,rfl⟩ (hf x)
    simpa only [parts] using h)
  refine ⟨e,fun C => ?_⟩
  have equal : componentBag A (rowLabel G S (Equiv.refl S)) (P C).comp = componentBag B (rowLabel H T k) (e C) := by
    rw [parts]
    exact he C
  obtain ⟨g,hg⟩ := (componentBag_eq_iff A B _ _ _ _).mp equal
  obtain ⟨z,hz⟩ := (P C).comp.nonempty_supp
  let x : (P C).comp.supp := ⟨z,hz⟩
  let u : (e C).supp := g x
  have hx : (P C).Inside z := ⟨z.property,hz⟩
  have labels : rowLabel G S (Equiv.refl S) z = rowLabel H T k u.val := hg x
  have ne : (k (P C).left).val ≠ (k (P C).right).val :=
    fun h => (P C).distinct (congrArg Subtype.val (k.injective (Subtype.ext h)))
  let Q := pieceAt (e C) u (k (P C).left) (k (P C).right) ne (target_contacts hx labels)
  refine ⟨Q,rfl,rfl,rfl,z,u.val,hx,⟨u.val.property,u.property⟩,?_⟩
  exact (label_at labels (P C).left).2 (((P C).firstHits hx _).mpr (Or.inl rfl))

end TwoBoundary
end PlanarWL
