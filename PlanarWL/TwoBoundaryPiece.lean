import PlanarWL.PairDetection
import Mathlib.Data.Nat.Pairing

/-! Una componente del complemento de un conjunto marcado con dos contactos.
En su torso se añade la arista entre los contactos y se les da la misma marca. -/

namespace PlanarWL
namespace TwoBoundary
open scoped Classical
open PairGluing

variable {V W : Type*} {K : SimpleGraph V} {S : Set V} {T : Set W}

structure Piece (K : SimpleGraph V) (S : Set V) where
  comp : (K.induce Sᶜ).ConnectedComponent
  left : S
  right : S
  distinct : left.val ≠ right.val
  boundary : ∀ (x : comp.supp) (t : V), HitWalk K (· ∈ S) t x.val.val ↔ t = left.val ∨ t = right.val

def Piece.Inside (P : Piece K S) (x : V) : Prop :=
  ∃ h : x ∉ S, (K.induce Sᶜ).connectedComponentMk ⟨x,h⟩ = P.comp

def Piece.Pins (P : Piece K S) (x : V) : Prop := x = P.left.val ∨ x = P.right.val

def Piece.dom (P : Piece K S) : Set V := {x | P.Inside x ∨ P.Pins x}

theorem Piece.pin_mem (P : Piece K S) {x : V} (hx : P.Pins x) : x ∈ S :=
  hx.elim (fun h => h ▸ P.left.property) (fun h => h ▸ P.right.property)

theorem Piece.firstHits (P : Piece K S) {x : V} (hx : P.Inside x) (t : V) :
    HitWalk K (· ∈ S) t x ↔ P.Pins t := by
  obtain ⟨h,eq⟩ := hx
  exact P.boundary ⟨⟨x,h⟩,eq⟩ t

theorem Piece.neighbor_mem (P : Piece K S) {x y : V} (inside : P.Inside x) (edge : K.Adj x y) : y ∈ P.dom := by
  by_cases hy : y ∈ S
  · exact Or.inr ((P.firstHits inside y).mp (.step inside.choose edge (.finish hy)))
  · have r : (K.induce Sᶜ).Adj ⟨x,inside.choose⟩ ⟨y,hy⟩ := edge
    exact Or.inl ⟨hy,(SimpleGraph.ConnectedComponent.sound r.reachable).symm.trans inside.choose_spec⟩

noncomputable def Piece.interior (P : Piece K S) : P.comp.supp ≃ {v // P.Inside v} where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x,x.property.choose⟩,x.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Piece.inside_iff (P : Piece K S) (t : V) : P.Inside t ↔ t ∈ P.dom ∧ ¬ P.Pins t :=
  ⟨fun h => ⟨Or.inl h,fun p => h.choose (P.pin_mem p)⟩,fun h => h.1.resolve_right h.2⟩

theorem hits_congr {x y : {v : V // v ∉ S}} (reach : (K.induce Sᶜ).Reachable x y) (t : V) :
    HitWalk K (· ∈ S) t x ↔ HitWalk K (· ∈ S) t y := by
  rw [hitWalk_iff_contact x.property,hitWalk_iff_contact y.property]
  exact and_congr_right fun _ => ⟨fun ⟨v,h,e⟩ => ⟨v,reach.symm.trans h,e⟩,
    fun ⟨v,h,e⟩ => ⟨v,reach.trans h,e⟩⟩

def pieceAt (C : (K.induce Sᶜ).ConnectedComponent) (x : C.supp) (a b : S) (ne : a.val ≠ b.val)
    (contacts : ∀ t : V, HitWalk K (· ∈ S) t x.val.val ↔ t = a.val ∨ t = b.val) : Piece K S where
  comp := C
  left := a
  right := b
  distinct := ne
  boundary y t := (hits_congr (SimpleGraph.ConnectedComponent.exact (y.property.trans x.property.symm)) t).trans (contacts t)

noncomputable def Piece.other (P : Piece K S) (a : V) : V := if a = P.left.val then P.right else P.left

private theorem Piece.other_spec (P : Piece K S) {a : V} (h : P.Pins a) :
    a ≠ P.other a ∧ ∀ t, P.Pins t ↔ t = a ∨ t = P.other a := by
  rcases h with rfl | rfl
  · simp [Piece.other,Piece.Pins,P.distinct]
  · simp [Piece.other,Piece.Pins,P.distinct.symm,or_comm]

def Piece.augmented (P : Piece K S) : SimpleGraph P.dom where
  Adj x y := K.Adj x y ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
  symm := fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun ⟨ne,h,k⟩ => Or.inr ⟨ne.symm,k,h⟩)
  loopless := fun x h => h.elim (K.loopless x) (fun h => h.1 rfl)

noncomputable def decorated (G : Graph V) (P : Piece G.graph S) : Graph P.dom where
  graph := P.augmented
  vertex x := Nat.pair (if x.val ∈ S then 1 else 0) (G.vertex x)
  arc x y := if G.graph.Adj x y then G.arc x y else 0

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}
variable {P : Piece G.graph S} {Q : Piece H.graph T}

def RootMatch (G : Graph V) (H : Graph W) (P : Piece G.graph S) (Q : Piece H.graph T) (a : V) (c : W) : Prop :=
  ∃ x u, P.Inside x ∧ Q.Inside u ∧ profile G x a = profile H u c

private theorem inside_row (mark : MarkedTogether G H S T) {x u} (hx : P.Inside x) (hu : Q.Inside u)
    {y v} (row : profile G x y = profile H u v) : P.Inside y ↔ Q.Inside v := by
  obtain ⟨ox,cx⟩ := hx
  obtain ⟨ou,cu⟩ := hu
  have off := (mark (profile_right_endpoint row)).not
  by_cases oy : y ∉ S
  · have ov := off.mp oy
    have comp (h : y ∉ S) : P.Inside y ↔ (G.graph.induce Sᶜ).Reachable ⟨x,ox⟩ ⟨y,h⟩ := by
      rw [← SimpleGraph.ConnectedComponent.eq,cx]
      exact ⟨fun ⟨_,e⟩ => e.symm,fun e => ⟨h,e.symm⟩⟩
    have comp' : Q.Inside v ↔ (H.graph.induce Tᶜ).Reachable ⟨u,ou⟩ ⟨v,ov⟩ := by
      rw [← SimpleGraph.ConnectedComponent.eq,cu]
      exact ⟨fun ⟨_,e⟩ => e.symm,fun e => ⟨ov,e.symm⟩⟩
    rw [comp oy,comp']
    exact reachable_induce_marked (fun _ _ h => (mark h).not) row
  · exact iff_of_false (fun h => oy h.choose) (fun h => oy (off.mpr h.choose))

private theorem pins_row (mark : MarkedTogether G H S T) {x u} (hx : P.Inside x) (hu : Q.Inside u)
    {y v} (row : profile G x y = profile H u v) : P.Pins y ↔ Q.Pins v :=
  (P.firstHits hx y).symm.trans ((PairDetection.firstHit_agrees mark row).trans (Q.firstHits hu v))

private theorem dom_row (mark : MarkedTogether G H S T) {x u} (hx : P.Inside x) (hu : Q.Inside u)
    {y v} (row : profile G x y = profile H u v) : y ∈ P.dom ↔ v ∈ Q.dom :=
  or_congr (inside_row mark hx hu row) (pins_row mark hx hu row)

omit [Fintype V] [Fintype W] in
private theorem maps_other {a : V} {c : W} (pa : P.Pins a) (qc : Q.Pins c) (f : V ≃ W)
    (pins : ∀ x, P.Pins x ↔ Q.Pins (f x)) (fa : f a = c) : f (P.other a) = Q.other c := by
  obtain ⟨ne,mem⟩ := P.other_spec pa
  have outside := (pins _).mp ((mem _).mpr (Or.inr rfl))
  exact ((Q.other_spec qc).2 _).mp outside |>.resolve_left (fun eq => ne (f.injective (fa.trans eq.symm)))

/-- Una columna conocida de las dos fija la otra en la fila de un vértice
interior. Las dos posibilidades conservan sus multiplicidades en esa fila. -/
private theorem other_color (mark : MarkedTogether G H S T) {x u a c} (hx : P.Inside x) (hu : Q.Inside u)
    (pa : P.Pins a) (qc : Q.Pins c) (row : profile G x a = profile H u c) :
    profile G x (P.other a) = profile H u (Q.other c) := by
  obtain ⟨f,fa,hf⟩ := match_witnesses_at (profile_right_endpoint (profile_reverse row)) row (profile_reverse row)
  have eq := maps_other pa qc f (fun y => pins_row mark hx hu (hf y).1) fa
  simpa only [eq] using (hf (P.other a)).1

/-- Para la orientación admisible de una pareja de contactos se obtiene una
biyección de la pieza que conserva ambas columnas, incluidos sus testigos interiores. -/
theorem boundary_columns (mark : MarkedTogether G H S T) {a c} (pa : P.Pins a) (qc : Q.Pins c)
    (root : RootMatch G H P Q a c) :
    ∃ f : V ≃ W, f a = c ∧ (∀ t, t ∈ P.dom ↔ f t ∈ Q.dom) ∧
      (∀ t, P.Pins t ↔ Q.Pins (f t)) ∧ (∀ t, RootMatch G H P Q t (f t)) ∧
      ∀ t ∈ P.dom, ∀ z, P.Pins z → profile G t z = profile H (f t) (f z) := by
  obtain ⟨x,u,hx,hu,row⟩ := root
  obtain ⟨f,hf⟩ := match_witnesses row
  have fa : f a = c := (profile_diagonal (hf a).2).mp rfl
  have pins (t : V) : P.Pins t ↔ Q.Pins (f t) := pins_row mark hx hu (hf t).1
  have fb := maps_other pa qc f pins fa
  refine ⟨f,fa,fun t => dom_row mark hx hu (hf t).1,pins,
    fun t => ⟨x,u,hx,hu,(hf t).1⟩,?_⟩
  intro t ht z hz
  rcases (P.other_spec pa).2 z |>.mp hz with rfl | rfl
  · simpa only [fa] using (hf t).2
  · rw [fb]
    rcases ht with it | pt
    · exact other_color mark it ((inside_row mark hx hu (hf t).1).mp it) pa qc (hf t).2
    · rcases (P.other_spec pa).2 t |>.mp pt with rfl | rfl
      · rw [fa,← fb]
        exact profile_reverse (hf _).2
      · rw [fb]
        simpa only [fb] using profile_right_endpoint (hf (P.other a)).1

private def Good (G : Graph V) (H : Graph W) (P : Piece G.graph S) (Q : Piece H.graph T) (x : V) (u : W) :=
  x ∈ S → RootMatch G H P Q x u

private theorem choose_witnesses (mark : MarkedTogether G H S T) {x y : P.dom} {u v : Q.dom}
    (xy : profile G x y = profile H u v) (gx : Good G H P Q x u) :
    ∃ e : P.dom ≃ Q.dom, ∀ t : P.dom, profile G x t = profile H u (e t) ∧
      profile G t y = profile H (e t) v ∧ Good G H P Q t (e t) := by
  classical
  have sameX := mark (profile_right_endpoint (profile_reverse xy))
  have sameY := mark (profile_right_endpoint xy)
  by_cases ix : P.Inside x
  · have iu : Q.Inside u := u.property.resolve_right (fun p => ix.choose (sameX.mpr (Q.pin_mem p)))
    obtain ⟨f,hf⟩ := match_witnesses xy
    let e := f.subtypeEquiv (p := (· ∈ P.dom)) (q := (· ∈ Q.dom)) fun t => dom_row mark ix iu (hf t).1
    exact ⟨e,fun t => ⟨(hf t).1,(hf t).2,fun _ => ⟨x,u,ix,iu,(hf t).1⟩⟩⟩
  by_cases iy : P.Inside y
  · have iv : Q.Inside v := v.property.resolve_right (fun p => iy.choose (sameY.mpr (Q.pin_mem p)))
    obtain ⟨f,hf⟩ := match_witnesses xy
    let e := f.subtypeEquiv (p := (· ∈ P.dom)) (q := (· ∈ Q.dom))
      fun t => dom_row mark iy iv (profile_reverse (hf t).2)
    exact ⟨e,fun t => ⟨(hf t).1,(hf t).2,fun _ => ⟨y,v,iy,iv,profile_reverse (hf t).2⟩⟩⟩
  have px := x.property.resolve_left ix
  have py := y.property.resolve_left iy
  have pu := u.property.resolve_left (fun h => h.choose (sameX.mp (P.pin_mem px)))
  have pv := v.property.resolve_left (fun h => h.choose (sameY.mp (P.pin_mem py)))
  obtain ⟨f,fx,dom,pins,roots,cols⟩ := boundary_columns mark px pu (gx (P.pin_mem px))
  let e := f.subtypeEquiv (p := (· ∈ P.dom)) (q := (· ∈ Q.dom)) dom
  have fy : f y = v.val := by
    rcases (P.other_spec px).2 y |>.mp py with same | other
    · exact (congrArg f same).trans (fx.trans ((profile_diagonal xy).mp same.symm))
    · have ne : x.val ≠ y.val := fun h => (P.other_spec px).1 (h.trans other)
      have target := ((Q.other_spec pu).2 v).mp pv
      rw [other,maps_other px pu f pins fx]
      exact (target.resolve_left (fun h => ne ((profile_diagonal xy).mpr h.symm))).symm
  refine ⟨e,fun t => ⟨?_,?_,fun _ => roots t⟩⟩
  · simpa only [fx] using profile_reverse (cols t t.property x px)
  · simpa only [fy] using cols t t.property y py

theorem piece_profile (mark : MarkedTogether G H S T) {x y : P.dom} {u v : Q.dom}
    (xy : profile G x y = profile H u v) (gx : x.val ∈ S → RootMatch G H P Q x u)
    (gy : y.val ∈ S → RootMatch G H P Q y v) :
    profile (decorated G P) x y = profile (decorated H Q) u v := by
  funext n
  change two _ n x y = two _ n u v
  induction n generalizing x y u v with
  | zero =>
    have dx : x = y ↔ u = v := by simpa only [Subtype.ext_iff] using profile_diagonal xy
    have mx := mark (profile_right_endpoint (profile_reverse xy))
    have my := mark (profile_right_endpoint xy)
    have adj := adj_of_atom (profile_atom xy)
    have edges := congrArg Atom.edge (profile_atom xy)
    have vx := congrArg Atom.source (profile_atom xy)
    have vy := congrArg Atom.target (profile_atom xy)
    change G.vertex x = H.vertex u at vx
    change G.vertex y = H.vertex v at vy
    change G.edge x y = H.edge u v at edges
    by_cases h : G.graph.Adj x y
    · have h' := adj.mp h
      simp only [Graph.edge,if_pos h,if_pos h',Option.some.injEq,Prod.mk.injEq] at edges
      have eq : u ≠ v := fun z => (show H.graph.Adj u.val v.val from h').ne (congrArg Subtype.val z)
      simp [two,atom,decorated,Graph.edge,Piece.augmented,h,h',h.symm,h'.symm,
        edges.1,edges.2,dx,eq,vx,vy,mx,my]
    · have h' := adj.not.mp h
      have rev := mt (G.graph.adj_comm y x).mp h
      have rev' := mt (H.graph.adj_comm v u).mp h'
      by_cases eq : u = v <;> by_cases su : u.val ∈ T <;> by_cases sv : v.val ∈ T <;>
        simp [two,atom,decorated,Graph.edge,Piece.augmented,h,h',rev,rev',ne_eq,dx,eq,vx,vy,mx,my,su,sv]
  | succ n ih =>
    obtain ⟨e,he⟩ := choose_witnesses mark xy gx
    exact Prod.ext (ih xy gx gy) (bag_congr e fun t => Prod.ext (ih (he t).1 gx (he t).2.2)
      (ih (he t).2.1 (he t).2.2 gy))

def Piece.leftVertex (P : Piece K S) : P.dom := ⟨P.left,Or.inr (Or.inl rfl)⟩

def Piece.rightVertex (P : Piece K S) : P.dom := ⟨P.right,Or.inr (Or.inr rfl)⟩

omit [Fintype V] [Fintype W] in
theorem iso_vertices (f : Iso (decorated G P) (decorated H Q)) (x : P.dom) :
    (x.val ∈ S ↔ (f.bij x).val ∈ T) ∧ G.vertex x = H.vertex (f.bij x) := by
  have both := Nat.pair_eq_pair.mp (f.vertex x)
  refine ⟨?_,both.2⟩
  by_cases hx : x.val ∈ S <;> by_cases hu : (f.bij x).val ∈ T <;> simp_all

/-- Las órbitas de un solo vértice en la pieza aumentada bastan para fijar
los dos contactos simultáneamente, en la orientación exigida por el torso. -/
theorem iso_at_pins (mark : MarkedTogether G H S T) (root : RootMatch G H P Q P.left Q.left)
    (lift : LiftsOrbits (decorated G P) (decorated H Q)) :
    ∃ f : Iso (decorated G P) (decorated H Q),
      f.bij P.leftVertex = Q.leftVertex ∧ f.bij P.rightVertex = Q.rightVertex := by
  obtain ⟨r,u,hr,hu,h⟩ := root
  have d := profile_right_endpoint h
  have g : P.left.val ∈ S → RootMatch G H P Q P.left Q.left := fun _ => ⟨r,u,hr,hu,h⟩
  obtain ⟨f,fl⟩ := lift P.leftVertex Q.leftVertex (piece_profile mark d g g)
  have member := (iso_vertices f P.rightVertex).1.mp P.right.property
  have pins := (f.bij P.rightVertex).property.resolve_left (fun t => t.choose member)
  rcases pins with l | rr
  · have eq : f.bij P.rightVertex = f.bij P.leftVertex := by rw [fl]; exact Subtype.ext l
    exact (P.distinct (congrArg Subtype.val (f.bij.injective eq)).symm).elim
  · exact ⟨f,fl,Subtype.ext rr⟩

omit [Fintype V] [Fintype W] in
theorem inside_edge (P : Piece G.graph S) (x y : P.dom) (inside : P.Inside x.val ∨ P.Inside y.val) :
    (decorated G P).edge x y = G.edge x y := by
  have no : ¬ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S) := fun h =>
    inside.elim (fun t => t.choose h.2.1) (fun t => t.choose h.2.2)
  by_cases adj : G.graph.Adj x y
  · simp [decorated,Piece.augmented,Graph.edge,adj,adj.symm]
  · simp [decorated,Piece.augmented,Graph.edge,adj,no]

end TwoBoundary
end PlanarWL
