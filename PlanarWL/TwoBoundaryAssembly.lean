import PlanarWL.TwoBoundaryMatching

/-! Ensamblaje simultáneo de piezas de tamaño arbitrario que se unen al
torso por dos contactos. Solo las piezas de la fuente deben tener un
teorema de reconstrucción de órbitas. -/

namespace PlanarWL
namespace TwoBoundary
open scoped Classical
open PairGluing

variable {V W : Type*} {K : SimpleGraph V} {S : Set V} {T : Set W}

private def Piece.fromInterior (P : Piece K S) (x : P.comp.supp) : P.dom :=
  ⟨x.val.val,Or.inl ⟨x.val.property,x.property⟩⟩

private noncomputable def Piece.interiorVertices (P : Piece K S) :
    P.comp.supp ≃ {v : P.dom // v.val ∉ S} where
  toFun x := ⟨P.fromInterior x,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,(x.val.property.resolve_right (fun h => x.property (P.pin_mem h))).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure PartIso (G : Graph V) (H : Graph W) (k : S ≃ T)
    (C : (G.graph.induce Sᶜ).ConnectedComponent) (D : (H.graph.induce Tᶜ).ConnectedComponent) where
  bij : C.supp ≃ D.supp
  vertex : ∀ x : C.supp, G.vertex x.val.val = H.vertex (bij x).val.val
  internal : ∀ x y : C.supp, G.edge x.val.val y.val.val = H.edge (bij x).val.val (bij y).val.val
  boundary : ∀ (x : C.supp) (a : S), G.graph.Adj x.val.val a → G.edge x.val.val a = H.edge (bij x).val.val (k a)

private noncomputable def PartIso.ofPiece {G : Graph V} {H : Graph W} {k : S ≃ T}
    (P : Piece G.graph S) (Q : Piece H.graph T) (ql : Q.left = k P.left) (qr : Q.right = k P.right)
    (f : Iso (decorated G P) (decorated H Q)) (fl : f.bij P.leftVertex = Q.leftVertex)
    (fr : f.bij P.rightVertex = Q.rightVertex) : PartIso G H k P.comp Q.comp := by
  let g := f.bij.subtypeEquiv (p := fun v : P.dom => v.val ∉ S) (q := fun u : Q.dom => u.val ∉ T)
    (fun x => (iso_vertices f x).1.not)
  let e := P.interiorVertices.trans (g.trans Q.interiorVertices.symm)
  have act (x : P.comp.supp) : f.bij (P.fromInterior x) = Q.fromInterior (e x) := rfl
  have inside (x : P.comp.supp) : P.Inside (P.fromInterior x) := ⟨x.val.property,x.property⟩
  have inside' (u : Q.comp.supp) : Q.Inside (Q.fromInterior u) := ⟨u.val.property,u.property⟩
  refine ⟨e,fun x => (iso_vertices f (P.fromInterior x)).2,?_,?_⟩
  · intro x y
    have h := f.edge (P.fromInterior x) (P.fromInterior y)
    rw [act,act,inside_edge P _ _ (Or.inl (inside x)),inside_edge Q _ _ (Or.inl (inside' _))] at h
    exact h
  · intro x a adj
    have hit : HitWalk G.graph (· ∈ S) a.val x.val.val := .step x.val.property adj (.finish a.property)
    rcases (P.firstHits (inside x) a).mp hit with h | h
    · obtain rfl : a = P.left := Subtype.ext h
      have colors := f.edge (P.fromInterior x) P.leftVertex
      rw [act,fl,inside_edge P _ _ (Or.inl (inside x)),inside_edge Q _ _ (Or.inl (inside' _))] at colors
      simpa only [Piece.leftVertex,ql] using colors
    · obtain rfl : a = P.right := Subtype.ext h
      have colors := f.edge (P.fromInterior x) P.rightVertex
      rw [act,fr,inside_edge P _ _ (Or.inl (inside x)),inside_edge Q _ _ (Or.inl (inside' _))] at colors
      simpa only [Piece.rightVertex,qr] using colors

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

private theorem assemble {k : S ≃ T} (eqv : TwoEquivalent G H)
    (diag : ∀ a : S, profile G a a = profile H (k a) (k a))
    (known : ∀ a b : S, (ContactTorso.graph G.graph S).Adj a b → profile G a b = profile H (k a) (k b))
    (d : (G.graph.induce Sᶜ).ConnectedComponent ≃ (H.graph.induce Tᶜ).ConnectedComponent)
    (parts : ∀ C, PartIso G H k C (d C)) : ∃ f : Iso G H, ∀ a : S, f.bij a = (k a).val := by
  classical
  let A := G.graph.induce Sᶜ
  let B := H.graph.induce Tᶜ
  let out := (Equiv.sigmaFiberEquiv A.connectedComponentMk).symm.trans
    ((Equiv.sigmaCongr d fun C => (parts C).bij).trans (Equiv.sigmaFiberEquiv B.connectedComponentMk))
  let e := (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr k out).trans (Equiv.sumCompl (· ∈ T)))
  have on (a : S) : e a = (k a).val := by
    simp [e,Equiv.sumCompl_apply_symm_of_pos _ _ a.property]
    rfl
  have off (C : A.ConnectedComponent) (x : C.supp) : e x.val.val = ((parts C).bij x).val.val := by
    have step : out x.val = ((parts C).bij x).val := by rcases x with ⟨x,rfl⟩; rfl
    simpa [e,Equiv.sumCompl_apply_symm_of_neg _ _ x.val.property] using congrArg Subtype.val step
  have border (x : {v // v ∉ S}) (a : S) (h : G.graph.Adj x a) : G.edge x a = H.edge (e x) (e a) := by
    let C := A.connectedComponentMk x
    let y : C.supp := ⟨x,rfl⟩
    rw [on,show e x = ((parts C).bij y).val.val from off C y]
    exact (parts C).boundary y a h
  obtain ⟨f,ef⟩ := iso_of_source_edge_colors e eqv (by
    intro x
    by_cases hx : x ∈ S
    · rw [on ⟨x,hx⟩]
      exact congrArg Atom.source (profile_atom (diag ⟨x,hx⟩))
    · let u : {i : V // i ∉ S} := ⟨x,hx⟩
      let C := A.connectedComponentMk u
      let y : C.supp := ⟨u,rfl⟩
      rw [show e x = ((parts C).bij y).val.val from off C y]
      exact (parts C).vertex y) (by
    intro x y adj
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [on ⟨x,hx⟩,on ⟨y,hy⟩]
      exact congrArg Atom.edge (profile_atom (known ⟨x,hx⟩ ⟨y,hy⟩ ⟨fun h => adj.ne (congrArg Subtype.val h),Or.inl adj⟩))
    · rw [edge_reverse G y x,edge_reverse H (e y) (e x),border ⟨y,hy⟩ ⟨x,hx⟩ adj.symm]
    · exact border ⟨x,hx⟩ ⟨y,hy⟩ adj
    · let u : {i : V // i ∉ S} := ⟨x,hx⟩
      let v : {i : V // i ∉ S} := ⟨y,hy⟩
      let C := A.connectedComponentMk u
      have co := SimpleGraph.ConnectedComponent.sound (show A.Adj u v from adj).reachable
      let r : C.supp := ⟨u,rfl⟩
      let s : C.supp := ⟨v,co.symm⟩
      rw [show e x = ((parts C).bij r).val.val from off C r,show e y = ((parts C).bij s).val.val from off C s]
      exact (parts C).internal r s)
  exact ⟨f,fun a => ef ▸ on a⟩

/-- Los isomorfismos de las piezas, obtenidos prescribiendo un único
contacto en cada pieza aumentada, se ensamblan sobre el isomorfismo del torso. -/
theorem restore_pieces (mark : MarkedTogether G H S T) (eqv : TwoEquivalent G H) (k : S ≃ T)
    (diag : ∀ a : S, profile G a a = profile H (k a) (k a))
    (known : ∀ a b : S, (ContactTorso.graph G.graph S).Adj a b → profile G a b = profile H (k a) (k b))
    (P : (G.graph.induce Sᶜ).ConnectedComponent → Piece G.graph S) (covers : ∀ C, (P C).comp = C)
    (orbits : ∀ C (Q : Piece H.graph T), LiftsOrbits (decorated G (P C)) (decorated H Q)) :
    ∃ f : Iso G H, ∀ a : S, f.bij a = (k a).val := by
  obtain ⟨e,matched⟩ := match_pieces mark eqv k known P covers
  have part (C) : Nonempty (PartIso G H k C (e C)) := by
    obtain ⟨Q,comp,l,r,root⟩ := matched C
    obtain ⟨f,fl,fr⟩ := iso_at_pins mark root (orbits C Q)
    have p := PartIso.ofPiece (P C) Q l r f fl fr
    rw [covers,comp] at p
    exact ⟨p⟩
  exact assemble eqv diag known e fun C => (part C).some

theorem restore_from_coded_torso (mark : MarkedTogether G H S T) (eqv : TwoEquivalent G H)
    (P : (G.graph.induce Sᶜ).ConnectedComponent → Piece G.graph S) (covers : ∀ C, (P C).comp = C)
    (orbits : ∀ C (Q : Piece H.graph T), LiftsOrbits (decorated G (P C)) (decorated H Q))
    (core : ∀ code, TwoEquivalent (ContactTorso.colored G S code) (ContactTorso.colored H T code) →
      Nonempty (Iso (ContactTorso.colored G S code) (ContactTorso.colored H T code))) : Nonempty (Iso G H) := by
  obtain ⟨code,decode⟩ := exists_profile_code G H
  obtain ⟨k⟩ := core code (ContactTorso.colored_equivalent mark code eqv)
  exact ⟨(restore_pieces mark eqv k.bij
    (fun a => decode (source_in_palette G H _ _) (target_in_palette G H _ _) (k.vertex a))
    (fun _ _ edge => pair_on_coded_edge decode k edge) P covers orbits).choose⟩

end TwoBoundary
end PlanarWL
