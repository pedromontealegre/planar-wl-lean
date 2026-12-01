import PlanarWL.MinorContractions
import PlanarWL.MinorEdgeFlows
import PlanarWL.FaryWood

/-! Cierre por menores del dibujo rectilíneo. Antes de contraer una arista
se subdivide un lado redundante de cada triángulo separador que la contiene.
La triangulación resultante satisface la condición de enlace de Wood. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set TriangleFaces PolygonSeparation
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] {G : SimpleGraph V} {A : SimpleGraph I}

/-- Incidencias que hay que conservar al identificar b con a. El vértice que
representa al centro es a, y cada arista incidente puede provenir de cualquier extremo. -/
private def RepresentsMerge (G : SimpleGraph V) (a b : V) (A : SimpleGraph I) (p : I ↪ V) : Prop :=
  (∀ i, p i ≠ b) ∧ ∀ {i j}, A.Adj i j →
    G.Adj (p i) (p j) ∨ (p i = a ∧ G.Adj b (p j)) ∨ (p j = a ∧ G.Adj (p i) b)

private theorem draw_link_contraction (T : TriangleFaces G) (links : T.ConnectedLinks) (sphere : T.Spherical)
    (conn : G.Preconnected) {a b l r : V} (ab : G.Adj a b) (fl : T.Face a b l) (fr : T.Face b a r)
    (lr : l ≠ r) (common : ∀ t, G.Adj a t → G.Adj b t → t=l ∨ t=r)
    (p : I ↪ V) (repr : RepresentsMerge G a b A p) : Planar A := by
  classical
  let X := {v : V // v ≠ a ∧ v ≠ b}
  let e := splitEquiv a b ab.ne
  let K := G.comap e
  let S := relabel T e
  let L : X := ⟨l,(T.distinct fl).2.2,(T.distinct fl).2.1.symm⟩
  let R : X := ⟨r,(T.distinct fr).2.1.symm,(T.distinct fr).2.2⟩
  have ok : S.LinkCondition L R :=
    ⟨fun eq => lr (congrArg Subtype.val eq),fl,fr,fun t x y => (common t x y).imp Subtype.ext Subtype.ext⟩
  have root : (contractGraph K).Adj none (some L) :=
    ⟨by simp,.inr true,.inl L,T.side (T.cycle fl),rfl,rfl⟩
  have connectedK := (SimpleGraph.Iso.comap e G).preconnected_iff.mpr conn
  obtain ⟨q,draw,_,_,_⟩ := (S.contract ok).exists_drawing (S.contract_links ok (relabel_links T e links))
    (S.contract_spherical ok (relabel_sphere T e sphere)) (contract_connected connectedK) root
  let f (v : V) := collapse (e.symm v)
  have fa : f a = none := by simp [f,e,splitEquiv,collapse]
  have fb : f b = none := by simp [f,e,splitEquiv,collapse,ab.ne.symm]
  have inject {i j : I} (eq : f (p i) = f (p j)) : i = j := by
    apply p.injective
    have ni := repr.1 i
    have nj := repr.1 j
    by_cases ia : p i = a <;> by_cases ja : p j = a <;> simp_all [f,e,splitEquiv,collapse]
  let inc : I ↪ Option X := ⟨f ∘ p,fun _ _ => inject⟩
  have liftEdge {x y : V} (xy : G.Adj x y) (ne : f x ≠ f y) : (contractGraph K).Adj (f x) (f y) :=
    ⟨ne,e.symm x,e.symm y,by simpa [K] using xy,rfl,rfl⟩
  refine ⟨q ∘ inc,restrict_drawing inc (fun {i j} ij => ?_) draw⟩
  have ne : f (p i) ≠ f (p j) := inc.injective.ne ij.ne
  change (contractGraph K).Adj (f (p i)) (f (p j))
  rcases repr.2 ij with h|⟨eq,h⟩|⟨eq,h⟩
  · exact liftEdge h ne
  · rw [eq,fa,←fb] at ne ⊢
    exact liftEdge h ne
  · rw [eq,fa,←fb] at ne ⊢
    exact liftEdge h ne

private theorem spherical_merge (T : TriangleFaces G) (links : T.ConnectedLinks) (sphere : T.Spherical)
    (conn : G.Preconnected) (big : 3 < Fintype.card V) {a b : V} (ab : G.Adj a b)
    (p : I ↪ V) (repr : RepresentsMerge G a b A p) : Planar A := by
  classical
  suffices all : ∀ n (U : Type) [Fintype U] (J : SimpleGraph U) (T : TriangleFaces J),
      T.ConnectedLinks → T.Spherical → J.Preconnected → 3 < Fintype.card U →
      ∀ a b, J.Adj a b → Fintype.card (J.commonNeighbors a b) = n →
      ∀ p : I ↪ U, RepresentsMerge J a b A p → Planar A by
    exact all _ V G T links sphere conn big a b ab rfl p repr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ J T links sphere conn big a b ab count p repr
    obtain ⟨l,fl,_⟩ := T.incident ab
    obtain ⟨r,fr,_⟩ := T.incident ab.symm
    have lr : l ≠ r := fun eq => no_double T links conn big fl (eq ▸ fr)
    by_cases all : ∀ c, J.Adj a c → J.Adj b c → c=l ∨ c=r
    · exact draw_link_contraction T links sphere conn ab fl fr lr all p repr
    push_neg at all
    obtain ⟨c,ac,bc,cl,cr⟩ := all
    obtain ⟨u,fu,_⟩ := T.incident ac
    obtain ⟨v,fv,_⟩ := T.incident ac.symm
    let D : EdgePatch T := ⟨a,c,u,v,fu,fv,fun eq => no_double T links conn big fu (eq ▸ fv)⟩
    have bu : b ≠ u := by
      intro eq
      exact cr (T.unique (T.cycle (T.cycle (eq ▸ fu : T.Face a c b))) fr)
    have bv : b ≠ v := by
      intro eq
      exact cl (T.unique (T.cycle (eq ▸ fv : T.Face c a b)) fl)
    have outside : ¬D.onRim b := by
      change ¬(b=a ∨ b=c ∨ b=u ∨ b=v)
      simp [ab.ne.symm,bc.ne,bu,bv]
    have kept {x : U} (bx : J.Adj b x) : D.graph.Adj (some b) (some x) :=
      ⟨bx,fun h => h.elim (fun k => ab.ne k.1.symm) (fun k => bc.ne k.1)⟩
    let toOld (x : D.graph.commonNeighbors (some a) (some b)) : J.commonNeighbors a b := by
      rcases x with ⟨_|s,h⟩
      · exact False.elim (outside h.2)
      · exact ⟨s,h.1.1,h.2.1⟩
    have oldValue (s : U) (h) : (toOld ⟨some s,h⟩).val = s := rfl
    have inj : Function.Injective toOld := by
      rintro ⟨_|s,h⟩ ⟨_|t,k⟩ eq <;> first
        | exact False.elim (outside h.2)
        | exact False.elim (outside k.2)
        | exact Subtype.ext (congrArg some (congrArg Subtype.val eq))
    have miss : ¬Function.Surjective toOld := by
      intro surj
      obtain ⟨⟨_|s,h⟩,eq⟩ := surj ⟨c,ac,bc⟩
      · exact outside h.2
      · have sc : s=c := (oldValue s h).symm.trans (congrArg Subtype.val eq)
        exact h.1.2 (Or.inl ⟨rfl,sc⟩)
    have size := Fintype.card_lt_of_injective_not_surjective toOld inj miss
    rw [count] at size
    let inc := p.trans (Function.Embedding.some)
    have next : RepresentsMerge D.graph (some a) (some b) A inc := by
      refine ⟨fun i eq => repr.1 i (Option.some.inj eq),?_⟩
      intro i j ij
      rcases repr.2 ij with adj|⟨eq,h⟩|⟨eq,h⟩
      · by_cases bad : D.cut (p i) (p j)
        · rcases bad with ⟨ia,jc⟩|⟨ic,ja⟩
          · refine Or.inr (Or.inl ⟨congrArg some ia,?_⟩)
            change D.graph.Adj (some b) (some (p j))
            rw [jc]; exact kept bc
          · refine Or.inr (Or.inr ⟨congrArg some ja,?_⟩)
            change D.graph.Adj (some (p i)) (some b)
            rw [ic]; exact (kept bc).symm
        · exact Or.inl ⟨adj,bad⟩
      · exact Or.inr (Or.inl ⟨congrArg some eq,kept h⟩)
      · exact Or.inr (Or.inr ⟨congrArg some eq,(kept h.symm).symm⟩)
    exact ih _ size (Option U) D.graph D.faces (D.connectedLinks links) (D.spherical sphere)
      (D.connected conn) (by rw [Fintype.card_option]; omega) (some a) (some b) (kept ab.symm).symm rfl inc next

/-- Todo dibujo rectilíneo permanece planar al identificar los dos extremos
de una arista y conservar el grafo simple resultante. -/
theorem planar_contractGraph {X : Type} [Fintype X] (K : SimpleGraph (X ⊕ Bool))
    (edge : K.Adj (.inr false) (.inr true)) (planar : Planar K) : Planar (contractGraph K) := by
  classical
  obtain ⟨p,draw⟩ := planar
  obtain ⟨e,_,ys⟩ := regular_shear draw.1
  let t := e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  obtain ⟨q,gp,d⟩ := exists_general_position_of_abscissas (draw_affine draw t.toLinearEquiv.toAffineEquiv) ys
  obtain ⟨f,H,full,generic,sub,framed,inner⟩ := maximal_with_frame d gp
  let a : (X ⊕ Bool) ⊕ Fin 3 := .inl (.inr false)
  let b : (X ⊕ Bool) ⊕ Fin 3 := .inl (.inr true)
  have area := inside_area (inner (.inr false))
  let T := framedFaces full generic area framed inner
  have bounded (i j k) (h : EmptyFace H (Sum.elim q f) i j k) : T.Face i j k := Or.inl h
  let inc : Option X ↪ (X ⊕ Bool) ⊕ Fin 3 := ⟨fun
    | none => a
    | some i => .inl (.inl i), by rintro (_|i) (_|j) h <;> simp_all [a]⟩
  apply spherical_merge T (connected_links_of_empty_faces full generic T bounded) (spherical_of_empty_faces full generic T bounded)
    (maximal_preconnected full generic) (by simp [Fintype.card_sum]) (sub _ _ edge) inc
  refine ⟨?_,?_⟩
  · rintro (_|i) h <;> simp [inc,a,b] at h
  · rintro (_|i) (_|j) adj
    · exact (adj.ne rfl).elim
    · obtain ⟨s,h⟩ := center_edge adj
      cases s
      · exact Or.inl (sub _ _ h)
      · exact Or.inr (Or.inl ⟨rfl,sub _ _ h⟩)
    · obtain ⟨s,h⟩ := center_edge adj.symm
      cases s
      · exact Or.inl (sub _ _ h.symm)
      · exact Or.inr (Or.inr ⟨rfl,sub _ _ h.symm⟩)
    · exact Or.inl (sub _ _ (ordinary_edge adj))

end
end PlanarWL.Tutte.Fary.Wood

namespace PlanarWL

/-- La planaridad definida por segmentos rectos está cerrada bajo los modelos de menor. -/
theorem planarMinorClosure : PlanarMinorClosure := planarMinorClosure_of_contract Tutte.Fary.Wood.planar_contractGraph

end PlanarWL
