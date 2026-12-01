import PlanarWL.MinorModel
import PlanarWL.FaryWoodInduction

/-! Un modelo de menor se realiza contrayendo sucesivamente aristas internas a
sus ramas. Cuando cada rama es unitaria queda una inclusión de subgrafo. -/

namespace PlanarWL

open Set Tutte Tutte.Fary.Wood
open scoped Classical
noncomputable section

variable {I V W : Type} {A : SimpleGraph I} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Una aplicación que aplasta aristas o las envía a aristas conserva la
conexidad de la imagen de cada conjunto conexo. -/
private theorem connected_image_of_edges (f : V → W)
    (edge : ∀ {x y}, G.Adj x y → f x ≠ f y → H.Adj (f x) (f y))
    {S : Set V} (con : (G.induce S).Connected) : (H.induce (f '' S)).Connected := by
  let g (x : S) : f '' S := ⟨f x,⟨x,x.property,rfl⟩⟩
  have reach (x y : S) : (H.induce (f '' S)).Reachable (g x) (g y) := by
    have path := ((G.induce S).reachable_iff_reflTransGen _ _).mp (con.preconnected x y)
    induction path with
    | refl => exact .refl _
    | @tail u v _ adj ih =>
      by_cases eq : f u = f v
      · exact (Subtype.ext eq : g u = g v) ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable (show (H.induce (f '' S)).Adj (g u) (g v) from edge adj eq))
  obtain ⟨x⟩ := con.nonempty
  refine (H.induce (f '' S)).connected_iff_exists_forall_reachable.mpr ⟨g x,?_⟩
  rintro ⟨_,y,hy,rfl⟩
  exact reach x ⟨y,hy⟩

/-- Las ramas se proyectan a otro modelo si sólo se identifican vértices
de una misma rama. -/
def MinorModel.project (M : MinorModel A G) (f : V → W)
    (edge : ∀ {x y}, G.Adj x y → f x ≠ f y → H.Adj (f x) (f y))
    (separate : ∀ {i j x y}, x ∈ M.branch i → y ∈ M.branch j → f x = f y → i = j) : MinorModel A H where
  branch i := f '' M.branch i
  connected i := connected_image_of_edges f edge (M.connected i)
  disjoint i j ne := disjoint_left.mpr (by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact ne (separate hx hy eq.symm))
  edge i j ij := by
    obtain ⟨x,hx,y,hy,xy⟩ := M.edge i j ij
    exact ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,edge xy (fun eq => ij.ne (separate hx hy eq))⟩

/-- El dibujo de cada contracción elemental basta para dibujar cualquier
menor, incluso si hay vértices que no pertenecen a ninguna rama. -/
theorem planarMinorClosure_of_contract (step : ∀ {X : Type} [Fintype X] (K : SimpleGraph (X ⊕ Bool)),
    K.Adj (.inr false) (.inr true) → Planar K → Planar (contractGraph K)) : PlanarMinorClosure := by
  classical
  intro I V0 instI instV A K0
  suffices all : ∀ n (V : Type) [Fintype V], Fintype.card V = n → ∀ G : SimpleGraph V,
      Planar G → MinorModel A G → Planar A by
    exact all _ V0 rfl K0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ card G planar M
    obtain ⟨p,draw⟩ := planar
    have unique {x i j} (hi : x ∈ M.branch i) (hj : x ∈ M.branch j) : i = j := by
      by_contra ne
      exact disjoint_left.mp (M.disjoint i j ne) hi hj
    by_cases internal : ∃ i x y, x ∈ M.branch i ∧ y ∈ M.branch i ∧ G.Adj x y
    · obtain ⟨i,x,y,hx,hy,xy⟩ := internal
      let X := {v : V // v ≠ x ∧ v ≠ y}
      let e : (X ⊕ Bool) ≃ V := TriangleFaces.splitEquiv x y xy.ne
      let K := G.comap e
      let f (v : V) := collapse (e.symm v)
      have eqedge {v w} (adj : G.Adj v w) (different : f v ≠ f w) : (contractGraph K).Adj (f v) (f w) :=
        ⟨different,e.symm v,e.symm w,by simpa only [K,SimpleGraph.comap_adj,Equiv.apply_symm_apply] using adj,rfl,rfl⟩
      have fiber (v w : X ⊕ Bool) (eq : collapse v = collapse w) :
          v = w ∨ (e v ∈ M.branch i ∧ e w ∈ M.branch i) := by
        cases v with
        | inl a => cases w <;> simp_all [collapse]
        | inr b =>
          cases w with
          | inl a => simp [collapse] at eq
          | inr c => exact Or.inr ⟨by cases b <;> assumption,by cases c <;> assumption⟩
      have sep {j k v w} (hv : v ∈ M.branch j) (hw : w ∈ M.branch k) (eq : f v = f w) : j = k := by
        rcases fiber _ _ eq with one|both
        · exact unique ((e.symm.injective one) ▸ hv) hw
        · rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at both
          exact (unique hv both.1).trans (unique both.2 hw)
      have smaller : Fintype.card (Option X) < n := by
        have count := Fintype.card_congr e
        rw [Fintype.card_sum,Fintype.card_bool,card] at count
        rw [Fintype.card_option]; omega
      have pk : Planar K := ⟨p ∘ e,restrict_drawing e.toEmbedding (fun h => h) draw⟩
      exact ih _ smaller (Option X) rfl (contractGraph K) (step K xy pk) (M.project f eqedge sep)
    · have occupied (i) : ∃ x, x ∈ M.branch i := ⟨(M.connected i).nonempty.some.val,(M.connected i).nonempty.some.property⟩
      choose root hroot using occupied
      have single (i) {x} (hx : x ∈ M.branch i) : root i = x := by
        let s : M.branch i := ⟨root i,hroot i⟩
        let t : M.branch i := ⟨x,hx⟩
        have path := ((G.induce (M.branch i)).reachable_iff_reflTransGen s t).mp ((M.connected i).preconnected s t)
        suffices t = s from (congrArg Subtype.val this).symm
        clear_value t
        induction path with
        | refl => rfl
        | @tail u v _ adj _ => exact (internal ⟨i,u,v,u.property,v.property,adj⟩).elim
      let inc : I ↪ V := ⟨root,fun {i j} eq => unique (eq ▸ hroot i) (hroot j)⟩
      refine ⟨p ∘ inc,restrict_drawing inc (fun {i j} ij => ?_) draw⟩
      obtain ⟨x,hx,y,hy,xy⟩ := M.edge i j ij
      change G.Adj (root i) (root j)
      rwa [single i hx,single j hy]

end
end PlanarWL
