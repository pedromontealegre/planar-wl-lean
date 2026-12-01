import PlanarWL.TutteEmbedding
import PlanarWL.AlternatingDiskPaths

/-! Dos conjuntos conexos disjuntos del disco no alternan en el borde.
El anillo permite que los caminos de prueba usen aristas del ciclo original. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {n : ℕ} [NeZero n] {J : SimpleGraph X} {c : ZMod n ↪ X}

theorem no_alternation_in_collar (size : 3 ≤ n) (con : J.Preconnected)
    (planar : Planar (collarGraph J (polygonGraph n) c)) {P M : Set X}
    (dis : Disjoint P M) (pc : (J.induce P).Preconnected) (mc : (J.induce M).Preconnected)
    {i j k l : ZMod n} (ij : i.val < j.val) (jk : j.val < k.val) (kl : k.val < l.val)
    (pi' : c i ∈ P) (mj : c j ∈ M) (pk : c k ∈ P) (ml : c l ∈ M) : False := by
  classical
  let K := collarGraph J (polygonGraph n) c
  let pin := Function.Embedding.inr (α:=X) (β:=ZMod n)
  let drop : X ⊕ ZMod n → X := Sum.elim id c
  let label (x : X ⊕ ZMod n) := drop x ∈ P
  obtain ⟨g,draw⟩ := planar
  have rim (t : ZMod n) : K.Adj (pin t) (pin (t+1)) := PolygonSeparation.step_adj size t
  have oldOff (v : X) : Sum.inl v ∉ Set.range pin := by rintro ⟨t,h⟩; exact Sum.inr_ne_inl h
  let base := Sum.inl (c i) (β:=ZMod n)
  let R := connectedComponentIn (boundaryTrace g pin)ᶜ (g base)
  let lift (x : X) : {v // v ∉ Set.range pin} := ⟨Sum.inl x,oldOff x⟩
  let inc : J →g K.induce (Set.range pin)ᶜ := ⟨lift,fun e => e⟩
  have side (x : X) : connectedComponentIn (boundaryTrace g pin)ᶜ (g (.inl x)) = R :=
    (connectedComponentIn_eq (patch_in_region draw rim ((con (c i) x).map inc))).symm
  let H : SimpleGraph (X ⊕ ZMod n) := {
    Adj := fun a b => K.Adj a b ∧ (a ∉ Set.range pin ∨ b ∉ Set.range pin) ∧ (label a ↔ label b)
    symm := fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
    loopless := fun x h => K.loopless x h.1 }
  have drawn : Drawing H g := restrict_drawing (G:=H) (J:=K) (Function.Embedding.refl _) (fun h => h.1) draw
  have inside (x : X) (b : X ⊕ ZMod n) (e : K.Adj (.inl x) b) :
      openSegment ℝ (g (.inl x)) (g b) ⊆ R := side x ▸ openEdge_in_region draw rim e (oldOff x)
  have within (a b) (e : H.Adj a b) : openSegment ℝ (g a) (g b) ⊆ R := by
    rcases a with x|a
    · exact inside x b e.1
    rcases b with y|b
    · rw [openSegment_symm]; exact inside y _ e.1.symm
    · exact (e.2.1.elim (fun h => h ⟨a,rfl⟩) (fun h => h ⟨b,rfl⟩)).elim
  have path {S : Set X} (pre : (J.induce S).Preconnected)
      (same : ∀ x ∈ S, ∀ y ∈ S, x ∈ P ↔ y ∈ P)
      {a b : ZMod n} (ha : c a ∈ S) (hb : c b ∈ S) : H.Reachable (pin a) (pin b) := by
    let f : J.induce S →g H := ⟨fun x => .inl x.val,fun {x y} xy =>
      ⟨xy,Or.inl (oldOff _),same x x.property y y.property⟩⟩
    have spoke (t : ZMod n) : H.Adj (pin t) (.inl (c t)) := ⟨rfl,Or.inr (oldOff _),Iff.rfl⟩
    exact (spoke a).reachable.trans (((pre ⟨c a,ha⟩ ⟨c b,hb⟩).map f).trans (spoke b).symm.reachable)
  have first := path pc (fun _ ax _ by' => iff_of_true ax by') pi' pk
  have apart {x} (hx : x∈M) : x∉P := fun hp => Set.disjoint_left.mp dis hp hx
  have second := path mc (fun _ ax _ by' => iff_of_false (apart ax) (apart by')) mj ml
  have poly : Drawing (polygonGraph n) (g ∘ pin) := restrict_drawing (J:=K) pin (fun h => h) draw
  have across := alternatingDiskPaths size (g ∘ pin) poly (g base)
    (vertex_off_trace draw rim (oldOff (c i))) H g drawn within i j k l ij jk kl
    (pin i) (pin j) (pin k) (pin l) rfl rfl rfl rfl first second
  have fixed {a b} (reach : Relation.ReflTransGen H.Adj a b) : label a ↔ label b := by
    induction reach with
    | refl => exact Iff.rfl
    | tail _ e ih => exact ih.trans e.2.2
  exact apart mj ((fixed ((H.reachable_iff_reflTransGen ..).mp across)).mp pi')

end
end PlanarWL.Tutte
