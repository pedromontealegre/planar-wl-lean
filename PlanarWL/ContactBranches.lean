import PlanarWL.ContactMinor
import PlanarWL.SkeletonContacts

/-! Ramas de contracción para los contactos directos o a través de una
componente. Se usa el conteo de Euler en la sección 5 del manuscrito. -/

namespace PlanarWL

open scoped Classical
variable {V : Type*} {J : SimpleGraph V} {S : Set V}

theorem patch_pin_contact {x : {v // v ∉ S}} {a b : V} (ne : a ≠ b)
    (ha : a ∈ contacts J (patchSet J S x)) (hb : b ∈ contacts J (patchSet J S x)) :
    SkeletonContact J S a b := by
  have onA := patch_contacts_subset x ha
  have onB := patch_contacts_subset x hb
  obtain ⟨_,u,⟨hu,p⟩,first⟩ := ha
  obtain ⟨_,v,⟨hv,q⟩,last⟩ := hb
  exact ⟨onA,onB,ne,Or.inr ⟨⟨u,hu⟩,⟨v,hv⟩,first.symm,p.symm.trans q,last⟩⟩

/-- Rama de a para contraer un contacto con b. Contiene las componentes
que tocan ambos clavos, incluso cuando hay varias. -/
def contactBranch (J : SimpleGraph V) (S : Set V) (a b : V) : Set V :=
  {v | v=a ∨ ∃ hv : v ∉ S, a ∈ contacts J (patchSet J S ⟨v,hv⟩) ∧ b ∈ contacts J (patchSet J S ⟨v,hv⟩)}

theorem contactBranch_pin {a b v : V} (on : v ∈ S) (h : v ∈ contactBranch J S a b) : v = a :=
  h.elim id fun ⟨off,_⟩ => (off on).elim

theorem contactBranch_connected (a b : V) : (J.induce (contactBranch J S a b)).Connected := by
  let B := contactBranch J S a b
  let root : B := ⟨a,Or.inl rfl⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,fun x => ?_⟩
  rcases x.property with eq | ⟨off,ha,hb⟩
  · exact (show root=x from Subtype.ext eq.symm) ▸ .refl _
  · let r : {v // v ∉ S} := ⟨x.val,off⟩
    let C := patchSet J S r
    have sub : C ⊆ B := by
      rintro v ⟨hv,path⟩
      have ec := patch_of_reachable (J := J) path
      exact Or.inr ⟨hv,ec ▸ ha,ec ▸ hb⟩
    obtain ⟨_,v,hv,edge⟩ := ha
    let inc := J.induceHomOfLE sub
    let u : C := ⟨v,hv⟩
    let z : C := ⟨x.val,off,.refl _⟩
    have step : (J.induce B).Adj root (inc u) := edge.symm
    exact step.reachable.trans (((patchSet_connected (J := J) r).preconnected u z).map inc.toHom)

theorem contactBranch_edge {a b : V} (h : SkeletonContact J S a b) :
    ∃ u ∈ contactBranch J S a b, J.Adj u b := by
  rcases h.2.2.2 with e | ⟨u,v,first,path,last⟩
  · exact ⟨a,Or.inl rfl,e⟩
  · have ca : a ∈ contacts J (patchSet J S v) :=
      ⟨fun q => q.choose h.1,u,⟨u.property,path.symm⟩,first.symm⟩
    have cb : b ∈ contacts J (patchSet J S v) :=
      ⟨fun q => q.choose h.2.1,v,⟨v.property,.refl _⟩,last⟩
    exact ⟨v,Or.inr ⟨v.property,ca,cb⟩,last⟩

/-- Un grafo bipartito simple dado por las listas de vecinos de la parte derecha. -/
def bipartiteNeighbors {L R : Type*} (N : R → Finset L) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl i, .inr j => i ∈ N j
    | .inr j, .inl i => i ∈ N j
    | _,_ => False
  symm := by rintro (x|x) (y|y) h <;> exact h
  loopless := by rintro (x|x) h <;> exact h

/-- Resultado 8. Todo menor bipartito simple de una fuente planar, con
al menos tres vértices, satisface |E| + 4 ≤ 2|V|. -/
def BipartiteMinorEdgeBound : Prop := ∀ {X L R : Type} [Fintype X] [Fintype L] [Fintype R]
    (J : SimpleGraph X) (N : R → Finset L), Planar J →
    Nonempty (MinorModel (bipartiteNeighbors N) J) → 3 ≤ Fintype.card L + Fintype.card R →
    (∑ j, (N j).card) + 4 ≤ 2*(Fintype.card L+Fintype.card R)

theorem bipartiteNeighbors_univ (L R : Type*) [Fintype L] :
    bipartiteNeighbors (fun _ : R => (Finset.univ : Finset L)) = completeBipartiteGraph L R := by
  ext x y
  cases x <;> cases y <;> simp [bipartiteNeighbors, completeBipartiteGraph]

/-- Resultado 4 a partir del 8. Las nueve aristas del menor K₃,₃
exceden la cota de Euler para sus seis vértices. -/
theorem forbidsK33_of_bipartiteMinorEdgeBound (euler : BipartiteMinorEdgeBound) : ForbidsK33Minor := by
  intro X _ J planar model
  have bound := euler J (fun _ : Fin 3 => (Finset.univ : Finset (Fin 3))) planar
    (by simpa only [bipartiteNeighbors_univ] using model) (by decide)
  norm_num at bound

end PlanarWL
