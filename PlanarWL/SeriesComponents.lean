import PlanarWL.DegreeTwoCycles
import PlanarWL.TwoBoundaryPiece
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Las componentes de vértices de grado dos, en un grafo sin vértices
de corte, son caminos entre dos contactos cuando quedan al menos dos vértices. -/

namespace PlanarWL
namespace DegreeTwo
open PairGluing TwoBoundary
open scoped Classical
variable {V : Type*} {K : SimpleGraph V} {S : Set V}

private abbrev Exit (C : (K.induce Sᶜ).ConnectedComponent) :=
  Σ x : C.supp, {a : S // K.Adj x.val.val a.val}

private def innerGraph (C : (K.induce Sᶜ).ConnectedComponent) := (K.induce Sᶜ).induce C.supp

private theorem stays {u : {v : V // v ∉ S}} {v : V} {C : (K.induce Sᶜ).ConnectedComponent}
    (hu : u ∈ C.supp) (hv : v ∉ S) (adj : K.Adj u.val v) : (⟨v,hv⟩ : (Sᶜ : Set V)) ∈ C.supp :=
  (SimpleGraph.ConnectedComponent.sound (show (K.induce Sᶜ).Adj u ⟨v,hv⟩ from adj).reachable).symm.trans hu

private noncomputable def splitNeighbors (C : (K.induce Sᶜ).ConnectedComponent) (x : C.supp) :
    K.neighborSet x.val.val ≃ (innerGraph C).neighborSet x ⊕ {a : S // K.Adj x.val.val a.val} where
  toFun y := if h : y.val ∈ S then .inr ⟨⟨y.val,h⟩,y.property⟩
    else .inl ⟨⟨⟨y.val,h⟩,stays x.property h y.property⟩,y.property⟩
  invFun := Sum.elim (fun y => ⟨y.val.val.val,y.property⟩) fun a => ⟨a.val.val,a.property⟩
  left_inv y := by dsimp; split <;> rfl
  right_inv := by
    rintro (y | a)
    · simp only [Sum.elim_inl,dif_neg y.val.val.property]
    · simp only [Sum.elim_inr,dif_pos a.val.property]

/-- La suma de grados y la conexidad acotan por dos la cantidad de
aristas externas, contando cada arista aunque comparta extremo. -/
private theorem card_exits [Fintype V] (C : (K.induce Sᶜ).ConnectedComponent)
    (two : ∀ x : C.supp, Bivalent K x.val.val) : Fintype.card (Exit C) ≤ 2 := by
  let L := innerGraph C
  have count (x : C.supp) : L.degree x + Fintype.card {a : S // K.Adj x.val.val a.val} = 2 := by
    have h := Fintype.card_congr (splitNeighbors C x)
    rw [Fintype.card_sum] at h
    change Fintype.card (K.neighborSet x.val.val) = Fintype.card (L.neighborSet x) + _ at h
    rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree] at h
    exact h.symm.trans ((bivalent_iff_degree K _).mp (two x))
  have total : (∑ x : C.supp, (L.degree x + Fintype.card {a : S // K.Adj x.val.val a.val})) =
      ∑ _ : C.supp, 2 := Finset.sum_congr rfl (fun x _ => count x)
  rw [Finset.sum_add_distrib,L.sum_degrees_eq_twice_card_edges,← Fintype.card_sigma] at total
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at total
  have con : L.Connected := C.connected_induce_supp
  have bound := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at bound
  change Fintype.card (Σ x : C.supp, {a : S // K.Adj x.val.val a.val}) ≤ 2
  omega

private theorem exit_away (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (C : (K.induce Sᶜ).ConnectedComponent) (a b : S) (ab : a ≠ b) : ∃ e : Exit C, e.2.val ≠ a := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  let A := K.induce {v | v ≠ a.val}
  let start : {v : V // v ≠ a.val} := ⟨x.val,fun h => x.property (h ▸ a.property)⟩
  let goal : {v : V // v ≠ a.val} := ⟨b.val,fun h => ab (Subtype.ext h.symm)⟩
  by_contra! trapped
  have stay {v : {t : V // t ≠ a.val}} (path : Relation.ReflTransGen A.Adj start v) :
      ∃ h : v.val ∉ S, (⟨v.val,h⟩ : (Sᶜ : Set V)) ∈ C.supp := by
    induction path with
    | refl => exact ⟨x.property,hx⟩
    | @tail u v _ edge ih =>
      obtain ⟨hu,mem⟩ := ih
      have adj : K.Adj u.val v.val := edge
      by_cases hv : v.val ∈ S
      · exact (v.property (congrArg Subtype.val (trapped (⟨⟨⟨u.val,hu⟩,mem⟩,⟨v.val,hv⟩,adj⟩ : Exit C)))).elim
      · exact ⟨hv,stays mem hv adj⟩
  obtain ⟨outside,_⟩ := stay ((A.reachable_iff_reflTransGen _ _).mp (cut a start goal))
  exact outside b.property

theorem hit_away (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (a b : S) (ab : a ≠ b) (x : (Sᶜ : Set V)) : ∃ c : S, c ≠ a ∧ HitWalk K (· ∈ S) c x := by
  let C := (K.induce Sᶜ).connectedComponentMk x
  obtain ⟨e,ne⟩ := exit_away cut C a b ab
  exact ⟨e.2.val,ne,(hitWalk_iff_contact x.property).mpr ⟨e.2.val.property,e.1.val,
    SimpleGraph.ConnectedComponent.exact e.1.property.symm,e.2.property⟩⟩

private theorem two_exits [Fintype V] (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (C : (K.induce Sᶜ).ConnectedComponent) (two : ∀ x : C.supp, Bivalent K x.val.val)
    (s t : S) (st : s ≠ t) :
    ∃ e f : Exit C, e.2.val ≠ f.2.val ∧ ∀ g : Exit C, g = e ∨ g = f := by
  obtain ⟨e,_⟩ := exit_away cut C s t st
  have alt : ∃ b : S, e.2.val ≠ b := by
    by_cases h : e.2.val = s
    · exact ⟨t,h ▸ st⟩
    · exact ⟨s,h⟩
  obtain ⟨b,hb⟩ := alt
  obtain ⟨f,hf⟩ := exit_away cut C e.2.val b hb
  have ne : e ≠ f := fun h => hf (h ▸ rfl)
  have full : ({e,f} : Finset (Exit C)) = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ,Finset.card_pair ne]; exact card_exits C two)
  refine ⟨e,f,hf.symm,fun g => ?_⟩
  have hg : g ∈ ({e,f} : Finset (Exit C)) := full ▸ Finset.mem_univ g
  simpa using hg

private def pieceOfExits (C : (K.induce Sᶜ).ConnectedComponent) (e f : Exit C)
    (ne : e.2.val ≠ f.2.val) (all : ∀ g : Exit C, g = e ∨ g = f) : Piece K S where
  comp := C
  left := e.2.val
  right := f.2.val
  distinct := fun h => ne (Subtype.ext h)
  boundary x t := by
    rw [hitWalk_iff_contact x.val.property]
    constructor
    · rintro ⟨ht,z,reach,zt⟩
      let g : Exit C := ⟨⟨z,(SimpleGraph.ConnectedComponent.sound reach).symm.trans x.property⟩,⟨t,ht⟩,zt⟩
      exact (all g).imp (congrArg fun h : Exit C => h.2.val.val) (congrArg fun h : Exit C => h.2.val.val)
    · rintro (rfl | rfl)
      · exact ⟨e.2.val.property,e.1.val,SimpleGraph.ConnectedComponent.exact (x.property.trans e.1.property.symm),e.2.property⟩
      · exact ⟨f.2.val.property,f.1.val,SimpleGraph.ConnectedComponent.exact (x.property.trans f.1.property.symm),f.2.property⟩

private def includeInner (P : Piece K S) : innerGraph P.comp →g P.augmented where
  toFun x := ⟨x.val.val,Or.inl ⟨x.val.property,x.property⟩⟩
  map_rel' h := Or.inl h

theorem augmented_connected (P : Piece K S) : P.augmented.Connected := by
  obtain ⟨z,hz⟩ := P.comp.nonempty_supp
  let x : P.comp.supp := ⟨z,hz⟩
  have paths (v : P.comp.supp) : P.augmented.Reachable (includeInner P x) (includeInner P v) :=
    (P.comp.connected_induce_supp.preconnected x v).map (includeInner P)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨includeInner P x,fun v => ?_⟩
  rcases v.property with inside | pin
  · exact paths ⟨⟨v.val,inside.choose⟩,inside.choose_spec⟩
  · have hit := (P.firstHits (show P.Inside z.val from ⟨z.property,hz⟩) v.val).mpr pin
    obtain ⟨_,u,path,adj⟩ := (hitWalk_iff_contact z.property).mp hit
    let y : P.comp.supp := ⟨u,(SimpleGraph.ConnectedComponent.sound path).symm.trans hz⟩
    exact (paths y).trans (SimpleGraph.Adj.reachable (show P.augmented.Adj (includeInner P y) v from Or.inl adj))

private theorem inside_bivalent (P : Piece K S) (x : P.dom) (inside : P.Inside x.val)
    (two : Bivalent K x.val) : Bivalent P.augmented x := by
  obtain ⟨a,b,ne,neighbors⟩ := two
  let a' : P.dom := ⟨a,P.neighbor_mem inside ((neighbors _).mpr (Or.inl rfl))⟩
  let b' : P.dom := ⟨b,P.neighbor_mem inside ((neighbors _).mpr (Or.inr rfl))⟩
  refine ⟨a',b',fun h => ne (congrArg Subtype.val h),fun y => ?_⟩
  have edges : P.augmented.Adj x y ↔ K.Adj x.val y.val :=
    ⟨fun h => h.resolve_right (fun bad => inside.choose bad.2.1),Or.inl⟩
  exact edges.trans ((neighbors y.val).trans (or_congr
    (show y.val = a'.val ↔ y = a' from Subtype.ext_iff.symm)
    (show y.val = b'.val ↔ y = b' from Subtype.ext_iff.symm)))

private theorem pin_bivalent (P : Piece K S) (a b : P.dom) (ha : a.val ∈ S) (hb : b.val ∈ S) (ne : a ≠ b)
    (pins : ∀ v, P.Pins v → v = a.val ∨ v = b.val) (y : P.comp.supp) (ya : K.Adj y.val.val a.val)
    (unique : ∀ z : P.comp.supp, K.Adj z.val.val a.val → z = y) : Bivalent P.augmented a := by
  let w := includeInner P y
  have wb : w ≠ b := fun h => y.val.property (show w.val ∈ S from h ▸ hb)
  refine ⟨w,b,wb,fun z => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rcases z.property with iz | pz
    · let u : P.comp.supp := ⟨⟨z.val,iz.choose⟩,iz.choose_spec⟩
      have adj : K.Adj a.val z.val := h.resolve_right (fun extra => iz.choose extra.2.2)
      exact Or.inl (congrArg (fun t : P.comp.supp => includeInner P t) (unique u adj.symm))
    · rcases pins z pz with h' | h'
      · exact (h.ne (Subtype.ext h'.symm)).elim
      · exact Or.inr (Subtype.ext h')
  · rcases h with rfl | rfl
    · exact Or.inl ya.symm
    · exact Or.inr ⟨ne,ha,hb⟩

private theorem single_neighbor {C : (K.induce Sᶜ).ConnectedComponent} (e f : Exit C)
    (ne : e.2.val ≠ f.2.val) (all : ∀ g : Exit C, g = e ∨ g = f) (z : C.supp)
    (h : K.Adj z.val.val e.2.val.val) : z = e.1 := by
  let g : Exit C := ⟨z,e.2.val,h⟩
  rcases all g with eq | eq
  · exact congrArg Sigma.fst eq
  · have h' := congrArg (fun d : Exit C => d.2.val) eq
    exact (ne h').elim

/-- Cada componente se convierte en un ciclo al añadir la arista entre sus
dos contactos, aun si la arista ya estaba presente en el grafo. -/
theorem component_cycle [Fintype V] (cut : ∀ a, (K.induce {v | v ≠ a}).Preconnected)
    (two : ∀ x ∉ S, Bivalent K x) (s t : S) (st : s ≠ t) (C : (K.induce Sᶜ).ConnectedComponent) :
    ∃ P : Piece K S, P.comp = C ∧ PairDetection.CycleOrder P.augmented := by
  obtain ⟨e,f,ne,all⟩ := two_exits cut C (fun x => two _ x.val.property) s t st
  let P := pieceOfExits C e f ne all
  have distinct : P.leftVertex ≠ P.rightVertex := fun h => P.distinct (congrArg (fun z : P.dom => z.val) h)
  refine ⟨P,rfl,cycle_order_of_bivalent (augmented_connected P) (fun v => ?_)⟩
  rcases v.property with inside | left | right
  · exact inside_bivalent P v inside (two v.val inside.choose)
  · obtain rfl : v = P.leftVertex := Subtype.ext left
    exact pin_bivalent P _ _ P.left.property P.right.property distinct (fun _ h => h) e.1 e.2.property
      (single_neighbor e f ne all)
  · obtain rfl : v = P.rightVertex := Subtype.ext right
    exact pin_bivalent P _ _ P.right.property P.left.property distinct.symm (fun _ h => h.symm) f.1 f.2.property
      (single_neighbor f e ne.symm (fun g => (all g).symm))

end DegreeTwo
end PlanarWL
