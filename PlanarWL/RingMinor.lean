import PlanarWL.RingFaces
import PlanarWL.ContactBranches

/-! Exclusión de las clases unitarias en el anillo. Los conectores hacia
una tercera rama producen un menor bipartito con 3n vértices y 6n aristas. -/

namespace PlanarWL.Article

open PolyhedralPins
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

/-- Una componente está en una cara grande, o en la lente de un único haz.
Solo se registra aquí la pertenencia de sus contactos al contorno correspondiente. -/
def RingContours.patch_faces : Prop :=
  let F := markedSet G o.marks.skeleton
  ∀ z : {v // v ∉ F},
    (∃ side, ∀ s i, d.pin s i ∈ contacts G.graph (patchSet G.graph F z) → s = side) ∨
    (∃ k : ZMod n, (∀ s i, d.pin s i ∈ contacts G.graph (patchSet G.graph F z) → i=k) ∧
      ∀ j, o.ringCorner j ∈ contacts G.graph (patchSet G.graph F z) → j=k ∨ j=k+1)

private theorem RingContours.edge_index (size : 3 ≤ n) {s t : Bool} {i j : ZMod n}
    (e : (d.mid (s,i)).1 = (d.mid (t,j)).1) : i=j := by
  let f := (ZMod.finEquiv n).symm
  have eq : s(f i,f (i+1)) = s(f j,f (j+1)) := (d.endpoints s i).symm.trans ((congrArg Subtype.val e).trans (d.endpoints t j))
  rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨h,g⟩
  · exact f.injective h
  · have h₁ := f.injective h
    have h₂ := f.injective g
    exact (prev_ne_next size j (by linear_combination h₁ - h₂)).elim

private theorem RingContours.third_corner (marks : o.matchesSubdivision o.marks) (size : 3 ≤ n)
    (three : ThreeConnected G.graph) (none : ∀ x y : V, x ≠ y → ¬ ringLink G o.marks x y)
    (a : Bool × ZMod n) : ∃ j : ZMod n, j ≠ a.2 ∧ j ≠ a.2+1 ∧
      SkeletonContact G.graph (markedSet G o.marks.skeleton) (d.pin a.1 a.2) (o.ringCorner j) := by
  obtain ⟨s,i⟩ := a
  have pos := o.outsideBundle_positive marks (by simpa using size) three (d.mid (s,i))
  obtain ⟨z,hz⟩ : ∃ z, 0 < outsideBundle G o.marks (d.pin s i) z := by
    apply not_forall_not.mp
    intro h
    exact (not_le_of_gt pos) (Finset.sum_nonpos fun z _ => le_of_not_gt (h z))
  have data : SkeletonContact G.graph (markedSet G o.marks.skeleton) (d.pin s i) z ∧
      incidence G o.marks (d.pin s i) z = 0 := by
    by_cases c : SkeletonContact G.graph (markedSet G o.marks.skeleton) (d.pin s i) z
    · refine ⟨c,?_⟩
      by_contra off
      simp [outsideBundle,indicator,off] at hz
    · simp [outsideBundle,indicator,c] at hz
  have corners : o.marks.corner (profile G z z) :=
    (show o.marks.corner _ ∨ o.marks.middle _ from data.1.2.1).resolve_right fun mid =>
      none _ _ data.1.2.2.1 ⟨mid,hz⟩
  obtain ⟨j,rfl⟩ := (o.ring_marked marks z).mp corners
  have zero := data.2
  change incidence G o.marks (o.midVertex (d.mid (s,i))) (o.ringCorner j) = 0 at zero
  rw [o.incidence_ends marks _ (d.endpoints s i)] at zero
  change indicator (o.ringCorner j = o.ringCorner i ∨ o.ringCorner j = o.ringCorner (i+1)) = 0 at zero
  by_cases same : j=i ∨ j=i+1
  · simp [indicator,same] at zero
  · exact ⟨j,fun h => same (Or.inl h),fun h => same (Or.inr h),data.1⟩

/-- El argumento de Euler produce un contacto entre haces distintos sin
suponer que la relación de contactos ya tenga clases no triviales. -/
theorem RingContours.has_link (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (marks : o.matchesSubdivision o.marks) (size : 3 ≤ n)
    (faces : d.patch_faces) : ∃ x y : V, x ≠ y ∧ ringLink G o.marks x y := by
  classical
  apply Classical.byContradiction
  intro empty
  have none (x y : V) (ne : x ≠ y) (h : ringLink G o.marks x y) := empty ⟨x,y,ne,h⟩
  choose extra offA offB extraEdge using d.third_corner marks size three none
  let M := Bool × ZMod n
  let vertex (u : M) := d.pin u.1 u.2
  let F := markedSet G o.marks.skeleton
  let E (u : M) : Set V := contactBranch G.graph F (vertex u) (o.ringCorner (extra u))
  let N (u : M) : Finset (ZMod n) := {u.2, u.2+1, extra u}
  have nonzero : (1 : ZMod n) ≠ 0 := by
    haveI : Fact (1 < n) := ⟨by omega⟩
    intro h
    have v := congrArg ZMod.val h
    simp [ZMod.val_one] at v
  have cnt (u : M) : (N u).card = 3 := by
    simp [N,Ne.symm (offA u),Ne.symm (offB u),nonzero]
  have middleOn (u : M) : vertex u ∈ F := Or.inr (o.middle_at marks _)
  have cornerOn (i : ZMod n) : o.ringCorner i ∈ F := Or.inl ((o.ring_marked marks _).mpr ⟨i,rfl⟩)
  have separates (u v : M) (ne : u ≠ v) : Disjoint (E u) (E v) := by
    apply Set.disjoint_left.mpr
    intro z hu hv
    by_cases pin : z ∈ F
    · exact ne (d.pin_inj ((contactBranch_pin pin hu).symm.trans (contactBranch_pin pin hv)))
    have notU : z ≠ vertex u := fun h => pin (h ▸ middleOn u)
    have notV : z ≠ vertex v := fun h => pin (h ▸ middleOn v)
    obtain ⟨_,zu,eu⟩ := hu.resolve_left notU
    obtain ⟨_,zv,ev⟩ := hv.resolve_left notV
    have unequal : vertex u ≠ vertex v := fun h => ne (d.pin_inj h)
    have contact := patch_pin_contact unequal zu zv
    have sameEdge : (d.mid u).1 = (d.mid v).1 := Classical.byContradiction fun off =>
      none _ _ unequal ((o.ring_link_iff marks _ _).mpr ⟨contact,off⟩)
    have index := d.edge_index size sameEdge
    rcases faces ⟨z,pin⟩ with ⟨s,side⟩ | ⟨k,order,corners⟩
    · exact ne (Prod.ext ((side _ _ zu).trans (side _ _ zv).symm) index)
    · have ik := order _ _ zu
      rcases corners _ eu with h | h
      · exact offA u (h.trans ik.symm)
      · exact offB u (h.trans (congrArg (·+1) ik.symm))
  have original (u : M) (i : ZMod n) (h : i=u.2 ∨ i=u.2+1) : G.graph.Adj (vertex u) (o.ringCorner i) := by
    have m : (ZMod.finEquiv n).symm i ∈ (d.mid u).1.val := by
      rw [d.endpoints,Sym2.mem_iff]
      exact h.imp (congrArg _) (congrArg _)
    exact (names_are_edges o.edge ((marks.2.2 (d.mid u) _).mpr m))
  have adjacent (u : M) (i : ZMod n) (h : i ∈ N u) : ∃ x ∈ E u, G.graph.Adj x (o.ringCorner i) := by
    simp only [N,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact ⟨vertex u,Or.inl rfl,original u i (Or.inl h)⟩
    · exact ⟨vertex u,Or.inl rfl,original u i (Or.inr h)⟩
    · exact h ▸ contactBranch_edge (extraEdge u)
  let branch : ZMod n ⊕ M → Set V := Sum.elim (fun i => {o.ringCorner i}) E
  have cross (i : ZMod n) (u : M) : Disjoint {o.ringCorner i} (E u) :=
    Set.disjoint_singleton_left.mpr fun h => o.mid_off _ _ (contactBranch_pin (cornerOn i) h).symm
  have model : MinorModel (bipartiteNeighbors N) G.graph := by
    refine ⟨branch,?_,?_,?_⟩
    · rintro (i|u)
      · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        exact ⟨⟨o.ringCorner i,rfl⟩,fun z => (show (⟨o.ringCorner i,rfl⟩ : branch (.inl i)) = z from Subtype.ext z.property.symm) ▸ .refl _⟩
      · exact contactBranch_connected _ _
    · rintro (i|u) (j|v) ne
      · exact Set.disjoint_singleton_right.mpr fun h => ne (congrArg Sum.inl (o.ringCorner.injective (Set.mem_singleton_iff.mp h).symm))
      · exact cross i v
      · exact (cross j u).symm
      · exact separates u v (fun h => ne (congrArg Sum.inr h))
    · rintro (i|u) (j|v) edge
      · exact False.elim edge
      · obtain ⟨x,h,adj⟩ := adjacent v i edge
        exact ⟨o.ringCorner i,rfl,x,h,adj.symm⟩
      · obtain ⟨x,h,adj⟩ := adjacent u j edge
        exact ⟨x,h,o.ringCorner j,rfl,adj⟩
      · exact False.elim edge
  have bound := euler G.graph N planar ⟨model⟩ (by simp [M]; omega)
  simp only [cnt,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card,smul_eq_mul,M] at bound
  omega

end PlanarWL.Article
