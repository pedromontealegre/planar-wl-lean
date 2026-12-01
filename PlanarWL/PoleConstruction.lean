import PlanarWL.Article
import PlanarWL.PoleSectors
import PlanarWL.RegularSectors

/-! La construcción de los dos polos en la sección 5 del artículo. -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {m : ℕ} [NeZero m]

private theorem pole_point_injective (size : 3 ≤ m) (mark : StableColor → Prop) (c : ZMod m ↪ V)
    {a b : V} (ab : a ≠ b) (F : Set V) (marked : markedSet G mark = F)
    (parts : ∀ v ∈ F, v = a ∨ v = b ∨ v ∈ Set.range c)
    (reaches : ∀ v, ∃ u ∈ F, G.graph.Reachable v u)
    (rows : Function.Injective (boundaryWeights G F))
    (sectors : ∀ x, ∃ i, ∀ j, 0 < boundaryWeights G F x (c j) → j = i ∨ j = i+1) :
    Function.Injective (harmonicPolePoint G mark c a b) := by
  classical
  intro x y same
  let p := harmonicPlacement G F (equatorPins c)
  let z := harmonicPlacement G F (poleHeight a b)
  change ((harmonicPlacement G (markedSet G mark) (equatorPins c) x).1,
    (harmonicPlacement G (markedSet G mark) (equatorPins c) x).2,harmonicPlacement G (markedSet G mark) (poleHeight a b) x) =
    ((harmonicPlacement G (markedSet G mark) (equatorPins c) y).1,
    (harmonicPlacement G (markedSet G mark) (equatorPins c) y).2,harmonicPlacement G (markedSet G mark) (poleHeight a b) y) at same
  rw [marked] at same
  have xy : p x = p y := Prod.ext (congrArg (fun t : Point3 => t.1) same) (congrArg (fun t : Point3 => t.2.1) same)
  have hxy : z x = z y := congrArg (fun t : Point3 => t.2.2) same
  have equator := equatorial_weights_of_equal_projection c size (sectors x) (sectors y) xy
  let w := boundaryWeights G F
  let delta (v : V) := w x v - w y v
  have off (v : V) (na : v ≠ a) (nb : v ≠ b) : delta v = 0 := by
    apply sub_eq_zero.mpr
    by_cases on : v ∈ F
    · obtain h | h | ⟨j,rfl⟩ := parts v on
      · exact (na h).elim
      · exact (nb h).elim
      · exact equator j
    · change hitLimit _ _ _ _ _ = hitLimit _ _ _ _ _
      simp only [hitLimit_boundary_value G (· ∈ F) _ v (Or.inr on),on,false_and,indicator,if_false]
  have height (v : V) : z v = w v a - w v b := by
    change (∑ u, w v u • poleHeight a b u) = _
    rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset V)),Finset.sum_pair ab]
    · simp [poleHeight,Ne.symm ab,sub_eq_add_neg]
    · intro u _ away
      have h : u ≠ a ∧ u ≠ b := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using away
      simp [poleHeight,h.1,h.2]
  have total : ∑ v, delta v = 0 := by
    simp only [delta,Finset.sum_sub_distrib,w,hitLimit_row_sum G _ reaches,sub_self]
  have sum : delta a + delta b = 0 := by
    have restrict : (∑ v ∈ ({a,b} : Finset V), delta v) = ∑ v, delta v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ away
      have h : v ≠ a ∧ v ≠ b := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using away
      exact off v h.1 h.2
    simpa only [Finset.sum_pair ab] using restrict.trans total
  rw [height,height] at hxy
  dsimp only [delta] at sum
  apply rows
  funext v
  by_cases ha : v=a
  · subst v; change w x a = w y a; linarith
  by_cases hb : v=b
  · subst v; change w x b = w y b; linarith
  exact sub_eq_zero.mp (off v ha hb)

/-- Los datos del dibujo, incluidos el orden visible, los sectores y la
inyectividad global, para toda aparición clasificada de K₂,m. -/
theorem pole_drawings_of_plane_theorems (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    (tutte : Tutte.RegularDiskTutte) (minor : ForbidsK33Minor) : PoleDrawings := by
  classical
  intro V _ G planar three m size o
  letI : NeZero m := ⟨by omega⟩
  intro marks
  have exclude (h : HasK33ContactModel G.graph) := minor G.graph planar (contact_minor h)
  obtain ⟨e,visible,nb⟩ := o.equator_order size three exclude
  let c := e.toEmbedding.trans o.equatorial
  let F := Set.range o.vertex
  let mark := fun r => o.marks.middle r ∨ o.marks.corner r
  have marked : markedSet G mark = F := (o.support_marked marks).symm
  have range_eq : Set.range c = Set.range o.equatorial := (Set.range_comp o.equatorial e).trans (by rw [e.range_eq_univ,Set.image_univ])
  have poles (v : V) : (∃ i, o.vertex (.inl i) = v) ↔ v = o.pole 0 ∨ v = o.pole 1 := by
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Occurrence.pole]
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have parts (v : V) (h : v ∈ F) : v = o.pole 0 ∨ v = o.pole 1 ∨ v ∈ Set.range c := by
    obtain ⟨i | j,rfl⟩ := h
    · rcases (poles _).mp ⟨i,rfl⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (range_eq.symm ▸ (show o.vertex (.inr j) ∈ Set.range o.equatorial from ⟨j,rfl⟩)))
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have reaches (v : V) : ∃ u ∈ F, G.graph.Reachable v u :=
    ⟨o.pole 0,⟨.inl 0,rfl⟩,G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  have sectors := o.equator_sector exclude e nb
  have northSouth (a : Fin 2) : o.pole a ∉ Set.range c := by
    rintro ⟨i,h⟩
    exact o.pole_off a (e i) h.symm
  let d : PoleDisks G m := {
    equator := c, north := o.pole 0, south := o.pole 1, apart := o.pole_apart,
    northOff := northSouth 0, southOff := northSouth 1, color := o.poleTraceColor, visible := visible,
    equatorMark := o.marks.middle, poleMark := o.marks.corner,
    middle := fun v => (marks.2 v).trans (range_eq ▸ Iff.rfl), ends := fun v => (marks.1 v).trans (poles v),
    sector := marked.symm ▸ sectors,
    injective := pole_point_injective size mark c o.pole_apart F marked parts reaches
      (o.pole_rows jordan fary tutte size planar three exclude) sectors }
  refine ⟨d,rfl,rfl,?_,range_eq⟩
  ext v
  exact (Set.mem_insert_iff ..).trans (poles v).symm

end PlanarWL.Article
