import PlanarWL.BundleContacts
import PlanarWL.EquatorOrder
import PlanarWL.RingDisks

/-! El orden de las ramas del anillo y la equivalencia generada por
contactos entre intermedios de haces distintos, en el grafo ambiente. -/

namespace PlanarWL.Article

open Matrix PolyhedralPins
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2))

def Occurrence.ringCorner : ZMod n ↪ V :=
  (ZMod.finEquiv n).symm.toEquiv.toEmbedding.trans o.corners

theorem Occurrence.ring_marked (marks : o.matchesSubdivision o.marks) (v : V) :
    o.marks.corner (profile G v v) ↔ v ∈ Set.range o.ringCorner := by
  rw [marks.1]
  exact ⟨fun ⟨i,h⟩ => ⟨ZMod.finEquiv n i,by simpa [Occurrence.ringCorner,Occurrence.corners] using h⟩,
    fun ⟨i,h⟩ => ⟨_,h⟩⟩

theorem cycle_neighbors_mod (size : 3 ≤ n) (i j : ZMod n) :
    (SimpleGraph.cycleGraph n).Adj ((ZMod.finEquiv n).symm j) ((ZMod.finEquiv n).symm i) ↔
      j = i-1 ∨ j = i+1 := by
  obtain ⟨l,rfl⟩ : ∃ l, n = l+3 := ⟨n-3,by omega⟩
  change (SimpleGraph.cycleGraph (l+3)).Adj j i ↔ _
  rw [SimpleGraph.cycleGraph_adj]
  change (j-i = 1 ∨ i-j = 1) ↔ _
  constructor
  · rintro (h | h)
    · right; linear_combination h
    · left; linear_combination -h
  · rintro (h | h)
    · right; linear_combination -h
    · left; linear_combination h

/-- La adyacencia del ciclo de ramas es visible también desde vértices
arbitrarios de la entrada. -/
theorem Occurrence.ring_visible (size : 3 ≤ n) (marks : o.matchesSubdivision o.marks) :
    VisibleCycle G o.cornerEdge (fun i : ℤ => o.ringCorner i) := by
  constructor
  · intro i h
    exact prev_ne_next size (i : ZMod n) (by simpa only [Int.cast_sub,Int.cast_add,Int.cast_one] using o.ringCorner.injective h)
  · intro i v
    simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    constructor
    · rintro ⟨a,b,edge,color⟩
      have on := (marks.1 _).mpr ⟨a,rfl⟩
      obtain ⟨j,rfl⟩ := (o.ring_marked marks v).mp (profile_right_endpoint (profile_reverse color) ▸ on)
      have adj := (o.cornerEdge_iff marks _ _).mpr (show o.cornerEdge (profile G (o.ringCorner j) (o.ringCorner i)) from ⟨a,b,edge,color⟩)
      exact ((cycle_neighbors_mod size i j).mp adj).imp (congrArg o.ringCorner) (congrArg o.ringCorner)
    · rintro (rfl | rfl)
      · exact (o.cornerEdge_iff marks _ _).mp ((cycle_neighbors_mod size _ _).mpr (Or.inl rfl))
      · exact (o.cornerEdge_iff marks _ _).mp ((cycle_neighbors_mod size _ _).mpr (Or.inr rfl))

/-- Paso generador de la equivalencia de la sección 5. La matriz de
incidencia detecta los contactos con el otro intermedio del mismo haz. -/
def ringLink (G : Graph V) (m : Marks) (x y : V) : Prop :=
  m.middle (profile G y y) ∧ 0 < outsideBundle G m x y

def ringClass (G : Graph V) (m : Marks) := Relation.ReflTransGen (ringLink G m)

theorem ringClass_agrees {W : Type} [Fintype W] (H : Graph W) (m : Marks) :
    Agrees G H (ringClass G m) (ringClass H m) := by
  have forward {A B : Type} [Fintype A] [Fintype B] {J : Graph A} {K : Graph B} {x y : A} {a b : B}
      (color : profile J x y = profile K a b) (walk : ringClass J m x y) : ringClass K m a b := by
    induction walk generalizing a b with
    | refl => exact (profile_diagonal color).mp rfl ▸ .refl
    | @tail i j _ link ih =>
      obtain ⟨f,hf⟩ := match_witnesses color
      exact (ih (hf i).1).tail ⟨profile_right_endpoint (hf i).2 ▸ link.1,
        outsideBundle_agrees J K m (hf i).2 ▸ link.2⟩
  exact fun _ _ _ _ h => propext ⟨forward h,forward h.symm⟩

omit [NeZero n] in
theorem Occurrence.ring_link_iff (marks : o.matchesSubdivision o.marks)
    (u v : (SimpleGraph.cycleGraph n).edgeSet × Fin 2) :
    ringLink G o.marks (o.midVertex u) (o.midVertex v) ↔
    SkeletonContact G.graph (markedSet G o.marks.skeleton) (o.midVertex u) (o.midVertex v) ∧ u.1 ≠ v.1 := by
  classical
  have off : ¬ o.marks.corner (profile G (o.midVertex v) (o.midVertex v)) := by
    intro h
    obtain ⟨i,hi⟩ := (marks.1 _).mp h
    exact o.mid_off v i hi.symm
  have zero : incidence G o.marks (o.midVertex u) (o.midVertex v) = 0 := by simp [incidence,indicator,off]
  have twins := o.same_bundle_iff marks u v
  dsimp only at twins
  simp [ringLink,outsideBundle,o.middle_at marks,zero,twins,indicator]
  split_ifs <;> simp_all

omit [NeZero n] in
theorem Occurrence.ring_class_sizes (size : 3 ≤ n) (u v : (SimpleGraph.cycleGraph n).edgeSet × Fin 2) :
    (Finset.univ.filter (ringClass G o.marks (o.midVertex u))).card =
    (Finset.univ.filter (ringClass G o.marks (o.midVertex v))).card := by
  classical
  obtain ⟨e,he⟩ := match_witnesses (o.subdivision_fiber (ring_marks n size o) u v)
  have rows (z : V) := iff_of_eq (ringClass_agrees (G := G) G o.marks (he z).1)
  let P := Finset.univ.filter (ringClass G o.marks (o.midVertex u))
  have image : P.map e.toEmbedding = Finset.univ.filter (ringClass G o.marks (o.midVertex v)) := by
    ext z
    obtain ⟨a,rfl⟩ := e.surjective z
    simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply,P,Finset.mem_filter,Finset.mem_univ,true_and] using rows a
  exact (Finset.card_map _).symm.trans (congrArg Finset.card image)

omit [NeZero n] in
/-- El color orientado de cada incidencia es el mismo. En particular,
las entradas del producto de la equivalencia por la incidencia coinciden
en los dos extremos de cualquier intermedio. -/
theorem Occurrence.ring_endpoint_counts (marks : o.matchesSubdivision o.marks)
    (u : (SimpleGraph.cycleGraph n).edgeSet × Fin 2) {a b : Fin n} (ha : a ∈ u.1.val) (hb : b ∈ u.1.val) :
    let E : Matrix V V ℕ := fun x y => if ringClass G o.marks x y then 1 else 0
    let I : Matrix V V ℕ := fun x y => if o.marks.middle (profile G x x) ∧
      o.marks.corner (profile G y y) ∧ o.marks.incident (profile G x y) then 1 else 0
    (E * I) (o.midVertex u) (o.corners a) = (E * I) (o.midVertex u) (o.corners b) := by
  dsimp only
  have eq := oriented_incidence_color o.marks.middle (o.middle_at marks u) (o.middle_off_corner marks b)
    ((marks.2.2 u a).mpr ha) ((marks.2.2 u b).mpr hb)
  change profile G (o.midVertex u) (o.corners a) = profile G (o.midVertex u) (o.corners b) at eq
  obtain ⟨f,hf⟩ := match_witnesses eq
  apply Fintype.sum_equiv f
  intro z
  obtain ⟨left,right⟩ := hf z
  simp only [ringClass_agrees (G := G) G o.marks left,profile_right_endpoint (profile_reverse right),
    profile_right_endpoint right,right]

end PlanarWL.Article
