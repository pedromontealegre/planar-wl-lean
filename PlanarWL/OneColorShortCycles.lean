import PlanarWL.OneColorWedges
import PlanarWL.OneColorShortFaces

/-! Los colores de los extremos de una cuña permiten transportar un cuadrado
y un pentágono. Euler proporciona el primer ciclo y la cota de orden. -/

namespace PlanarWL.Article
open Tutte
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

def NoTriangle (J : SimpleGraph V) : Prop := ∀ ⦃a b c⦄, J.Adj a b → J.Adj b c → ¬ J.Adj c a

def NoSquare (J : SimpleGraph V) : Prop := ∀ ⦃a b c d⦄, J.Adj a b → J.Adj b c → J.Adj c d →
  J.Adj d a → a ≠ c → b ≠ d → False

def CycleOfLength (J : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ e : ZMod n ↪ V, ∀ i, J.Adj (e i) (e (i+1))

omit [Fintype V] in
theorem shortInduced {p : ℕ} (size : p=4 ∨ p=5) (nt : NoTriangle J)
    (e : ZMod p ↪ V) (step : ∀ i, J.Adj (e i) (e (i+1))) : ∃ r : ShortRim J p, r.corner=e := by
  refine ⟨⟨e,step,?_⟩,rfl⟩
  have indices : ∀ i j : ZMod p, i=j ∨ j=i+1 ∨ i=j+1 ∨ j=i+1+1 ∨ i=j+1+1 := by
    rcases size with rfl|rfl <;> decide
  intro i j edge
  rcases indices i j with rfl|h|h|h|h
  · exact (edge.ne rfl).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (nt (step i) (step (i+1)) (h ▸ edge.symm)).elim
  · exact (nt (step j) (step (j+1)) (h ▸ edge)).elim

omit [Fintype V] in
theorem square_of_other (nt : NoTriangle J) (w : Wedge J) {d : V} (bd : J.Adj w.b d)
    (dc : J.Adj d w.c) (ne : w.a ≠ d) : ∃ r : ShortRim J 4, r.Anchored w := by
  let t : Fin 4 → V := ![w.a,w.b,d,w.c]
  have inj : Function.Injective t := by
    have ab := w.ab.ne
    have ac := w.ac.ne
    have bc := w.ne
    have db := bd.ne
    have cd := dc.ne
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [t,eq_comm]
  let e : ZMod 4 ↪ V := ⟨t,inj⟩
  have step (i : ZMod 4) : J.Adj (e i) (e (i+1)) := by
    change Fin 4 at i
    fin_cases i <;> first | exact w.ab | exact bd | exact dc | exact w.ac.symm
  obtain ⟨r,eq⟩ := shortInduced (Or.inl rfl) nt e step
  exact ⟨r,by rw [ShortRim.Anchored,eq]; exact ⟨rfl,rfl,rfl⟩⟩

omit [Fintype V] in
theorem pentagon_of_path (nt : NoTriangle J) (w : Wedge J) {u v : V} (bu : J.Adj w.b u)
    (uv : J.Adj u v) (vc : J.Adj v w.c) : ∃ r : ShortRim J 5, r.Anchored w := by
  have au : w.a ≠ u := fun eq => nt (eq ▸ uv) vc w.ac.symm
  have av : w.a ≠ v := fun eq => nt w.ab bu (eq ▸ uv)
  have bv : w.b ≠ v := fun eq => nt w.ab (eq ▸ vc) w.ac.symm
  have cu : w.c ≠ u := fun eq => nt w.ab (eq ▸ bu) w.ac.symm
  let t : Fin 5 → V := ![w.a,w.b,u,v,w.c]
  have inj : Function.Injective t := by
    have ab := w.ab.ne
    have ac := w.ac.ne
    have bc := w.ne
    have ub := bu.ne
    have vu := uv.ne
    have cv := vc.ne
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [t,eq_comm]
  let e : ZMod 5 ↪ V := ⟨t,inj⟩
  have step (i : ZMod 5) : J.Adj (e i) (e (i+1)) := by
    change Fin 5 at i
    fin_cases i <;> first | exact w.ab | exact bu | exact uv | exact vc | exact w.ac.symm
  obtain ⟨r,eq⟩ := shortInduced (Or.inr rfl) nt e step
  exact ⟨r,by rw [ShortRim.Anchored,eq]; exact ⟨rfl,rfl,rfl⟩⟩

omit [Fintype V] in
theorem cycle_of_boundary (f : SubdivisionBoundary (subdivision J 1)) {n : ℕ} (eq : f.length=n) :
    CycleOfLength J n := by
  subst n
  exact ⟨f.corner,fun i => (show s(f.corner i,f.corner (i+1)) ∈ J.edgeSet from
    boundary_edge_of_subdivision f i ▸ (f.middle i).1.property)⟩

omit [Fintype V] in
theorem square_forbidden (ns : NoSquare J) (cycle : CycleOfLength J 4) : False := by
  obtain ⟨e,h⟩ := cycle
  exact ns (h 0) (h 1) (h 2) (h 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))

theorem cubic_sizes (pl : Planar J) (con : J.Connected) (three : ThreeConnected J)
    (reg : ∀ x, J.degree x=3) (nt : NoTriangle J) :
    8 ≤ Fintype.card V ∧ (NoSquare J → 20 ≤ Fintype.card V ∧ CycleOfLength J 5) := by
  classical
  obtain ⟨pos,draw⟩ := pl
  have size := three.1
  have del (v : V) : (J.induce {x | x ≠ v}).Preconnected := by
    have h := three.2 {v} (by simp)
    rwa [show {x : V | x ∉ ({v} : Finset V)} = {x | x ≠ v} by ext; simp] at h
  obtain ⟨_,m,_,_,euler,⟨map⟩⟩ := midpoint_face_map planeSubdivisionFaces draw (by omega) del
    (two_distinct_neighbors (by omega) con.preconnected fun a => not_not.mpr (del a))
  have bound (k : ℕ) (h : ∀ i, k ≤ (map.face i).length) : m*k ≤ 2*Fintype.card J.edgeSet := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
    rw [map.sum_lengths] at sum
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,
      Fintype.card_prod,mul_one] using sum
  have handshake := regular_handshake reg
  have four (i : Fin m) : 4 ≤ (map.face i).length := by
    have h := single_subdivision_face_long (map.face i)
    by_contra! lt
    obtain ⟨_,_,_,ab,bc,ca⟩ := triangle_of_face (f:=map.face i) (by omega)
    exact nt ab bc ca
  have b4 := bound 4 four
  refine ⟨by omega,fun ns => ?_⟩
  have five (i : Fin m) : 5 ≤ (map.face i).length := by
    have h := four i
    by_contra! lt
    exact square_forbidden ns (cycle_of_boundary _ (by omega : (map.face i).length=4))
  have b5 := bound 5 five
  refine ⟨by omega,?_⟩
  by_contra none
  have b6 := bound 6 (fun i => by
    have h := five i
    by_contra! lt
    exact none (cycle_of_boundary _ (by omega : (map.face i).length=5)))
  omega

theorem square_of_names (nt : NoTriangle J) {w t : Wedge J} (d : V) (bd : J.Adj w.b d)
    (dc : J.Adj d w.c) (ne : w.a ≠ d) (names : unorientedName J w.b w.c = unorientedName J t.b t.c) :
    ∃ r : ShortRim J 4, r.Anchored t := by
  classical
  let A (x y : V) := {v : V // J.Adj x v ∧ J.Adj v y}
  have count : 2 ≤ Fintype.card (A w.b w.c) := by
    let u : A w.b w.c := ⟨w.a,w.ab.symm,w.ac⟩
    let v : A w.b w.c := ⟨d,bd,dc⟩
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u,v,fun h => ne (congrArg Subtype.val h)⟩⟩
  have target : 2 ≤ Fintype.card (A t.b t.c) := by
    rcases names_of_unoriented names with h|h
    · exact (Fintype.card_congr (OneEdgeColor.commonEquiv h)) ▸ count
    · have eq := Fintype.card_congr (OneEdgeColor.commonEquiv h)
      let rev : A t.c t.b ≃ A t.b t.c := Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨h.2.symm,h.1.symm⟩,
        fun h => ⟨h.2.symm,h.1.symm⟩⟩
      exact (eq.trans (Fintype.card_congr rev)) ▸ count
  letI : Nontrivial (A t.b t.c) := Fintype.one_lt_card_iff_nontrivial.mp target
  let u : A t.b t.c := ⟨t.a,t.ab.symm,t.ac⟩
  obtain ⟨v,hv⟩ := exists_ne u
  exact square_of_other nt t v.property.1 v.property.2 (fun h => hv (Subtype.ext h.symm))

theorem pentagon_of_names (nt : NoTriangle J) {w t : Wedge J} (r : ShortRim J 5) (atW : r.Anchored w)
    (names : unorientedName J w.b w.c = unorientedName J t.b t.c) : ∃ q : ShortRim J 5, q.Anchored t := by
  let path (a b : V) := ∃ u v, J.Adj a u ∧ J.Adj u v ∧ J.Adj v b
  have move {a b c d : V} (eq : profile (uncolored J) a b = profile (uncolored J) c d) (h : path a b) : path c d := by
    obtain ⟨u,v,au,uv,vb⟩ := h
    obtain ⟨σ,hs⟩ := match_witnesses eq
    let z := OneEdgeColor.commonEquiv (hs u).2 ⟨v,uv,vb⟩
    exact ⟨σ u,z.val,(adj_of_atom (profile_atom (hs u).1)).mp au,z.property⟩
  have h : path w.b w.c := by
    rw [←atW.2.1,←atW.2.2]
    exact ⟨_,_,r.step 1,r.step 2,r.step 3⟩
  rcases names_of_unoriented names with eq|eq
  · obtain ⟨_,_,a,b,c⟩ := move eq h
    exact pentagon_of_path nt t a b c
  · obtain ⟨_,_,a,b,c⟩ := move eq h
    exact pentagon_of_path nt t c.symm b.symm a.symm

end PlanarWL.Article
