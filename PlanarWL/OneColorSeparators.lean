import PlanarWL.OneColorShortCycles
import PlanarWL.ContactBranches
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! La bipartición del lema 17. Un separador estable tendría que tocar
todas las aristas, lo que excluyen un bloque terminal y un fragmento mínimo. -/

namespace PlanarWL.Article
open Tutte
open scoped Classical
variable {V : Type} [Fintype V] {J : SimpleGraph V}

theorem OneEdgeColor.threeConnected (one : OneEdgeColor J) (con : J.Connected) (dense : ∀ x, 3 ≤ J.degree x) :
    ThreeConnected J := by
  classical
  obtain ⟨v⟩ := con.nonempty
  have hits (P : V → Prop) (stable : ∀ {x y}, profile (uncolored J) x x = profile (uncolored J) y y → (P x ↔ P y))
      {a : V} (marked : P a) {x y : V} (edge : J.Adj x y) : P x ∨ P y := by
    obtain ⟨b,ab⟩ := one.incident con a
    rcases one.compare ab edge with h|h
    · exact Or.inl ((stable (profile_right_endpoint (profile_reverse h))).mpr marked)
    · exact Or.inr ((stable (profile_right_endpoint h)).mpr marked)
  have outside (x : V) (D : Finset V) (small : D.card ≤ 2) : ∃ y, J.Adj x y ∧ y ∉ D := by
    by_contra! all
    have h := Finset.card_le_card (show J.neighborFinset x ⊆ D from fun y hy => all y ((J.mem_neighborFinset _ _).mp hy))
    rw [J.card_neighborFinset_eq_degree] at h
    have := dense x
    omega
  have cut (a : V) : ¬ CutBlocks.Cut J a := by
    intro ca
    obtain ⟨b,x,leaf⟩ := CutBlocks.exists_leaf con.preconnected ⟨a,ca⟩
    obtain ⟨y,xy,hb⟩ := outside x {b} (by simp)
    have mark := hits (CutBlocks.Cut J) (fun h => (profile_preconnected_delete h).not) ca xy
    exact mark.elim (CutBlocks.leaf_not_cut leaf) (CutBlocks.leaf_not_cut (CutBlocks.neighbor_leaf leaf xy (by simpa using hb)))
  apply threeConnected_of_no_pair ((dense v).trans_lt (J.degree_lt_card_verts v)) con.preconnected cut
  intro split
  obtain ⟨a,b,sep⟩ := (hasSeparatingPair_iff J).mp split
  have del := fun a => not_not.mp (cut a)
  obtain ⟨B,fb,_⟩ := Fragments.fragment_of_separates con.preconnected del sep
  let U := Finset.univ.filter (Fragments.Fragment J)
  have mem (D : Finset V) : D ∈ U ↔ Fragments.Fragment J D := by simp [U]
  obtain ⟨A,ha,minimal⟩ := Finset.exists_min_image U Finset.card ⟨B,(mem B).mpr fb⟩
  have fa := (mem A).mp ha
  have clean {x : V} (hx : x ∈ A) := Fragments.minimal_avoids_separators con.preconnected del
    (fun x h => by have eq := (DegreeTwo.bivalent_iff_degree J x).mp h; have := dense x; omega)
    fa (fun D f => minimal D ((mem D).mpr f)) hx
  obtain ⟨x,hx⟩ := fa.inside
  obtain ⟨y,xy,hy⟩ := outside x (Fragments.boundary J A) fa.order.le
  have inside : y ∈ A := by_contra fun h => hy ((Fragments.mem_boundary J).mpr ⟨h,x,hx,xy⟩)
  have mark := hits (· ∈ PairDetection.separatorVertices J) (fun h => PairDetection.separator_vertices_stable (uncolored J) h)
    (a:=a) ⟨b,sep⟩ xy
  exact mark.elim (clean hx) (clean inside)

/-- En el caso bipartito hay un cuadrado. Una cara de longitud menor que
seis existe por Euler y el grado mínimo. Su longitud es par. -/
theorem square_of_bipartite (pl : Planar J) (con : J.Connected) (three : ThreeConnected J)
    (dense : ∀ x, 3 ≤ J.degree x) (color : J.Coloring Bool) : CycleOfLength J 4 := by
  classical
  obtain ⟨p,draw⟩ := pl
  have size := three.1
  have del (v : V) : (J.induce {x | x ≠ v}).Preconnected := by
    have h := three.2 {v} (by simp)
    rwa [show {x : V | x ∉ ({v} : Finset V)} = {x | x ≠ v} by ext; simp] at h
  obtain ⟨_,m,_,_,euler,⟨map⟩⟩ := midpoint_face_map planeSubdivisionFaces draw (by omega) del
    (two_distinct_neighbors (by omega) con.preconnected fun a => not_not.mpr (del a))
  have large := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => dense x)
  rw [J.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card] at large
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at large
  obtain ⟨i,hi⟩ : ∃ i, (map.face i).length ≤ 5 := by
    by_contra! all
    have lengths := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (show 6 ≤ (map.face i).length from all i))
    rw [map.sum_lengths] at lengths
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,Fintype.card_prod,mul_one] at lengths
    omega
  have low := single_subdivision_face_long (map.face i)
  have forbid {n} (cycle : CycleOfLength J n) (odd : n=3 ∨ n=5) : False := by
    obtain ⟨e,step⟩ := cycle
    let b (i : ZMod n) := color (e i)
    have alternates (i : ZMod n) : b i ≠ b (i+1) := color.valid (step i)
    have even : ∀ b : ZMod n → Bool, ¬ (∀ i, b i ≠ b (i+1)) := by
      rcases odd with rfl|rfl <;> decide
    exact even b alternates
  rcases (show (map.face i).length=3 ∨ (map.face i).length=4 ∨ (map.face i).length=5 by omega) with h|h|h
  · exact (forbid (cycle_of_boundary _ h) (Or.inl rfl)).elim
  · exact cycle_of_boundary _ h
  · exact (forbid (cycle_of_boundary _ h) (Or.inr rfl)).elim

/-- Hall aplicado a una familia de incidencia con cotas uniformes en
ambos lados. Se usa al tomar menores de los grafos de incidencia. -/
theorem distinct_incident {I A : Type} [Fintype I] [Fintype A] (R : I → A → Prop) (k : ℕ) (pos : 0 < k)
    (left : ∀ i, k ≤ Fintype.card {a // R i a}) (right : ∀ a, Fintype.card {i // R i a} ≤ k) :
    ∃ f : I ↪ A, ∀ i, R i (f i) := by
  classical
  let N (i : I) := Finset.univ.filter (R i)
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp (by
    intro S
    let T := S.biUnion N
    have hi (i : I) (h : i ∈ S) : T.bipartiteAbove R i = N i := by
      ext a
      simp only [Finset.bipartiteAbove,Finset.mem_filter,T,Finset.mem_biUnion,N,Finset.mem_univ,true_and]
      exact ⟨And.right,fun r => ⟨⟨i,h,r⟩,r⟩⟩
    have le := Finset.card_nsmul_le_card_nsmul (R:=ℕ) R (s:=S) (t:=T) (m:=k) (n:=k)
      (fun i h => by rw [hi i h]; simpa only [N,Fintype.card_subtype] using left i)
      (fun a _ => by
        have sub : S.bipartiteBelow R a ⊆ Finset.univ.filter (fun i => R i a) := fun i h =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
        exact (Finset.card_le_card sub).trans (by simpa only [Fintype.card_subtype] using right a))
    exact Nat.le_of_mul_le_mul_right (by simpa only [smul_eq_mul] using le) pos)
  exact ⟨⟨f,inj⟩,fun i => (Finset.mem_filter.mp (hf i)).2⟩

end PlanarWL.Article
