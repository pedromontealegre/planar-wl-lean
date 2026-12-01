import PlanarWL.OneColorLinks

/-! En una clase de tres vecinos, las sumas de las tres filas de colores
son iguales. La simetría determina el color de cada pareja no ordenada. -/

namespace PlanarWL.Article

open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

noncomputable def unorientedName (J : SimpleGraph V) (a b : V) : Sym2 StableColor :=
  s(profile (uncolored J) a b,profile (uncolored J) b a)

theorem unoriented_symm (x y : V) : unorientedName J x y = unorientedName J y x := Sym2.eq_swap ..

theorem unoriented_of_pair {a b c d : V} (h : profile (uncolored J) a b = profile (uncolored J) c d) :
    unorientedName J a b = unorientedName J c d := by
  unfold unorientedName
  rw [h,profile_reverse h]

theorem names_of_unoriented {a b x y : V} (h : unorientedName J x y = unorientedName J a b) :
    edgeNames (uncolored J) a b (profile (uncolored J) x y) :=
  (Sym2.eq_iff.mp h).imp And.left And.left

namespace OneEdgeColor

/-- Si el grado es impar y hay un solo color diagonal, invertir una arista
conserva su color. En efecto, el número total de arcos salientes y entrantes
del color coincide y los dos números son constantes por vértice. -/
theorem symmetric_of_odd (one : OneEdgeColor J) (hom : OneVertexColor J) {a b : V} (ab : J.Adj a b)
    (odd : Odd (J.degree a)) : profile (uncolored J) a b = profile (uncolored J) b a := by
  classical
  let w (x y : V) : ℕ := if profile (uncolored J) x y = profile (uncolored J) a b then 1 else 0
  have out (x : V) : ∑ y, w x y = ∑ y, w a y := by
    obtain ⟨σ,hσ⟩ := match_witnesses (hom x a)
    exact Fintype.sum_equiv σ _ _ fun z => by simp only [w,(hσ z).1]
  have incoming (x : V) : ∑ y, w y x = ∑ y, w y a := by
    obtain ⟨σ,hσ⟩ := match_witnesses (hom x a)
    exact Fintype.sum_equiv σ _ _ fun z => by simp only [w,(hσ z).2]
  have totals : (∑ x : V, ∑ y : V, w x y) = ∑ x : V, ∑ y : V, w y x := Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ => out x),Finset.sum_congr rfl (fun x _ => incoming x)] at totals
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id] at totals
  have nv := J.degree_lt_card_verts a
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card V by omega) totals
  by_contra differ
  have split (y : V) : w a y + w y a = if J.Adj a y then 1 else 0 := by
    by_cases h : J.Adj a y
    · rcases one.compare ab h with s|s
      · simp [w,s,profile_reverse s,Ne.symm differ,h]
      · simp [w,s,profile_reverse s,Ne.symm differ,h]
    · have no (x y : V) (xy : ¬J.Adj x y) : profile (uncolored J) x y ≠ profile (uncolored J) a b :=
        fun v => xy ((adj_of_atom (profile_atom v)).mpr ab)
      simp [w,no _ _ h,no _ _ (fun e => h e.symm),h]
  have total := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun y _ => split y)
  rw [Finset.sum_add_distrib,eq] at total
  have deg : (∑ y : V, if J.Adj a y then 1 else 0 : ℕ) = J.degree a := by
    rw [Finset.sum_boole,←J.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp
  rw [deg] at total
  obtain ⟨j,hj⟩ := odd
  omega

theorem oriented_of_odd (one : OneEdgeColor J) (hom : OneVertexColor J) {a b : V} (ab : J.Adj a b)
    (odd : Odd (J.degree a)) {x y : V} (xy : J.Adj x y) :
    profile (uncolored J) x y = profile (uncolored J) a b := by
  rcases one.compare ab xy with h|h
  · exact h
  · exact h.trans (one.symmetric_of_odd hom ab odd).symm

end OneEdgeColor

private theorem three_rows (w : Fin 3 → Fin 3 → ℕ) (sym : ∀ i j, w i j = w j i)
    (diag : ∀ i, w i i = 0) (rows : ∀ i j, ∑ t, w i t = ∑ t, w j t) :
    ∀ i j u v, i ≠ j → u ≠ v → w i j = w u v := by
  have r₁ := rows 0 1
  have r₂ := rows 0 2
  simp only [Fin.sum_univ_three,diag] at r₁ r₂
  have a := sym 0 1
  have b := sym 0 2
  have c := sym 1 2
  intro i j u v n m
  have small : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases small i with rfl|rfl|rfl <;> rcases small j with rfl|rfl|rfl <;>
    rcases small u with rfl|rfl|rfl <;> rcases small v with rfl|rfl|rfl <;> first | contradiction | omega

/-- Las parejas de vecinos distintos de un vértice cúbico tienen un mismo
color hasta inversión si los tres arcos que salen del vértice tienen igual color. -/
theorem same_wedge_at {x : V} (three : J.degree x = 3)
    (arcs : ∀ a b : J.neighborSet x,
      profile (uncolored J) x a.val = profile (uncolored J) x b.val)
    {a b c d : J.neighborSet x} (ab : a ≠ b) (cd : c ≠ d) :
    unorientedName J a.val b.val = unorientedName J c.val d.val := by
  classical
  let color := unorientedName J a.val b.val
  let weight (u v : J.neighborSet x) : ℕ := if u ≠ v ∧ unorientedName J u.val v.val = color then 1 else 0
  let e := (Fintype.equivFinOfCardEq ((J.card_neighborSet_eq_degree x).trans three)).symm
  let w (i j : Fin 3) := weight (e i) (e j)
  have rows (i j : Fin 3) : ∑ t, w i t = ∑ t, w j t := by
    obtain ⟨σ,hσ⟩ := match_witnesses (arcs (e i) (e j))
    let f : J.neighborSet x ≃ J.neighborSet x := σ.subtypeEquiv fun z => adj_of_atom (profile_atom (hσ z).1)
    have eq : f (e i) = e j := Subtype.ext ((profile_diagonal (hσ (e i).val).2).mp rfl)
    apply Fintype.sum_equiv ((e.trans f).trans e.symm)
    intro z
    have names := unoriented_of_pair (profile_reverse (hσ (e z).val).2)
    change unorientedName J (e i).val (e z).val = unorientedName J (e j).val (f (e z)).val at names
    have comp : e (((e.trans f).trans e.symm) z) = f (e z) := e.apply_symm_apply _
    simp only [w,weight,comp,names,←eq,f.injective.ne_iff]
  have sym (i j : Fin 3) : w i j = w j i := by
    unfold w weight
    by_cases eq : e i = e j
    · simp [eq]
    · simp [eq,Ne.symm eq,unoriented_symm (e i).val (e j).val]
  have all := three_rows w sym (fun i => by simp [w,weight]) rows (e.symm a) (e.symm b) (e.symm c) (e.symm d)
    (e.symm.injective.ne ab) (e.symm.injective.ne cd)
  by_cases eq : unorientedName J a.val b.val = unorientedName J c.val d.val
  · exact eq
  · simp [w,weight,ab,cd,color,Ne.symm eq] at all

/-- Transporte de una cuña entre dos centros cúbicos. La igualdad de los
arcos se formula en el grafo original, incluso para dos clases diagonales. -/
theorem transport_wedge {x y a b c d : V} (ya : J.Adj y c) (yb : J.Adj y d) (cd : c ≠ d)
    (xb : J.Adj x b) (ab : a ≠ b) (three : J.degree y = 3)
    (arcs : ∀ u v : J.neighborSet y, profile (uncolored J) y u.val = profile (uncolored J) y v.val)
    (anchor : profile (uncolored J) x a = profile (uncolored J) y c) :
    unorientedName J a b = unorientedName J c d := by
  obtain ⟨σ,hσ⟩ := match_witnesses anchor
  have left : σ a = c := (profile_diagonal (hσ a).2).mp rfl
  have hit := (adj_of_atom (profile_atom (hσ b).1)).mp xb
  have ne : c ≠ σ b := left ▸ σ.injective.ne ab
  have eq := same_wedge_at (J:=J) three arcs (a:=⟨c,ya⟩) (b:=⟨_,hit⟩) (c:=⟨c,ya⟩) (d:=⟨d,yb⟩)
    (fun h => ne (congrArg Subtype.val h)) (fun h => cd (congrArg Subtype.val h))
  exact (unoriented_of_pair (profile_reverse (hσ b).2)).trans eq

end PlanarWL.Article
