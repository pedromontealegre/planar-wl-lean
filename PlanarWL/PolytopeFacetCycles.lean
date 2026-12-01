import PlanarWL.PolytopeEdgeFacets
import PlanarWL.EquatorOrder

/-! Las esquinas de una faceta forman un ciclo inducido. En el plano de la
faceta, la figura de cada vértice es un segmento y sus dos extremos son
los dos vecinos. El complemento es conexo por los caminos de altura. -/

namespace PlanarWL.Article.Polytope

open Set Matrix
open scoped Classical
noncomputable section

/-- En dimensión tres, el núcleo de dos ecuaciones lineales independientes
tiene dimensión uno. Un vector no nulo de ese núcleo lo genera. -/
private theorem common_line {n h d v : Vec} (ind : LinearIndependent ℝ ![n,h]) (dn : d ≠ 0)
    (nd : d ⬝ᵥ n = 0) (hd : d ⬝ᵥ h = 0) (nv : v ⬝ᵥ n = 0) (hv : v ⬝ᵥ h = 0) :
    ∃ t : ℝ, t • d = v := by
  by_contra! none
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![d,v]
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![n,h]
  have rows : LinearIndependent ℝ A.row := (LinearIndependent.pair_iff' dn).mpr none
  have normals : LinearIndependent ℝ B.row := ind
  have zero : A * B.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  have small := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  rw [Matrix.rank_transpose,rows.rank_matrix,normals.rank_matrix,Fintype.card_fin,Fintype.card_fin] at small
  omega

/-- En una familia finita de puntos distintos de una recta, exactamente los
dos extremos pueden maximizar estrictamente un funcional lineal. -/
private theorem line_extremes {I : Type} [Fintype I] {R : I → Vec} (inj : Function.Injective R)
    (a b : I) (ab : a ≠ b) {base d : Vec} (dn : d ≠ 0) (line : ∀ k, ∃ t : ℝ, R k = base+t • d) :
    ∃ l r : I, l ≠ r ∧ ∀ k, (∃ w : Vec, ∀ j, j ≠ k → R j ⬝ᵥ w < R k ⬝ᵥ w) ↔ k=l ∨ k=r := by
  choose t coords using line
  have unique : Function.Injective t := fun {i j} eq => inj (by rw [coords i,coords j,eq])
  obtain ⟨l,_,lo⟩ := Finset.univ.exists_min_image t ⟨a,Finset.mem_univ _⟩
  obtain ⟨r,_,hi⟩ := Finset.univ.exists_max_image t ⟨b,Finset.mem_univ _⟩
  have low (k) := lo k (Finset.mem_univ _)
  have high (k) := hi k (Finset.mem_univ _)
  have distinct : l ≠ r := by
    rintro rfl
    exact ab (unique ((le_antisymm (high a) (low a)).trans (le_antisymm (low b) (high b))))
  have form (k) (w : Vec) : R k ⬝ᵥ w = base ⬝ᵥ w + t k*(d ⬝ᵥ w) := by
    rw [coords k,add_dotProduct,smul_dotProduct,smul_eq_mul]
  have pos : 0 < d ⬝ᵥ d := (dotProduct_self_star_pos_iff (v := d)).mpr dn
  refine ⟨l,r,distinct,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨w,peak⟩
    by_cases sign : 0 ≤ d ⬝ᵥ w
    · right
      by_contra ne
      have lt := peak r (Ne.symm ne)
      rw [form,form] at lt
      linarith only [lt,mul_le_mul_of_nonneg_right (high k) sign]
    · left
      by_contra ne
      have lt := peak l (Ne.symm ne)
      rw [form,form] at lt
      linarith only [lt,mul_le_mul_of_nonpos_right (low k) (le_of_not_ge sign)]
  · rintro (rfl|rfl)
    · refine ⟨-d,fun j ne => ?_⟩
      have lt := lt_of_le_of_ne (low j) (fun eq => ne (unique eq.symm))
      rw [form,form]
      simp only [dotProduct_neg]
      exact add_lt_add_left (mul_lt_mul_of_neg_right lt (neg_neg_of_pos pos)) _
    · refine ⟨d,fun j ne => ?_⟩
      rw [form,form]
      exact add_lt_add_left (mul_lt_mul_of_pos_right (lt_of_le_of_ne (high j) (fun eq => ne (unique eq))) pos) _

variable {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}

/-- Dos planos soporte normalizados distintos tienen a lo sumo dos
vértices del politopo en común. Si se cortan en dos vértices, la recta
que los une contiene todos los puntos de la intersección. -/
theorem Support.intersection_corners (F H : Support X) (P : Skeleton J X) (different : F ≠ H)
    {a b : B} (ab : a ≠ b) (ha : a ∈ F.corners ∩ H.corners) (hb : b ∈ F.corners ∩ H.corners)
    (v : B) (hv : v ∈ F.corners ∩ H.corners) : v = a ∨ v = b := by
  have atF : X a ⬝ᵥ F.normal = 1 := ha.1
  have atH : X a ⬝ᵥ H.normal = 1 := ha.2
  have nz : F.normal ≠ 0 := by
    intro eq
    simp only [eq,dotProduct_zero,zero_ne_one] at atF
  have ind : LinearIndependent ℝ ![F.normal,H.normal] := (LinearIndependent.pair_iff' nz).mpr (by
    intro t eq
    have height := atH
    rw [←eq,dotProduct_smul,smul_eq_mul,atF,mul_one] at height
    rw [height,one_smul] at eq
    exact different (by cases F; cases H; cases eq; rfl))
  let S := F.corners ∩ H.corners
  let u : S := ⟨a,ha⟩
  let w : S := ⟨b,hb⟩
  let k : S := ⟨v,hv⟩
  let R (i : S) := X i.val
  have inj : Function.Injective R := P.injective.comp Subtype.val_injective
  have uw : u ≠ w := fun eq => ab (congrArg Subtype.val eq)
  let d := R w - R u
  have dn : d ≠ 0 := sub_ne_zero.mpr (inj.ne uw.symm)
  have onF (i : S) : R i ⬝ᵥ F.normal = 1 := i.property.1
  have onH (i : S) : R i ⬝ᵥ H.normal = 1 := i.property.2
  have zeroF (i : S) : (R i - R u) ⬝ᵥ F.normal = 0 := by rw [sub_dotProduct,onF,onF,sub_self]
  have zeroH (i : S) : (R i - R u) ⬝ᵥ H.normal = 0 := by rw [sub_dotProduct,onH,onH,sub_self]
  have line (i : S) : ∃ t : ℝ, R i = R u + t • d := by
    obtain ⟨t,eq⟩ := common_line ind dn (zeroF w) (zeroH w) (zeroF i) (zeroH i)
    exact ⟨t,by rw [eq]; abel⟩
  obtain ⟨l,r,_,ends⟩ := line_extremes inj u w uw dn line
  have endpoint (i : S) : i = l ∨ i = r := by
    obtain ⟨n,peak⟩ := P.vertex i
    exact (ends i).mp ⟨n,fun j ne => peak j (fun eq => ne (Subtype.ext eq))⟩
  have hit : k = u ∨ k = w := by
    rcases endpoint k with h|h <;> rcases endpoint u with x|x <;> rcases endpoint w with y|y <;>
      first | exact Or.inl (h.trans x.symm) | exact Or.inr (h.trans y.symm) | exact (uw (x.trans y.symm)).elim
  exact hit.imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem Skeleton.degree_in_plane (P : Skeleton J X) {n : Vec} (plane : ∀ i, X i ⬝ᵥ n = 1)
    (size : 3 ≤ Fintype.card B) (a : B) : J.degree a = 2 := by
  have card : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
    omega
  obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp card
  let I := {j : B // j ≠ a}
  let i : I := ⟨b,(Finset.mem_erase.mp hb).1⟩
  let j : I := ⟨c,(Finset.mem_erase.mp hc).1⟩
  have ij : i ≠ j := fun eq => bc (congrArg Subtype.val eq)
  obtain ⟨w,peak⟩ := P.vertex a
  let R := ray X a w
  have inj : Function.Injective R := P.ray_injective peak
  have rn (k : I) : R k ⬝ᵥ n = 0 := by simp [R,ray_height,plane]
  have rw' (k : I) : R k ⬝ᵥ w = -1 := by
    rw [show R k ⬝ᵥ w = _ from ray_height ..]
    apply (div_eq_iff (sub_ne_zero.mpr (peak _ k.property).ne')).mpr
    ring
  have nz : n ≠ 0 := by
    intro eq
    simpa only [eq,dotProduct_zero,zero_ne_one] using plane a
  have ind : LinearIndependent ℝ ![n,w] := (LinearIndependent.pair_iff' nz).mpr (by
    intro t eq
    have h := rw' i
    rw [←eq,dotProduct_smul,rn,smul_zero] at h
    norm_num at h)
  let d := R j-R i
  have dn : d ≠ 0 := sub_ne_zero.mpr (inj.ne (Ne.symm ij))
  have diffN (k : I) : (R k-R i) ⬝ᵥ n = 0 := by rw [sub_dotProduct,rn,rn,sub_self]
  have diffW (k : I) : (R k-R i) ⬝ᵥ w = 0 := by rw [sub_dotProduct,rw',rw',sub_self]
  have line (k : I) : ∃ t : ℝ, R k = R i+t • d := by
    obtain ⟨t,eq⟩ := common_line ind dn (diffN j) (diffW j) (diffN k) (diffW k)
    exact ⟨t,by rw [eq]; abel⟩
  obtain ⟨l,r,ne,ends⟩ := line_extremes inj i j ij dn line
  apply (DegreeTwo.bivalent_iff_degree J a).mp
  refine ⟨l.val,r.val,fun eq => ne (Subtype.ext eq),fun y => ?_⟩
  by_cases ya : y = a
  · subst y
    simp only [SimpleGraph.irrefl,false_iff,not_or]
    exact ⟨l.property.symm,r.property.symm⟩
  let k : I := ⟨y,ya⟩
  exact ((P.edge_iff_ray peak k).trans (ends k)).trans
    (or_congr (Subtype.ext_iff (a1 := k) (a2 := l)) (Subtype.ext_iff (a1 := k) (a2 := r)))

/-- Numeración cíclica inducida de las esquinas de una faceta. -/
theorem Support.cycle (F : Support X) (P : Skeleton J X) (size : 3 ≤ Fintype.card F.corners) :
    ∃ (n : ℕ) (_ : NeZero n), 3 ≤ n ∧ ∃ c : ZMod n ↪ B, range c = F.corners ∧
      (∀ i, J.Adj (c i) (c (i+1))) ∧ (∀ i j, J.Adj (c i) (c j) → j=i+1 ∨ i=j+1) := by
  let K := J.induce F.corners
  let n := Fintype.card F.corners
  letI : NeZero n := ⟨by change Fintype.card F.corners ≠ 0; omega⟩
  have ne : Nonempty F.corners := Fintype.card_pos_iff.mp (by omega)
  have conn : K.Connected := ⟨(F.skeleton P).preconnected⟩
  have degree (x : F.corners) : K.degree x = 2 := (F.skeleton P).degree_in_plane (fun i => i.property) size x
  obtain ⟨e,neighbors⟩ := cyclic_numbering_of_card K (m := n) rfl size conn degree
  let c := e.toEmbedding.trans (Function.Embedding.subtype F.corners)
  have onto : range c = F.corners := by
    ext x
    exact ⟨fun ⟨i,eq⟩ => eq ▸ (e i).property,fun hx =>
      ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  refine ⟨n,inferInstance,size,c,onto,fun i => ((neighbors i _).mpr (Or.inr rfl)).symm,?_⟩
  intro i j adj
  rcases (neighbors i (e j)).mp (show K.Adj (e j) (e i) from adj.symm) with prev|next
  · right
    rw [e.injective prev,sub_add_cancel]
  · exact Or.inl (e.injective next)

end
end PlanarWL.Article.Polytope
