import PlanarWL.PolyhedralRowRotations
import Mathlib.GroupTheory.GroupAction.Quotient

/-! El orden de las rotaciones axiales se lee en los polígonos de
esquinas del núcleo. Un giro propio fijando un punto fuera de su eje es
la identidad; por ello el orden del grupo divide el número de esquinas
en cualquier paralelo no vacío que no corte el eje. -/

namespace PlanarWL.Article

open Core Module Submodule
open scoped Classical InnerProductSpace

theorem spatialVertex_injective (s : Solid) : Function.Injective (spatialVertex s) := by
  intro a b eq
  by_contra ne
  obtain ⟨w,strict⟩ := s.polytopeModel.vertices b
  have coords : s.vertexMatrix a=s.vertexMatrix b := funext fun j => by
    fin_cases j <;> exact congrArg (fun v : Euclidean3 => v _) eq
  exact (strict a ne).ne (congrArg (fun v => dotProduct v w) coords)

theorem proper_fixed_pair {g : SpatialIsometry} (direct : spatialOrientation g=1)
    {u v : Euclidean3} (nz : u≠0) (off : v∉span ℝ {u}) (fu : g u=u) (fv : g v=v) : g=1 := by
  let W := LinearMap.ker (ContinuousLinearMap.id ℝ Euclidean3 - g.toContinuousLinearMap).toLinearMap
  have member (z : Euclidean3) (h : g z=z) : z∈W := sub_eq_zero.mpr h.symm
  have sub : span ℝ {u} < W := lt_of_le_of_ne
    (span_le.mpr (Set.singleton_subset_iff.mpr (member u fu))) (fun same => off (same ▸ member v fv))
  have lo := Submodule.finrank_lt_finrank_of_lt sub
  rw [finrank_span_singleton nz] at lo
  have total := W.finrank_add_finrank_orthogonal
  have full : finrank ℝ Euclidean3=3 := by simp
  rw [full] at total
  obtain ⟨l,size,product⟩ := g.reflections_generate_dim_aux (n:=1) (show finrank ℝ Wᗮ≤1 by omega)
  cases l with
  | nil => exact product
  | cons w rest =>
    obtain rfl : rest=[] := List.length_eq_zero_iff.mp (by simpa using size)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at product
    by_cases zero : w=0
    · subst w
      have top : (⊤ : Submodule ℝ Euclidean3).reflection=1 := by
        ext1 z
        exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_top : z∈(⊤ : Submodule ℝ Euclidean3))
      simpa [top] using product
    have rev : spatialOrientation g≠1 := by
      have δ : (spatialDet g : ℝ) = -1 := by
        change (g.toLinearEquiv.det : ℝ)=_
        rw [product,Submodule.linearEquiv_det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton zero]
        norm_num
      change (if 0<(spatialDet g : ℝ) then (1:Orientation) else Multiplicative.ofAdd 1)≠1
      rw [δ,if_neg (by norm_num : ¬(0:ℝ)< -1)]
      decide
    exact (rev direct).elim

/-- Un grupo que actúa libremente sobre un conjunto finito no vacío
tiene orden divisor de su cardinal. -/
private theorem order_dvd_of_free {K B : Type*} [Group K] [MulAction K B] [Fintype B] [Nonempty B]
    (free : ∀ (b : B) (g : K), g • b=b → g=1) : Nat.card K ∣ Fintype.card B := by
  let b : B := Classical.choice inferInstance
  have inj : Function.Injective (fun g : K => g • b) := by
    intro g h same
    change g • b=h • b at same
    apply eq_of_inv_mul_eq_one
    apply free b
    rw [mul_smul,←same,inv_smul_smul]
  letI := Fintype.ofInjective _ inj
  let Ω := Quotient (MulAction.orbitRel K B)
  letI := Fintype.ofFinite Ω
  have one (z : B) : Fintype.card (MulAction.stabilizer K z)=1 := by
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨1,fun g => Subtype.ext (free z g.val g.property)⟩
  have formula := MulAction.card_eq_sum_card_group_div_card_stabilizer K B
  simp only [one,Nat.div_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at formula
  rw [Nat.card_eq_fintype_card,formula]
  exact dvd_mul_left _ _

def AxisRing (s : Solid) (u : Euclidean3) (n : ℕ) : Prop :=
  ∃ S : Finset Euclidean3, S.card=n ∧ (∀ z∈S, z∉span ℝ {u}) ∧
    ∀ g : solidAxisGroup s u, ∀ z∈S, g.val z∈S

theorem axis_order_dvd {s : Solid} {u : Euclidean3} (nz : u≠0) {n : ℕ} (positive : 0<n)
    (ring : AxisRing s u n) : Nat.card (axialOrientation s u).ker ∣ n := by
  obtain ⟨S,count,off,preserve⟩ := ring
  let K := (axialOrientation s u).ker
  letI : MulAction K S := {
    smul g z := ⟨g.val.val z.val,preserve g.val z.val z.property⟩
    one_smul _ := rfl
    mul_smul _ _ _ := rfl }
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (count ▸ positive)
  letI : Nonempty S := ⟨⟨z,hz⟩⟩
  have result := order_dvd_of_free (K:=K) (B:=S) (fun z g fixed => by
    apply Subtype.ext
    apply Subtype.ext
    exact proper_fixed_pair g.property nz (off _ z.property) g.val.property.1 (congrArg Subtype.val fixed))
  simpa only [Fintype.card_coe,count] using result

/-- En un paralelo de cardinal primo, la existencia de una rotación de la
fila da el orden exacto del grupo axial completo. -/
theorem axis_prime_of_ring {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
    (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume) (double : Bool) (t : ℝ)
    (inject : Function.Injective (s.cloud G o.corners o.marks double t)) (x : V)
    (nz : s.cloud G o.corners o.marks double t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks double t)) {n : ℕ} (prime : n.Prime)
    (ring : AxisRing s (euclideanPoint (s.cloud G o.corners o.marks double t x)) n) :
    (Nat.card (axialOrientation s (euclideanPoint (s.cloud G o.corners o.marks double t x))).ker).Prime := by
  let P := s.cloud G o.corners o.marks double t
  let K := (axialOrientation s (euclideanPoint (P x))).ker
  have euNz : euclideanPoint (P x)≠0 := by
    intro zero
    exact nz (Prod.ext (congrArg (fun v : Euclidean3 => v 0) zero)
      (Prod.ext (congrArg (fun v : Euclidean3 => v 1) zero) (congrArg (fun v : Euclidean3 => v 2) zero)))
  obtain ⟨r,_,ne⟩ := rowRotations_nontrivial o izm double t inject x nz noMirror
  letI : Nontrivial K := ⟨⟨r,1,ne⟩⟩
  rcases (Nat.dvd_prime prime).mp (axis_order_dvd euNz prime.pos ring) with one|all
  · exact (not_subsingleton K (Nat.card_eq_one_iff_unique.mp one).1).elim
  · exact all ▸ prime

/-- En un eje con cuatro esquinas en el paralelo, el subgrupo de una
fila sin raíz especular contiene la media vuelta del espacio ambiente. -/
theorem row_half_turn_of_four {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
    (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume) (double : Bool) (t : ℝ)
    (inject : Function.Injective (s.cloud G o.corners o.marks double t)) (x : V)
    (nz : s.cloud G o.corners o.marks double t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks double t))
    (ring : AxisRing s (euclideanPoint (s.cloud G o.corners o.marks double t x)) 4) :
    let P := s.cloud G o.corners o.marks double t
    (span ℝ {euclideanPoint (P x)}).reflection ∈ rowSpatialGroup G P x := by
  intro P
  let u := euclideanPoint (P x)
  let K := (axialOrientation s u).ker
  let T := rowRotations G s P x
  have euNz : u≠0 := by
    intro zero
    exact nz (Prod.ext (congrArg (fun v : Euclidean3 => v 0) zero)
      (Prod.ext (congrArg (fun v : Euclidean3 => v 1) zero) (congrArg (fun v : Euclidean3 => v 2) zero)))
  have divides : Nat.card T ∣ 4 := T.card_subgroup_dvd_card.trans (axis_order_dvd euNz (by decide) ring)
  letI : Finite T := Nat.finite_of_card_ne_zero (fun zero => by rw [zero] at divides; norm_num at divides)
  obtain ⟨r,hr,ne⟩ := rowRotations_nontrivial o izm double t inject x nz noMirror
  letI : Nontrivial T := ⟨⟨⟨r,hr⟩,1,fun eq => ne (congrArg Subtype.val eq)⟩⟩
  have even : 2∣Nat.card T := by
    have lo : 1<Nat.card T := Finite.one_lt_card
    have hi := Nat.le_of_dvd (by decide : 0<4) divides
    have arithmetic (n : ℕ) (l : 1<n) (h : n≤4) (d : n∣4) : 2∣n := by
      interval_cases n <;> norm_num at *
    exact arithmetic _ lo hi divides
  obtain ⟨element,order⟩ := exists_prime_orderOf_dvd_card' (G:=T) 2 even
  let g := element.val.val.val
  have sq : g*g=1 := by
    have eq := pow_orderOf_eq_one element
    rw [order,pow_two] at eq
    exact congrArg (fun h : T => h.val.val.val) eq
  have nontrivial : g≠1 := by
    intro id
    have eq : element=1 := Subtype.ext (Subtype.ext (Subtype.ext id))
    simp [eq] at order
  have effect : g=(span ℝ {u}).reflection := involution_on_axis element.val.val.property.1 sq (fun z fix =>
    Classical.byContradiction (fun off => nontrivial (proper_fixed_pair element.val.property euNz off element.val.val.property.1 fix)))
  exact effect ▸ element.property

end PlanarWL.Article
