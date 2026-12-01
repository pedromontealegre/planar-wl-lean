import PlanarWL.PolyhedralFacets

/-! La figura de un vértice de un politopo finito. Un funcional que aumenta
en algún vértice aumenta ya en un vecino. Esto da caminos dentro de los
conjuntos de vértices definidos por una desigualdad lineal estricta. -/

namespace PlanarWL.Article.Polytope

open Set Matrix Filter
open scoped Topology Classical
noncomputable section

abbrev Vec := Fin 3 → ℝ

/-- Datos de vértices y aristas expuestos que figuran en el enunciado de Whitney. -/
structure Skeleton {B : Type} (J : SimpleGraph B) (X : B → Vec) : Prop where
  vertex : ∀ a, ∃ w, ∀ b, b ≠ a → X b ⬝ᵥ w < X a ⬝ᵥ w
  edge : ∀ a b, a ≠ b → (J.Adj a b ↔ ∃ w, X a ⬝ᵥ w = X b ⬝ᵥ w ∧
    ∀ k, k ≠ a → k ≠ b → X k ⬝ᵥ w < X a ⬝ᵥ w)

variable {B : Type} {J : SimpleGraph B} {X : B → Vec}

theorem Skeleton.injective (P : Skeleton J X) : Function.Injective X := by
  intro i j eq
  by_contra ne
  obtain ⟨w,peak⟩ := P.vertex j
  exact (peak i ne).ne (congrArg (· ⬝ᵥ w) eq)

private theorem separate_two [Finite B] (f g : B → ℝ) :
    ∃ t : ℝ, ∀ i j, f i + t*g i = f j + t*g j → f i = f j ∧ g i = g j := by
  let bad (p : B × B) := (f p.2-f p.1)/(g p.1-g p.2)
  obtain ⟨t,avoid⟩ := (finite_range bad).exists_not_mem
  refine ⟨t,fun i j eq => ?_⟩
  by_cases same : g i = g j
  · rw [same] at eq
    exact ⟨add_right_cancel eq,same⟩
  · exact (avoid ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr same)).mpr (by linarith)⟩).elim

theorem separating_height [Finite B] (inj : Function.Injective X) :
    ∃ w : Vec, Function.Injective (fun i => X i ⬝ᵥ w) := by
  obtain ⟨s,left⟩ := separate_two (fun i => X i 0) (fun i => X i 1)
  obtain ⟨t,right⟩ := separate_two (fun i => X i 0+s*X i 1) (fun i => X i 2)
  refine ⟨![1,s,t],fun {i j} eq => inj ?_⟩
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,mul_one] at eq
  change X i 0 + X i 1*s + X i 2*t = X j 0 + X j 1*s + X j 2*t at eq
  obtain ⟨one,h2⟩ := right i j (by linarith)
  obtain ⟨h0,h1⟩ := left i j one
  funext k
  fin_cases k <;> assumption

/-- Una perturbación lineal pequeña conserva simultáneamente todas las comparaciones estrictas. -/
theorem tilt [Finite B] (X : B → Vec) (u v : Vec) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, X i ⬝ᵥ u < X j ⬝ᵥ u →
      X i ⬝ᵥ (u+t • v) < X j ⬝ᵥ (u+t • v) := by
  have near (i j : B) : ∀ᶠ t : ℝ in 𝓝 0, X i ⬝ᵥ u < X j ⬝ᵥ u →
      X i ⬝ᵥ (u+t • v) < X j ⬝ᵥ (u+t • v) := by
    by_cases h : X i ⬝ᵥ u < X j ⬝ᵥ u
    · have cont (k : B) : Continuous (fun t : ℝ => X k ⬝ᵥ u + t*(X k ⬝ᵥ v)) := by fun_prop
      have e := ((cont i).continuousAt (x := 0)).eventually_lt (cont j).continuousAt (by simpa using h)
      filter_upwards [e] with t ht
      simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using (fun _ : X i ⬝ᵥ u < X j ⬝ᵥ u => ht)
    · exact .of_forall (fun _ hyp => (h hyp).elim)
  have all := eventually_all.mpr (fun i => eventually_all.mpr (near i))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (pos.and (mem_nhdsWithin_of_mem_nhds all)).exists

theorem refine_height [Finite B] (inj : Function.Injective X) (u : Vec) :
    ∃ w : Vec, Function.Injective (fun i => X i ⬝ᵥ w) ∧
      ∀ i j, X i ⬝ᵥ u < X j ⬝ᵥ u → X i ⬝ᵥ w < X j ⬝ᵥ w := by
  obtain ⟨v,sep⟩ := separating_height inj
  obtain ⟨t,positive,keep⟩ := tilt X u v
  refine ⟨u+t • v,fun {i j} eq => sep ?_,keep⟩
  rcases lt_trichotomy (X i ⬝ᵥ u) (X j ⬝ᵥ u) with lt|same|gt
  · exact ((keep i j lt).ne eq).elim
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,same,add_right_inj] at eq
    exact mul_left_cancel₀ positive.ne' eq
  · exact ((keep j i gt).ne eq.symm).elim

def ray (X : B → Vec) (a : B) (w : Vec) (b : {b // b ≠ a}) : Vec :=
  (X a ⬝ᵥ w - X b ⬝ᵥ w)⁻¹ • (X b-X a)

theorem ray_height (w u : Vec) (a : B) (b : {b // b ≠ a}) :
    ray X a w b ⬝ᵥ u = (X b ⬝ᵥ u-X a ⬝ᵥ u)/(X a ⬝ᵥ w-X b ⬝ᵥ w) := by
  simp only [ray,smul_dotProduct,sub_dotProduct,smul_eq_mul,div_eq_inv_mul]

theorem Skeleton.ray_injective (P : Skeleton J X) {a : B} {w : Vec}
    (peak : ∀ b, b ≠ a → X b ⬝ᵥ w < X a ⬝ᵥ w) : Function.Injective (ray X a w) := by
  have notShort {i j : {b // b ≠ a}} (ne : i ≠ j) (order : X j ⬝ᵥ w ≤ X i ⬝ᵥ w)
      (eq : ray X a w i = ray X a w j) : False := by
    obtain ⟨d,high⟩ := P.vertex i
    have pos := sub_pos.mpr (high a i.property.symm)
    have gap := sub_pos.mpr (peak i i.property)
    have gap' := sub_pos.mpr (peak j j.property)
    have smaller := sub_lt_sub_right (high j (fun h => ne (Subtype.ext h.symm))) (X a ⬝ᵥ d)
    have comp := mul_lt_mul_of_pos_right smaller gap
    have comp' := mul_le_mul_of_nonneg_left (sub_le_sub_left order (X a ⬝ᵥ w)) pos.le
    have vals := congrArg (· ⬝ᵥ d) eq
    change ray X a w i ⬝ᵥ d = ray X a w j ⬝ᵥ d at vals
    rw [ray_height,ray_height,div_eq_div_iff gap.ne' gap'.ne'] at vals
    linarith only [comp,comp',vals]
  intro i j eq
  by_contra ne
  rcases le_total (X j ⬝ᵥ w) (X i ⬝ᵥ w) with h|h
  · exact notShort ne h eq
  · exact notShort (Ne.symm ne) h eq.symm

/-- Las aristas incidentes son los máximos estrictos en la figura del vértice. -/
theorem Skeleton.edge_iff_ray (P : Skeleton J X) {a : B} {w : Vec}
    (peak : ∀ b, b ≠ a → X b ⬝ᵥ w < X a ⬝ᵥ w) (b : {b // b ≠ a}) :
    J.Adj a b ↔ ∃ d, ∀ k : {k // k ≠ a}, k ≠ b → ray X a w k ⬝ᵥ d < ray X a w b ⬝ᵥ d := by
  rw [P.edge a b b.property.symm]
  constructor
  · rintro ⟨d,same,low⟩
    refine ⟨d,fun k ne => ?_⟩
    rw [ray_height,ray_height,←same,sub_self,zero_div]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (low _ k.property (fun eq => ne (Subtype.ext eq))))
      (sub_pos.mpr (peak _ k.property))
  · rintro ⟨d,high⟩
    let m := ray X a w b ⬝ᵥ d
    have atB := (eq_div_iff (sub_ne_zero.mpr (peak _ b.property).ne')).mp (ray_height w d a b)
    refine ⟨d+m • w,?_,?_⟩
    · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
      change _ + (ray X a w b ⬝ᵥ d)*_ = _ + (ray X a w b ⬝ᵥ d)*_
      linarith only [atB]
    · intro k ka kb
      have low := high ⟨k,ka⟩ (fun eq => kb (congrArg Subtype.val eq))
      rw [ray_height,div_lt_iff₀ (sub_pos.mpr (peak k ka))] at low
      simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
      change _ + (ray X a w b ⬝ᵥ d)*_ < _ + (ray X a w b ⬝ᵥ d)*_
      linarith only [low]

theorem Skeleton.improving_neighbor [Fintype B] (P : Skeleton J X) (d : Vec) {a t : B}
    (improves : X a ⬝ᵥ d < X t ⬝ᵥ d) : ∃ b, J.Adj a b ∧ X a ⬝ᵥ d < X b ⬝ᵥ d := by
  obtain ⟨w,peak⟩ := P.vertex a
  let D := ray X a w
  let j : {b // b ≠ a} := ⟨t,fun eq => improves.ne (eq ▸ rfl)⟩
  obtain ⟨u,sep,keep⟩ := refine_height (P.ray_injective peak) d
  obtain ⟨b,_,maximum⟩ := Finset.univ.exists_max_image (fun b => D b ⬝ᵥ u) ⟨j,Finset.mem_univ _⟩
  have best : ∀ k, k ≠ b → D k ⬝ᵥ u < D b ⬝ᵥ u := fun k ne =>
    lt_of_le_of_ne (maximum k (Finset.mem_univ _)) (fun eq => ne (sep eq))
  have cmp : D j ⬝ᵥ d ≤ D b ⬝ᵥ d := le_of_not_gt (fun bad => (not_le_of_gt (keep b j bad)) (maximum j (Finset.mem_univ _)))
  have positive : 0 < D j ⬝ᵥ d := by
    rw [show D j ⬝ᵥ d = _ from ray_height w d a j]
    exact div_pos (sub_pos.mpr improves) (sub_pos.mpr (peak _ j.property))
  refine ⟨b,(P.edge_iff_ray peak b).mpr ⟨u,best⟩,?_⟩
  have pos := positive.trans_le cmp
  rw [show D b ⬝ᵥ d = _ from ray_height w d a b] at pos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (peak _ b.property))).mp pos)

/-- Un corte estricto por una altura deja conectados todos los vértices que lo satisfacen. -/
theorem Skeleton.superlevel [Fintype B] (P : Skeleton J X) (d : Vec) (h : ℝ) :
    (J.induce {i | h < X i ⬝ᵥ d}).Preconnected := by
  let S := {i | h < X i ⬝ᵥ d}
  let G := J.induce S
  intro x y
  obtain ⟨u,sep,keep⟩ := refine_height P.injective d
  obtain ⟨t,_,top⟩ := Finset.univ.exists_max_image (fun i => X i ⬝ᵥ u) ⟨x.val,Finset.mem_univ _⟩
  have climb (v : S) : ∃ k : S, k.val = t ∧ G.Reachable v k := by
    let R := {k : S | G.Reachable v k}
    obtain ⟨k,reach,best⟩ := R.exists_max_image (fun k => X k ⬝ᵥ u) R.toFinite ⟨v,.refl _⟩
    by_cases eq : k.val = t
    · exact ⟨k,eq,reach⟩
    have higher := lt_of_le_of_ne (top k (Finset.mem_univ _)) (fun same => eq (sep same))
    obtain ⟨b,kb,more⟩ := P.improving_neighbor u higher
    have bh : b ∈ S := k.property.trans_le (le_of_not_gt (fun bad => (not_le_of_gt (keep b k bad)) more.le))
    have reaches := reach.trans (SimpleGraph.Adj.reachable (show G.Adj k ⟨b,bh⟩ from kb))
    exact ((not_le_of_gt more) (best _ reaches)).elim
  obtain ⟨m,hm,xm⟩ := climb x
  obtain ⟨k,hk,yk⟩ := climb y
  exact xm.trans ((Subtype.ext (hm.trans hk.symm) : m=k) ▸ yk.symm)

theorem Skeleton.preconnected [Fintype B] (P : Skeleton J X) : J.Preconnected := by
  have sub := P.superlevel 0 (-1)
  let S := {i : B | (-1 : ℝ) < X i ⬝ᵥ 0}
  let inc : J.induce S →g J := ⟨Subtype.val,fun adj => adj⟩
  intro i j
  exact (sub ⟨i,by simp [S]⟩ ⟨j,by simp [S]⟩).map inc

end
end PlanarWL.Article.Polytope
