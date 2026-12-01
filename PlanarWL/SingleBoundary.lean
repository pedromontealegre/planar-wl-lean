import PlanarWL.CycleLayers

/-! Ciclo único marcado. El Gram del polígono regular se lee en los
desplazamientos cíclicos y se extiende con los pesos de primer impacto.
Los dos discos de soporte completo se resuelven con alturas opuestas. -/

namespace PlanarWL
open scoped ComplexConjugate
variable {V : Type*} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

noncomputable def equatorPoint (j : ZMod n) : ℝ × ℝ := Complex.equivRealProdLm (ZMod.stdAddChar j)

theorem equatorPoint_dot (i j : ZMod n) : planarDot (equatorPoint i) (equatorPoint j) = (ZMod.stdAddChar (i-j)).re := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,regularPin_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change (ZMod.stdAddChar i).re * (ZMod.stdAddChar j).re + (ZMod.stdAddChar i).im * (ZMod.stdAddChar j).im = _
  ring

private theorem pins_agree (c : ZMod n → V) (inj : Function.Injective c) {r : StableColor → Prop}
    (vis : VisibleCycle G r (fun i : ℤ => c i)) {i j k l : ZMod n} (h : profile G (c i) (c j) = profile G (c k) (c l)) :
    planarDot (equatorPoint i) (equatorPoint j) = planarDot (equatorPoint k) (equatorPoint l) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨l,rfl⟩ := ZMod.intCast_surjective l
  rcases vis.offsets (i := i) (j := j) (k := k) (l := l) h with pos | neg
  · have eq := inj pos
    push_cast at eq
    have diff : (i : ZMod n)-j = k-l := by linear_combination eq
    rw [equatorPoint_dot,equatorPoint_dot,diff]
  · have eq := inj neg
    push_cast at eq
    have diff : (i : ZMod n)-j = -(k-l) := by linear_combination -eq
    rw [equatorPoint_dot,equatorPoint_dot,diff,regularPin_neg,Complex.conj_re]

/-- Gram del polígono regular para cualquier ciclo visible en los colores de pareja.
La relación puede ser la traza de contactos entre los intermedios de un esqueleto. -/
theorem regularPin_gram {c : ZMod n → V} (inj : Function.Injective c) {r : StableColor → Prop}
    (vis : VisibleCycle G r (fun i : ℤ => c i)) {i j k l : ZMod n} (h : profile G (c i) (c j) = profile G (c k) (c l)) :
    planarDot (Complex.equivRealProdLm (ZMod.stdAddChar i)) (Complex.equivRealProdLm (ZMod.stdAddChar j)) =
      planarDot (Complex.equivRealProdLm (ZMod.stdAddChar k)) (Complex.equivRealProdLm (ZMod.stdAddChar l)) :=
  pins_agree c inj vis h

theorem planarDot_weighted_sum {I : Type*} [Fintype I] (a : ℝ × ℝ) (w : I → ℝ) (q : I → ℝ × ℝ) :
    planarDot a (∑ i, w i • q i) = ∑ i, planarDot a (q i) * w i := by
  simp only [planarDot,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mean_dot (w v : ZMod n → ℝ) :
    planarDot (polygonMean w) (polygonMean v) = ∑ j, (∑ i, w i * planarDot (equatorPoint i) (equatorPoint j)) * v j := by
  have mean (u : ZMod n → ℝ) : polygonMean u = ∑ i, u i • equatorPoint i := polygonMean_eq_sum u
  have comm (s t : ℝ × ℝ) : planarDot s t = planarDot t s := by unfold planarDot; ring
  rw [mean w,mean v,planarDot_weighted_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [comm,planarDot_weighted_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [comm,mul_comm]

theorem harmonicPolygon_on_boundary (c : ZMod n → V) (inj : Function.Injective c) (i : ZMod n) :
    harmonicPolygon G c (c i) = Complex.equivRealProdLm (ZMod.stdAddChar i) := by
  have hit (j : ZMod n) : cycleHit G c (c i) j = if i = j then 1 else 0 := by
    unfold cycleHit
    rw [hitLimit_boundary_value G _ _ _ (Or.inl (show c i ∈ Set.range c from ⟨i,rfl⟩))]
    simp [indicator,Set.mem_range_self,inj.eq_iff]
  unfold harmonicPolygon polygonMean
  apply congrArg
  rw [Finset.sum_eq_single i]
  · simp [hit]
  · intro j _ ne
    simp [hit,ne.symm]
  · simp

omit [NeZero n] in
private theorem single_class (c : ZMod n → V) (mark : StableColor → Prop) (marked : Set.range c = markedSet G mark) :
    CoherentCycleBoundary G c := by
  have on {i j : V} (h : profile G i i = profile G j j) : (i ∈ Set.range c) = (j ∈ Set.range c) :=
    propext (by rw [marked]; exact Iff.of_eq (congrArg mark h))
  exact ⟨(· ∈ Set.range c),fun v _ => v ∈ Set.range c,
    (by intro x y u v h; exact on (profile_right_endpoint h)),
    (by intro x y u v h; exact on (profile_right_endpoint (profile_reverse h))),fun i => ⟨i,rfl⟩,fun _ _ => Iff.rfl⟩

theorem harmonicPolygon_gram (c : ZMod n → V) (inj : Function.Injective c) {r : StableColor → Prop}
    (vis : VisibleCycle G r (fun i : ℤ => c i)) (mark : StableColor → Prop) (marked : Set.range c = markedSet G mark) :
    Agrees G G (fun x y => planarDot (harmonicPolygon G c x) (harmonicPolygon G c y))
      (fun x y => planarDot (harmonicPolygon G c x) (harmonicPolygon G c y)) := by
  classical
  obtain ⟨weight,hw⟩ := cycleHit_by_letter (single_class c mark marked)
  have sums {x y u v : V} (h : profile G x y = profile G u v) :
      ∃ k : ZMod n ≃ ZMod n, ∀ j, profile G x (c j) = profile G u (c (k j)) ∧
        profile G (c j) y = profile G (c (k j)) v := by
    obtain ⟨f,hf⟩ := match_witnesses h
    let index := Equiv.ofInjective c inj
    let g := f.subtypeEquiv (p := (· ∈ Set.range c)) (q := (· ∈ Set.range c)) (fun t => by
      rw [marked]
      exact Iff.of_eq (congrArg mark (profile_right_endpoint (hf t).1)))
    let k := index.trans (g.trans index.symm)
    have eq (j) : c (k j) = f (c j) := Equiv.apply_ofInjective_symm inj (g (index j))
    exact ⟨k,fun j => by rw [eq]; exact hf (c j)⟩
  have inner {x u : V} {j l : ZMod n} (h : profile G x (c j) = profile G u (c l)) :
      (∑ i, cycleHit G c x i * planarDot (equatorPoint i) (equatorPoint j)) =
        ∑ i, cycleHit G c u i * planarDot (equatorPoint i) (equatorPoint l) := by
    obtain ⟨k,hk⟩ := sums h
    exact Fintype.sum_equiv k _ _ fun i => congrArg₂ (· * ·)
      ((hw x i).symm.trans ((congrArg weight (hk i).1).trans (hw u (k i)))) (pins_agree c inj vis (hk i).2)
  intro x y u v h
  obtain ⟨k,hk⟩ := sums h
  simp only [harmonicPolygon,mean_dot]
  exact Fintype.sum_equiv k _ _ fun j => congrArg₂ (· * ·) (inner (hk j).1)
    ((hw y j).symm.trans ((congrArg weight (profile_reverse (hk j).2)).trans (hw v (k j))))

/-- Para un único ciclo marcado, donde cada componente tiene su dibujo
armónico, se resuelven tanto los soportes distintos como los dos lados
indistinguibles. Solo se usa la exclusión del modelo en el grafo fuente. -/
theorem single_cycle_cases (c : ZMod n → V) (size : 3 ≤ n) (inj : Function.Injective c)
    (r : StableColor → Prop) (vis : VisibleCycle G r (fun i : ℤ => c i))
    (mark : StableColor → Prop) (marked : Set.range c = markedSet G mark)
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (drawing : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range c ∧ diskIndex G.graph (Set.range c) x = k})
      (fun v => harmonicPolygon G c v)) : HasDrawnWordCycle G ∨ HasMirrorRoot G ∨ HasPlaneAfterTwo G := by
  classical
  let F := Set.range c
  let K := G.graph.induce Fᶜ
  by_cases dual : ∃ x y : {v // v ∉ F}, (∀ j, 0 < cycleHit G c x j) ∧ (∀ j, 0 < cycleHit G c y j) ∧ ¬ K.Reachable x y
  · obtain ⟨x,y,fx,fy,apart⟩ := dual
    have full (z : {v // v ∉ F}) (hz : ∀ j, 0 < cycleHit G c z j) : F ⊆ contacts G.graph (patchSet G.graph F z) := by
      rintro _ ⟨j,rfl⟩
      exact (hit_pos_iff_patch_contact G z (c j)).mp (hz j)
    have covers := two_full_patches_cover three exclude apart (full x fx) (full y fy)
    have pins : Set.InjOn (harmonicPolygon G c) F := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
      simp only [harmonicPolygon_on_boundary c inj] at h
      exact congrArg c (ZMod.injective_stdAddChar (Complex.equivRealProdLm.injective h))
    have localInj (i j : {v // v ∉ F}) (reach : K.Reachable i j)
        (h : harmonicPolygon G c i = harmonicPolygon G c j) : i = j := by
      have same := (diskIndex_iff_reachable (J := G.graph) i j).mpr reach
      let U := {v | v ∉ F ∧ diskIndex G.graph F v = diskIndex G.graph F j}
      have eq := (drawing (diskIndex G.graph F j)).1
        (show harmonicPolygon G c (⟨i,i.property,same⟩ : U) = harmonicPolygon G c (⟨j,j.property,rfl⟩ : U) from h)
      exact Subtype.ext (congrArg (fun v : U => v.val) eq)
    exact Or.inr (gram_of_two_components F mark marked _ (harmonicPolygon_gram c inj vis mark marked) pins x y covers localInj)
  · left
    apply drawn_cycle_of_component_disks c size r vis (single_class c mark marked) three exclude drawing (fun _ => ())
    · intros; rfl
    · intro x y fx fy _
      exact by_contra fun apart => dual ⟨x,y,fx,fy,apart⟩

end PlanarWL
