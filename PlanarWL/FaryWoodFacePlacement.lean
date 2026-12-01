import PlanarWL.FaryWoodFaces
import PlanarWL.FaryWoodOuterEdge

/-! Orientación de las caras al deshacer la contracción. Las dos caras
que se pierden tienen signos prescritos por la dirección de separación
de Wood. Para todas las demás basta mantener sus áreas de signo estricto.
El invariante usa únicamente las incidencias del mapa y la arista marcada. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)
noncomputable section

namespace TriangleFaces

variable {V X : Type*} {G : SimpleGraph V}

/-- La cara exterior es la que usa el lado dirigido de b a a. -/
def OuterDart (a b i j k : V) : Prop :=
  (i=b ∧ j=a) ∨ (j=b ∧ k=a) ∨ (k=b ∧ i=a)

/-- Las caras acotadas se recorren en sentido antihorario y la exterior
en sentido horario. -/
def Oriented (T : TriangleFaces G) (a b : V) (p : V → Plane) : Prop :=
  ∀ i j k, T.Face i j k →
    (OuterDart a b i j k → orient (p i) (p j) (p k) < 0) ∧
    (¬OuterDart a b i j k → 0 < orient (p i) (p j) (p k))

private theorem outer_project {a b : X} {i j k : X ⊕ Bool} :
    OuterDart (some a) (some b) (collapse i) (collapse j) (collapse k) ↔
      OuterDart (.inl a) (.inl b) i j k := by
  have eq (x : X ⊕ Bool) (y : X) : collapse x=some y ↔ x=.inl y := by cases x <;> simp [collapse]
  simp only [OuterDart,eq]

private def det (a b : Plane) : ℝ := a.1*b.2-a.2*b.1

private theorem det_dir (a b c : Plane) (k : ℝ) :
    det (a+k • b) c = det a c + k*det b c := by unfold det; dsimp; ring

private theorem choose_direction [Finite X] {p : Option X → Plane} (gp : GeneralPosition p)
    {u v : X} (uv : u≠v) :
    ∃ d : Plane, 0 < det d (p (some u)-p none) ∧ det d (p (some v)-p none) < 0 ∧
      ∀ i, det d (p (some i)-p none) ≠ 0 := by
  let z (i : X) := p (some i)-p none
  have D : det (z u) (z v) ≠ 0 := gp none (some u) (some v) (by simp) (by simp) (by simpa using uv)
  have distinct (i : X) (iv : i≠v) : det (z v) (z i) ≠ 0 :=
    gp none (some v) (some i) (by simp) (by simp) (by simpa using iv.symm)
  let bad (i : X) := -det (z u) (z i) / det (z v) (z i)
  obtain ⟨c,upper⟩ := (finite_range bad).bddAbove
  let k := max c 0 + 1
  have pos : 0<k := by dsimp [k]; linarith [le_max_right c 0]
  let d := z u+k • z v
  have self (x : Plane) : det x x = 0 := by unfold det; ring
  have flip (x y : Plane) : det x y = -det y x := by unfold det; ring
  have du : det d (z u) = -k*det (z u) (z v) := by rw [det_dir,self,flip (z v) (z u)]; ring
  have dv : det d (z v) = det (z u) (z v) := by rw [det_dir,self]; ring
  have safe (i : X) : det d (z i) ≠ 0 := by
    by_cases iv : i=v
    · subst i; exact dv ▸ D
    intro zero
    rw [det_dir] at zero
    have eq : bad i=k := (div_eq_iff (distinct i iv)).mpr (by linarith)
    have bound := upper (mem_range_self i)
    dsimp [k] at eq; linarith [le_max_left c 0]
  rcases lt_or_gt_of_ne D with neg|posD
  · exact ⟨d,du ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos pos) neg,dv ▸ neg,safe⟩
  · have neg (x : Plane) : det (-d) x = -det d x := by unfold det; dsimp; ring
    refine ⟨-d,?_,?_,fun i => (neg (z i)) ▸ neg_ne_zero.mpr (safe i)⟩
    · change 0 < det (-d) (z u); rw [neg,du]; nlinarith [mul_pos pos posD]
    · change det (-d) (z v) < 0; rw [neg,dv]; exact neg_neg_of_pos posD

private def separate (p : Option X → Plane) (d : Plane) (t : ℝ) : X ⊕ Bool → Plane
  | .inl i => p (some i)
  | .inr false => p none - t • d
  | .inr true => p none + t • d

private theorem at_centers (p : Option X → Plane) (d : Plane) (t : ℝ) (i : X) :
    orient (separate p d t (.inr false)) (separate p d t (.inr true)) (separate p d t (.inl i)) =
      (2*t)*det d (p (some i)-p none) := by dsimp [separate,orient,det]; ring

private theorem distinct_or_centers {i j k : X ⊕ Bool} (ij : i≠j) (jk : j≠k) (ki : k≠i) :
    (collapse i≠collapse j ∧ collapse j≠collapse k ∧ collapse k≠collapse i) ∨
    (∃ s : Bool, ∃ a : X, (i=.inr s ∧ j=.inr (!s) ∧ k=.inl a) ∨
      (j=.inr s ∧ k=.inr (!s) ∧ i=.inl a) ∨ (k=.inr s ∧ i=.inr (!s) ∧ j=.inl a)) := by
  rcases i with i|(_|_) <;> rcases j with j|(_|_) <;> rcases k with k|(_|_) <;>
    simp_all [collapse,Bool.exists_bool]

/-- Lema de expansión para la inducción sobre caras orientadas. No exige
un orden de rayos como hipótesis geométrica en cada paso de la inducción. -/
theorem expand_oriented [Finite X] {H : SimpleGraph (X ⊕ Bool)} (T : TriangleFaces H) {u v a b : X}
    (h : T.LinkCondition u v) (p : Option X → Plane) (gp : GeneralPosition p)
    (faces : (T.contract h).Oriented (some a) (some b) p) (root : SupportingEdge p (some a) (some b)) :
    ∃ q : X ⊕ Bool → Plane, GeneralPosition q ∧ T.Oriented (.inl a) (.inl b) q ∧
      SupportingEdge q (.inl a) (.inl b) := by
  obtain ⟨d,du,dv,avoid⟩ := choose_direction gp h.distinct
  let q := separate p d
  have cont (i) : Continuous (fun t => q t i) := by rcases i with i|(_|_) <;> dsimp [q,separate] <;> fun_prop
  have start (i) : q 0 i=p (collapse i) := by rcases i with i|(_|_) <;> simp [q,separate,collapse]
  have above (s : Bool) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (q t (.inr s)).2 := by
    have good : 0 < (q 0 (.inr s)).2 := by rw [start]; exact root.above none (by simp) (by simp)
    exact mem_nhdsWithin_of_mem_nhds (((continuous_snd.comp (cont (.inr s))).tendsto 0) (Ioi_mem_nhds good))
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,turn,ht,hl,hr⟩ := ((eventually_preservesTurns gp q cont start).and
    (positive.and ((above false).and (above true)))).exists
  have pos : 0 < 2*t := mul_pos (by norm_num) ht
  let Q := q t
  have normal (s : Bool) (i : X) :
      orient (Q (.inr s)) (Q (.inr (!s))) (Q (.inl i)) ≠ 0 := by
    cases s
    · exact (at_centers p d t i) ▸ mul_ne_zero pos.ne' (avoid i)
    · change orient (Q (.inr true)) (Q (.inr false)) (Q (.inl i)) ≠ 0
      rw [orient_swap]; exact neg_ne_zero.mpr ((at_centers p d t i) ▸ mul_ne_zero pos.ne' (avoid i))
  have inc {s : Bool} {i : X} (f : T.Face (.inr s) (.inr (!s)) (.inl i)) :
      0 < orient (Q (.inr s)) (Q (.inr (!s))) (Q (.inl i)) := by
    cases s
    · have eq : i=u := Sum.inl.inj (T.unique f h.left)
      subst i; exact (at_centers p d t u) ▸ mul_pos pos du
    · have eq : i=v := Sum.inl.inj (T.unique f h.right)
      subst i; rw [orient_swap]; exact neg_pos.mpr ((at_centers p d t v) ▸ mul_neg_of_pos_of_neg pos dv)
  refine ⟨Q,?_,?_,root.first,root.last,?_⟩
  · intro i j k ij ik jk
    rcases distinct_or_centers ij jk ik.symm with ne|⟨s,w,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · exact (mul_ne_zero_iff.mp (turn _ _ _ ne.1 ne.2.2.symm ne.2.1).ne').2
    · exact normal _ _
    · rw [orient_cycle]; exact normal _ _
    · rw [←orient_cycle]; exact normal _ _
  · intro i j k f
    obtain ⟨ij,jk,ki⟩ := T.distinct f
    rcases distinct_or_centers ij jk ki with ne|⟨s,w,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · have old := faces _ _ _ ⟨ne.1,ne.2.1,ne.2.2,_,_,_,f,rfl,rfl,rfl⟩
      have signs := mul_pos_iff.mp (turn _ _ _ ne.1 ne.2.2.symm ne.2.1)
      rw [outer_project] at old
      exact ⟨fun out => (signs.resolve_left (fun z => (not_le_of_gt z.1) (old.1 out).le)).2,
        fun no => (signs.resolve_right (fun z => (not_le_of_gt (old.2 no)) z.1.le)).2⟩
    · exact ⟨by simp [OuterDart],fun _ => inc f⟩
    · exact ⟨by simp [OuterDart],fun _ => by rw [orient_cycle]; exact inc (T.cycle f)⟩
    · exact ⟨by simp [OuterDart],fun _ => by rw [←orient_cycle]; exact inc (T.cycle (T.cycle f))⟩
  · rintro (i|(_|_)) ia ib
    · exact root.above _ (fun e => ia (congrArg Sum.inl (Option.some.inj e)))
        (fun e => ib (congrArg Sum.inl (Option.some.inj e)))
    · exact hl
    · exact hr

end TriangleFaces
end
end PlanarWL.Tutte.Fary.Wood
