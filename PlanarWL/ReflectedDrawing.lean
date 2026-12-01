import PlanarWL.CycleWords
import PlanarWL.Planarity

/-! Obstrucción a una discrepancia de color en un dibujo rectilíneo. Las
aristas que parten de una órbita hacia el mismo vértice dan una estrella.
Su imagen reflejada impide que alguna de sus aristas cruce el eje. -/

namespace PlanarWL
open scoped Classical
variable {V W : Type*}

def planeMirror (v : ℝ × ℝ) : ℝ × ℝ := (v.1,-v.2)

private theorem edge_same_side {K : SimpleGraph V} {p : V → ℝ × ℝ} (drawing : Drawing K p)
    {a b a' b' : V} (ab : K.Adj a b) (ab' : K.Adj a' b') (aa : a ≠ a') (bb : b ≠ b') (ba : b ≠ a')
    (ma : p a' = planeMirror (p a)) (mb : p b' = planeMirror (p b)) : 0 < (p a).2 * (p b).2 := by
  have nonzero {x y : V} (ne : x ≠ y) (mirror : p y = planeMirror (p x)) : (p x).2 ≠ 0 := by
    intro zero
    apply ne
    apply drawing.1
    rw [mirror]
    exact Prod.ext rfl (by change (p x).2 = -(p x).2; rw [zero,neg_zero])
  have na := nonzero aa ma
  have nb := nonzero bb mb
  by_contra! crosses
  have neg : (p a).2 * (p b).2 < 0 := lt_of_le_of_ne crosses (mul_ne_zero na nb)
  have signs := mul_neg_iff.mp neg
  let h := (p a).2 - (p b).2
  have hn : h ≠ 0 := by rcases signs with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> dsimp [h] <;> linarith
  let s := -(p b).2 / h
  let t := (p a).2 / h
  have weights : 0 < s ∧ 0 < t := by
    rcases signs with ⟨pa,pb⟩ | ⟨pa,pb⟩
    · exact ⟨div_pos (neg_pos.mpr pb) (sub_pos.mpr (pb.trans pa)),div_pos pa (sub_pos.mpr (pb.trans pa))⟩
    · exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos pb) (sub_neg.mpr (pa.trans pb)),
        div_pos_of_neg_of_neg pa (sub_neg.mpr (pa.trans pb))⟩
  have sum : s+t=1 := by dsimp only [s,t]; field_simp [hn]; dsimp [h]; ring
  have level : s*(p a).2+t*(p b).2=0 := by dsimp only [s,t]; field_simp [hn]; ring
  let point := s • p a + t • p b
  have one : point ∈ openSegment ℝ (p a) (p b) := ⟨s,t,weights.1,weights.2,sum,rfl⟩
  have other : point ∈ openSegment ℝ (p a') (p b') := by
    refine ⟨s,t,weights.1,weights.2,sum,?_⟩
    rw [ma,mb]
    refine Prod.ext (by rfl) ?_
    change s * -(p a).2 + t * -(p b).2 = s * (p a).2 + t * (p b).2
    linarith only [level]
  exact Set.disjoint_left.mp (drawing.2.2 a b a' b' ab ab' (fun h => aa h.1) (fun h => ba h.2)) one other

variable [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

/-- Cada componente fuera del ciclo se dibuja en una región. Si la palabra
rotada aparece en la región de la palabra original, la palabra reflejada
también está allí. En el manuscrito la región se reconoce por los contactos
con el ciclo y, cuando corresponde, por el acceso a otro ciclo. -/
structure WordPatches (G : Graph V) (c : ℤ → V) (p : V → ℝ × ℝ) where
  region : V → ℕ
  drawing : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range c ∧ region x = k}) (fun v => p v)
  neighbors : ∀ x y, x ∉ Set.range c → y ∉ Set.range c → G.graph.Adj x y → region x = region y
  reflects : ∀ x u v, x ∉ Set.range c → u ∉ Set.range c → v ∉ Set.range c →
    cycleWord G c u = reflectWord 0 (cycleWord G c x) →
    cycleWord G c v = reflectWord 1 (reflectWord 0 (cycleWord G c x)) →
    region x = region v → region x = region u

/-- Un soporte del ciclo que es invariante por el desplazamiento de dos
posiciones también es invariante por la reflexión en la posición cero.
Un indicador adicional permite distinguir regiones de soporte completo. -/
theorem wordPatches_of_contacts {K : Type*} (c : ℤ → V) (p : V → ℝ × ℝ) (region : V → ℕ)
    (draw : ∀ k, Drawing (G.graph.induce {x | x ∉ Set.range c ∧ region x = k}) (fun v => p v))
    (edges : ∀ x y, x ∉ Set.range c → y ∉ Set.range c → G.graph.Adj x y → region x = region y)
    (contact : StableColor → Prop) (flag : V → K)
    (key : ∀ x y, x ∉ Set.range c → y ∉ Set.range c → (region x = region y ↔
      (∀ i, contact (cycleWord G c x i) ↔ contact (cycleWord G c y i)) ∧ flag x = flag y))
    (flag_mirror : ∀ x u, cycleWord G c u = reflectWord 0 (cycleWord G c x) → flag x = flag u) :
    Nonempty (WordPatches G c p) := by
  refine ⟨⟨region,draw,edges,fun x u v hx hu hv reflected rotated same => ?_⟩⟩
  have support := ((key x v hx hv).mp same).1
  let S := fun i => contact (cycleWord G c x i)
  have period : Function.Periodic S 2 := by
    intro i
    apply propext
    have at_i := support (i+2)
    rw [rotated] at at_i
    simpa only [reflectWord,show 2*0-(2*1-(i+2)) = i by omega] using at_i
  apply (key x u hx hu).mpr
  refine ⟨fun i => ?_,flag_mirror x u reflected⟩
  rw [reflected]
  change S i ↔ S (2*0-i)
  have shift := period.sub_zsmul_eq (x := i) i
  rw [show i - i • (2:ℤ) = 2*0-i by simp only [zsmul_eq_mul,Int.cast_id]; ring] at shift
  exact Iff.of_eq shift.symm

/-- Datos geométricos del ciclo fuente. El candidato puede carecer de dibujo. -/
def HasDrawnWordCycle (G : Graph V) : Prop :=
  ∃ (r : StableColor → Prop) (c : ℤ → V) (p : V → ℝ × ℝ) (R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
    VisibleCycle G r c ∧ Function.Injective (cycleWord G c) ∧ Nonempty (WordPatches G c p) ∧
    (∀ t, R t = t → t = 0) ∧
    (∀ x u, cycleWord G c u = reflectWord 0 (cycleWord G c x) → p u = planeMirror (p x)) ∧
    ∀ x u, cycleWord G c u = reflectWord 1 (reflectWord 0 (cycleWord G c x)) → p u = R (p x)

theorem orbits_of_drawn_word_cycle (chart : HasDrawnWordCycle G) : LiftsOrbits G H := by
  classical
  obtain ⟨r,c,p,R,cycle,inj,⟨patch⟩,fixed,mirror,rotates⟩ := chart
  intro z w diag
  obtain ⟨e,ez,col₀,col₁⟩ := align_two_columns (c 0) (c 1) diag
  have dd (x) := profile_right_endpoint (profile_reverse (col₀ x))
  apply Exists.elim (iso_of_source_edge_colors e (twoEquivalent_of_diagonal diag)
    (fun x => congrArg Atom.source (profile_atom (dd x))) ?_) (fun f hf => ⟨f,hf ▸ ez⟩)
  intro x y edge
  by_contra mismatch
  let tag := fun t : StableColor => decide ((t 0).edge = G.edge x y)
  let A (u v : V) := tag (profile G u v)
  let B (u v : V) := tag (profile H (e u) (e v))
  have d (u) : A u u = B u u := congrArg tag (dd u)
  have ax : A x y = true := decide_eq_true rfl
  have bx : B x y = false := decide_eq_false (Ne.symm mismatch)
  have off {u v : V} (diff : A u v ≠ B u v) : u ∉ Set.range c ∧ v ∉ Set.range c := by
    constructor
    · rintro ⟨i,rfl⟩
      exact diff (congrArg tag (profile_reverse (cycle.columns col₀ col₁ i v)))
    · rintro ⟨i,rfl⟩
      exact diff (congrArg tag (cycle.columns col₀ col₁ i u))
  let I := {u : V // A u y = true ∧ B u y = false}
  haveI : Nonempty I := ⟨⟨x,ax,bx⟩⟩
  have flip_left (i : ℤ) (col : Column G H e (c i)) {u v : V} (h : A u v ≠ B u v) :
      ∃ t, cycleWord G c t = reflectWord i (cycleWord G c u) ∧ A u v = B t v ∧ A t v = B u v :=
    (reflect_discrepancy cycle inj i col tag h).2
  have flip_right (i : ℤ) (col : Column G H e (c i)) {u v : V} (h : A u v ≠ B u v) :
      ∃ t, cycleWord G c t = reflectWord i (cycleWord G c v) ∧ A u v = B u t ∧ A u t = B u v :=
    (reflect_discrepancy cycle inj i col tag h).1
  have nz (u : I) : A u y ≠ B u y := by rw [u.property.1,u.property.2]; decide
  have next_exists (u : I) : ∃ v : I, cycleWord G c v = reflectWord 1 (reflectWord 0 (cycleWord G c u)) := by
    obtain ⟨t,wt,b,a⟩ := flip_left 0 col₀ (nz u)
    have nt : A t y ≠ B t y := fun eq => nz u (b.trans (eq.symm.trans a))
    obtain ⟨v,wv,b',a'⟩ := flip_left 1 col₁ nt
    exact ⟨⟨v,a'.trans (b.symm.trans u.property.1),b'.symm.trans (a.trans u.property.2)⟩,wv.trans (congrArg _ wt)⟩
  choose next hn using next_exists
  have inject : Function.Injective next := by
    intro u v eq
    apply Subtype.ext
    apply inj
    apply (reflectWord_involutive 0).injective
    apply (reflectWord_involutive 1).injective
    exact (hn u).symm.trans ((congrArg (fun t : I => cycleWord G c t) eq).trans (hn v))
  let perm := Equiv.ofBijective next ⟨inject,Finite.injective_iff_surjective.mp inject⟩
  have centroid : ∑ u : I, p u = 0 := fixed _ (by
    rw [map_sum]
    exact Fintype.sum_equiv perm _ _ (fun t => (rotates _ _ (hn t)).symm))
  have ys : (∑ u : I, (p u).2) = 0 := by
    simpa using congrArg (LinearMap.snd ℝ ℝ ℝ) centroid
  have positive (u : I) : 0 < (p u).2 * (p y).2 := by
    obtain ⟨a,wa,b₁,a₁⟩ := flip_left 0 col₀ (nz u)
    have na : A a y ≠ B a y := fun eq => nz u (b₁.trans (eq.symm.trans a₁))
    obtain ⟨b,wb,b₂,a₂⟩ := flip_right 0 col₀ na
    have adj {i j : V} (pos : A i j = true) : G.graph.Adj i j := by
      have eq : G.edge i j = G.edge x y := of_decide_eq_true pos
      exact (G.adj_iff_edge _ _).mpr (eq.symm ▸ (G.adj_iff_edge x y).mp edge)
    have ab := adj (a₂.trans (b₁.symm.trans u.property.1))
    have on := off (nz u)
    have on' := off (nz (next u))
    have nab : A a b ≠ B a b := fun eq => na (b₂.trans (eq.symm.trans a₂))
    have both := off nab
    have uy := patch.neighbors _ _ on.1 on.2 (adj u.property.1)
    have vy := patch.neighbors _ _ on'.1 on'.2 (adj (next u).property.1)
    have ua := patch.reflects u a (next u) on.1 both.1 on'.1 wa (hn u) (uy.trans vy.symm)
    have ar := ua.symm.trans uy
    have br := (patch.neighbors a b both.1 both.2 ab).symm.trans ar
    let S := {v : V | v ∉ Set.range c ∧ patch.region v = patch.region y}
    let U : S := ⟨u,on.1,uy⟩
    let Y : S := ⟨y,on.2,rfl⟩
    let M : S := ⟨a,both.1,ar⟩
    let N : S := ⟨b,both.2,br⟩
    apply edge_same_side (patch.drawing (patch.region y)) (a := U) (b := Y) (a' := M) (b' := N)
      (adj u.property.1) ab
    · intro eq
      have hu : u.val = a := congrArg Subtype.val eq
      exact nz u (hu ▸ a₁)
    · intro eq
      have hy : y = b := congrArg Subtype.val eq
      exact na (hy ▸ a₂)
    · intro eq
      have hy : y = a := congrArg Subtype.val eq
      exact na (hy ▸ d a)
    · exact mirror u a wa
    · exact mirror y b wb
  have total := Finset.sum_pos (s := Finset.univ) (fun u _ => positive u) Finset.univ_nonempty
  rw [← Finset.sum_mul,ys,zero_mul] at total
  exact lt_irrefl _ total

end PlanarWL
