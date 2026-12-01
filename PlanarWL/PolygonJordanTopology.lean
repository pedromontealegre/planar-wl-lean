import PlanarWL.FacialCycle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.Topology

/-! Componentes del complemento de una curva localmente rectificable por
un cambio de coordenadas. En cada carta las dos mitades de un rectángulo
son conexas y sus clausuras contienen el tramo de la curva. -/

namespace PlanarWL.Tutte.PolygonSeparation

open Set Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- En una carta alrededor del punto, la traza coincide con el eje horizontal. -/
def FlatAt (F : Set Plane) (x : Plane) : Prop :=
  ∃ e : Plane ≃ₜ Plane, (e x).2 = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ F ↔ (e y).2 = 0

private def TwoSidesAt (F : Set Plane) (x : Plane) : Prop :=
  ∃ N U L : Set Plane, IsOpen N ∧ x ∈ N ∧ N \ F = U ∪ L ∧
    IsPreconnected U ∧ IsPreconnected L ∧ N ∩ F ⊆ closure U ∧ N ∩ F ⊆ closure L

private theorem twoSides_of_flat {F : Set Plane} {x : Plane} (chart : FlatAt F x) : TwoSidesAt F x := by
  obtain ⟨e, on, model⟩ := chart
  let a := (e x).1
  have center : e x = (a, 0) := Prod.ext rfl on
  have localModel : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ F ↔ y.2 = 0 := by
    have h := e.symm.continuous.continuousAt.tendsto.eventually
      (show ∀ᶠ z in 𝓝 (e.symm (e x)), z ∈ F ↔ (e z).2 = 0 by simpa using model)
    simpa using h
  rw [center] at localModel
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp localModel
  let I := Ioo (a - r) (a + r)
  let B : Set Plane := I ×ˢ Ioo (-r) r
  let A : Set Plane := I ×ˢ Ioo 0 r
  let D : Set Plane := I ×ˢ Ioo (-r) 0
  have realBall : B = Metric.ball (a, 0) r := by
    rw [←ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    simp [B, I]
  have eq (y : Plane) (hy : e y ∈ B) : y ∈ F ↔ (e y).2 = 0 := by
    have h : e.symm (e y) ∈ F ↔ (e y).2 = 0 := ball (realBall ▸ hy)
    simpa only [Homeomorph.symm_apply_apply] using h
  have trace (y : Plane) (hy : e y ∈ B) (hf : y ∈ F) : (e y).1 ∈ closure I ∧ (e y).2 = 0 :=
    ⟨subset_closure hy.1, (eq y hy).mp hf⟩
  refine ⟨e ⁻¹' B, e ⁻¹' A, e ⁻¹' D, (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous, ?_, ?_,
    e.isPreconnected_preimage.mpr ((convex_Ioo ..).prod (convex_Ioo ..)).isPreconnected,
    e.isPreconnected_preimage.mpr ((convex_Ioo ..).prod (convex_Ioo ..)).isPreconnected, ?_, ?_⟩
  · change e x ∈ B
    rw [realBall, center]
    exact Metric.mem_ball_self hr
  · ext y
    change (e y ∈ B ∧ y ∉ F) ↔ e y ∈ A ∨ e y ∈ D
    constructor
    · rintro ⟨hb, hf⟩
      rcases lt_or_gt_of_ne (fun z => hf ((eq y hb).mpr z)) with neg|pos
      · exact Or.inr ⟨hb.1, hb.2.1, neg⟩
      · exact Or.inl ⟨hb.1, pos, hb.2.2⟩
    · rintro (h|h)
      · have hb : e y ∈ B := ⟨h.1, lt_trans (neg_lt_zero.mpr hr) h.2.1, h.2.2⟩
        exact ⟨hb, fun hf => h.2.1.ne' ((eq y hb).mp hf)⟩
      · have hb : e y ∈ B := ⟨h.1, h.2.1, h.2.2.trans hr⟩
        exact ⟨hb, fun hf => h.2.2.ne ((eq y hb).mp hf)⟩
  · rintro y ⟨hy, hf⟩
    obtain ⟨hi, hz⟩ := trace y hy hf
    rw [←e.preimage_closure]
    change e y ∈ closure (I ×ˢ Ioo 0 r)
    rw [closure_prod_eq, closure_Ioo hr.ne]
    exact ⟨hi, by rw [hz]; exact ⟨le_rfl, hr.le⟩⟩
  · rintro y ⟨hy, hf⟩
    obtain ⟨hi, hz⟩ := trace y hy hf
    rw [←e.preimage_closure]
    change e y ∈ closure (I ×ˢ Ioo (-r) 0)
    rw [closure_prod_eq, closure_Ioo (neg_lt_zero.mpr hr).ne]
    exact ⟨hi, by rw [hz]; exact ⟨(neg_lt_zero.mpr hr).le, le_rfl⟩⟩

private theorem side_in_component {F N U L : Set Plane} {x a : Plane} (op : IsOpen N) (hx : x ∈ N)
    (parts : N \ F = U ∪ L) (up : IsPreconnected U) (lo : IsPreconnected L)
    (front : x ∈ frontier (connectedComponentIn Fᶜ a)) :
    U ⊆ connectedComponentIn Fᶜ a ∨ L ⊆ connectedComponentIn Fᶜ a := by
  obtain ⟨y, yn, yr⟩ := mem_closure_iff.mp front.1 N op hx
  have incl : U ∪ L ⊆ Fᶜ := parts ▸ (fun _ h => h.2)
  have inUnion : y ∈ U ∪ L := parts ▸ (show y ∈ N \ F from ⟨yn, connectedComponentIn_subset _ _ yr⟩)
  rw [connectedComponentIn_eq yr]
  rcases inUnion with h|h
  · exact Or.inl (up.subset_connectedComponentIn h (subset_union_left.trans incl))
  · exact Or.inr (lo.subset_connectedComponentIn h (subset_union_right.trans incl))

/-- Una carta plana en la traza determina todas las componentes incidentes
al punto. Las clausuras de las dos componentes cubren un entorno suyo. -/
theorem incident_components_of_flat {F : Set Plane} {x : Plane} (hx : x ∈ F) (chart : FlatAt F x) :
    ∃ a ∉ F, ∃ b ∉ F,
      x ∈ frontier (connectedComponentIn Fᶜ a) ∧ x ∈ frontier (connectedComponentIn Fᶜ b) ∧
      (∀ z, x ∈ frontier (connectedComponentIn Fᶜ z) →
        connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
        connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b) ∧
      closure (connectedComponentIn Fᶜ a) ∪ closure (connectedComponentIn Fᶜ b) ∈ 𝓝 x := by
  obtain ⟨N,U,L,op,xn,parts,up,lo,cu,cl⟩ := twoSides_of_flat chart
  have off : U ∪ L ⊆ Fᶜ := parts ▸ (fun _ h => h.2)
  obtain ⟨a,ha⟩ := closure_nonempty_iff.mp ⟨x,cu ⟨xn,hx⟩⟩
  obtain ⟨b,hb⟩ := closure_nonempty_iff.mp ⟨x,cl ⟨xn,hx⟩⟩
  have us := up.subset_connectedComponentIn ha (subset_union_left.trans off)
  have ls := lo.subset_connectedComponentIn hb (subset_union_right.trans off)
  have front {z : Plane} (h : x ∈ closure (connectedComponentIn Fᶜ z)) :
      x ∈ frontier (connectedComponentIn Fᶜ z) :=
    ⟨h,fun k => connectedComponentIn_subset _ _ (interior_subset k) hx⟩
  refine ⟨a,off (Or.inl ha),b,off (Or.inr hb),front (closure_mono us (cu ⟨xn,hx⟩)),
    front (closure_mono ls (cl ⟨xn,hx⟩)),?_,mem_of_superset (op.mem_nhds xn) ?_⟩
  · intro z hit
    exact (side_in_component op xn parts up lo hit).imp
      (fun h => connectedComponentIn_eq (h ha)) (fun h => connectedComponentIn_eq (h hb))
  · intro y hy
    by_cases yf : y ∈ F
    · exact Or.inl (closure_mono us (cu ⟨hy,yf⟩))
    · have inside : y ∈ U ∪ L := parts ▸ (show y ∈ N \ F from ⟨hy,yf⟩)
      exact inside.imp (fun k => subset_closure (us k)) (fun k => subset_closure (ls k))

theorem frontier_subset_trace {F : Set Plane} (closed : IsClosed F) (a : Plane) :
    frontier (connectedComponentIn Fᶜ a) ⊆ F := by
  intro x hx
  apply Classical.byContradiction
  intro outside
  obtain ⟨y, hy, hr⟩ := mem_closure_iff.mp hx.1 _ (closed.isOpen_compl.connectedComponentIn)
    (mem_connectedComponentIn (show x ∈ Fᶜ from outside))
  have same := (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hy).symm
  apply hx.2
  rw [(closed.isOpen_compl.connectedComponentIn).interior_eq, same]
  exact mem_connectedComponentIn outside

/-- En un tramo conexo y localmente plano de la traza, la incidencia de
una componente es constante a lo largo de todo el tramo. -/
theorem frontier_along_flat {F A : Set Plane} (sub : A ⊆ F) (conn : IsPreconnected A)
    (flat : ∀ x ∈ A, FlatAt F x) {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (a : Plane) :
    x ∈ frontier (connectedComponentIn Fᶜ a) ↔ y ∈ frontier (connectedComponentIn Fᶜ a) := by
  let R := connectedComponentIn Fᶜ a
  apply conn.induction₂ (fun u v => u ∈ frontier R ↔ v ∈ frontier R) _ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy
  intro u hu
  by_cases touch : u ∈ frontier R
  · obtain ⟨N, U, L, op, un, parts, up, lo, cu, cl⟩ := twoSides_of_flat (flat u hu)
    have localFront : N ∩ F ⊆ closure R := by
      rcases side_in_component op un parts up lo touch with inc|inc
      · exact cu.trans (closure_mono inc)
      · exact cl.trans (closure_mono inc)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds un), self_mem_nhdsWithin] with v vn vf
    exact iff_of_true touch ⟨localFront ⟨vn, sub vf⟩, fun int => (connectedComponentIn_subset Fᶜ a (interior_subset int)) (sub vf)⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_frontier.isOpen_compl.mem_nhds touch)] with v hv
    exact iff_of_false touch hv

/-- La frontera de toda componente que toca la curva se propaga por
las cartas locales a lo largo de la traza conexa entera. -/
theorem frontier_component {F : Set Plane} (nonempty : F.Nonempty) (closed : IsClosed F) (conn : IsPreconnected F)
    (flat : ∀ x ∈ F, FlatAt F x) {a : Plane} (outside : a ∉ F) :
    frontier (connectedComponentIn Fᶜ a) = F := by
  let R := connectedComponentIn Fᶜ a
  have proper : R ≠ univ := by
    obtain ⟨z, hz⟩ := nonempty
    intro all
    exact (connectedComponentIn_subset Fᶜ a (show z ∈ R from all ▸ mem_univ z)) hz
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨⟨a, mem_connectedComponentIn outside⟩, proper⟩
  have sub := frontier_subset_trace closed a
  refine Subset.antisymm sub (fun y hy => ?_)
  suffices test : x ∈ frontier R ↔ y ∈ frontier R from test.mp hx
  exact frontier_along_flat (Subset.rfl : F ⊆ F) conn flat (sub hx) hy a

/-- Si el complemento está separado, las dos componentes halladas en
una carta agotan el complemento. Ambas tienen frontera igual a la curva. -/
theorem two_components {F : Set Plane} (nonempty : F.Nonempty) (closed : IsClosed F) (conn : IsPreconnected F)
    (flat : ∀ x ∈ F, FlatAt F x) {a b : Plane} (ha : a ∉ F) (hb : b ∉ F)
    (different : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) ∧
    frontier (connectedComponentIn Fᶜ a) = F ∧ frontier (connectedComponentIn Fᶜ b) = F ∧
    connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b = Fᶜ := by
  let C := connectedComponentIn Fᶜ
  have frontier_eq (z) (hz : z ∉ F) := frontier_component nonempty closed conn flat hz
  have disj : Disjoint (C a) (C b) := Set.disjoint_left.mpr (fun _ h k =>
    different ((connectedComponentIn_eq h).trans (connectedComponentIn_eq k).symm))
  refine ⟨disj, frontier_eq a ha, frontier_eq b hb, Subset.antisymm (union_subset
    (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) ?_⟩
  obtain ⟨x, xf⟩ := nonempty
  obtain ⟨N, U, L, op, hn, parts, up, lo, cu, cl⟩ := twoSides_of_flat (flat x xf)
  have inhabit (S : Set Plane) (inc : N ∩ F ⊆ closure S) : S.Nonempty :=
    closure_nonempty_iff.mp ⟨x, inc ⟨hn, xf⟩⟩
  obtain ⟨u, hu⟩ := inhabit U cu
  obtain ⟨v, hv⟩ := inhabit L cl
  have options (z) (hz : z ∉ F) : C z = C u ∨ C z = C v := by
    have front : x ∈ frontier (C z) := (frontier_eq z hz) ▸ xf
    exact (side_in_component op hn parts up lo front).imp
      (fun h => connectedComponentIn_eq (h hu)) (fun h => connectedComponentIn_eq (h hv))
  intro z hz
  have uz := options z hz
  have za : C z = C a ∨ C z = C b := by
    rcases options a ha with h|h <;> rcases options b hb with k|k
    · exact (different (h.trans k.symm)).elim
    · simpa only [h, k] using uz
    · simpa only [h, k, or_comm] using uz
    · exact (different (h.trans k.symm)).elim
  have self : z ∈ C z := mem_connectedComponentIn hz
  change z ∈ C a ∨ z ∈ C b
  exact za.elim (fun h => Or.inl (h ▸ self)) (fun h => Or.inr (h ▸ self))

end PlanarWL.Tutte.PolygonSeparation
