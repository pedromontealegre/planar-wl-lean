import PlanarWL.PolygonJordan
import Mathlib.Analysis.NormedSpace.Connected

/-! Regiones del dibujo usadas en el cambio de cara exterior. Al quitar un
cuadrado cerrado pequeño en el interior de una región, el resto sigue
conexo. La norma del producto real es la norma del máximo. -/

namespace PlanarWL.Tutte.Fary

open Set Filter Metric
open scoped Topology
open PolygonSeparation (Plane)

theorem trace_closed {X : Type*} [Finite X] (J : SimpleGraph X) (p : X → Plane) :
    IsClosed (drawingTrace J p) := by
  have sides : {z | ∃ u v, J.Adj u v ∧ z ∈ segment ℝ (p u) (p v)} =
      ⋃ e : {e : X × X // J.Adj e.1 e.2}, segment ℝ (p e.val.1) (p e.val.2) := by
    ext z
    exact ⟨fun ⟨u,v,edge,h⟩ => mem_iUnion.mpr ⟨⟨(u,v),edge⟩,h⟩,fun h => by
      obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact ⟨_,_,e.property,he⟩⟩
  exact (finite_range p).isClosed.union (sides ▸ isClosed_iUnion_of_finite (fun _ =>
    PolygonSeparation.closed_segment _ _))

/-- Una banda radial conexa se parametriza por una dirección y un radio. -/
theorem radialBand_connected (a : Plane) {s : Set ℝ} (positive : ∀ t ∈ s, 0 < t)
    (hs : IsConnected s) : IsConnected {x : Plane | dist x a ∈ s} := by
  have rank : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank (by
    simp [Plane, Module.finrank_prod])
  have sphere := isConnected_sphere rank (0 : Plane) (by norm_num : (0 : ℝ) ≤ 1)
  let f (q : Plane × ℝ) : Plane := a + q.2 • q.1
  have image : f '' (Metric.sphere (0 : Plane) 1 ×ˢ s) = {x : Plane | dist x a ∈ s} := by
    ext x
    constructor
    · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      have unit : ‖v‖ = 1 := by simpa using hv
      change dist (a + t • v) a ∈ s
      simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (positive t ht), unit] using ht
    · intro hx
      let d := ‖x-a‖
      have hd : d ∈ s := hx
      have pos := positive d hd
      refine ⟨(d⁻¹ • (x-a), d), ⟨?_,hd⟩,?_⟩
      · change ‖d⁻¹ • (x-a) - 0‖ = 1
        rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
        exact inv_mul_cancel₀ pos.ne'
      · change a + d • d⁻¹ • (x-a) = x
        rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
        abel
  rw [←image]
  exact (sphere.prod hs).image _ (show Continuous f by dsimp [f]; fun_prop).continuousOn

/-- En un espacio localmente conexo, al recortar un abierto por otro, una
intersección conexa basta para que el abierto restante quede conexo. -/
private theorem connected_of_open_cover {R U V : Set Plane} (connected : IsPreconnected R)
    (uo : IsOpen U) (vo : IsOpen V) (cover : R = U ∪ V) (overlap : IsConnected (U ∩ V)) :
    IsConnected U := by
  obtain ⟨x,xu,xv⟩ := overlap.nonempty
  let C := connectedComponentIn U x
  have ov : U ∩ V ⊆ C := overlap.isPreconnected.subset_connectedComponentIn ⟨xu,xv⟩ inter_subset_left
  have cmem : x ∈ C := mem_connectedComponentIn xu
  have all : U ⊆ C := by
    intro y yu
    have prop : (x ∈ C ∪ V ↔ y ∈ C ∪ V) := by
      apply connected.induction₂ (fun a b => a ∈ C ∪ V ↔ b ∈ C ∪ V) _
        (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
        (cover ▸ Or.inl xu) (cover ▸ Or.inl yu)
      intro z hz
      by_cases yes : z ∈ C ∪ V
      · filter_upwards [mem_nhdsWithin_of_mem_nhds ((uo.connectedComponentIn.union vo).mem_nhds yes)] with w hw
        exact iff_of_true yes hw
      · have zu : z ∈ U := ((cover ▸ hz) : z ∈ U ∪ V).resolve_right (fun h => yes (Or.inr h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (uo.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn zu))] with w hw
        refine iff_of_false yes (fun test => ?_)
        have wc : w ∈ C := test.elim id (fun wv => ov ⟨connectedComponentIn_subset _ _ hw,wv⟩)
        have same := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq wc).symm
        apply yes ∘ Or.inl
        change z ∈ connectedComponentIn U x
        rw [←same]
        exact mem_connectedComponentIn zu
    exact (prop.mp (Or.inl cmem)).elim id (fun yv => ov ⟨yu,yv⟩)
  have eq : U = C := all.antisymm (connectedComponentIn_subset _ _)
  exact eq ▸ isConnected_connectedComponentIn_iff.mpr xu

theorem trim_region {R : Set Plane} {a : Plane} {r s : ℝ} (rp : 0 < r) (lt : r < s)
    (op : IsOpen R) (conn : IsPreconnected R) (inside : ball a s ⊆ R) :
    IsConnected (R ∩ (closedBall a r)ᶜ) := by
  let U := R ∩ (closedBall a r)ᶜ
  let V := ball a s
  have cover : R = U ∪ V := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ closedBall a r
      · exact Or.inr (lt_of_le_of_lt h lt)
      · exact Or.inl ⟨hx,h⟩
    · exact fun h => h.elim And.left (fun v => inside v)
  apply connected_of_open_cover conn (op.inter isClosed_closedBall.isOpen_compl) isOpen_ball cover
  have eq : U ∩ V = {x : Plane | dist x a ∈ Ioo r s} := by
    ext x
    change ((x ∈ R ∧ ¬dist x a ≤ r) ∧ dist x a < s) ↔ r < dist x a ∧ dist x a < s
    exact ⟨fun h => ⟨lt_of_not_ge h.1.2,h.2⟩,fun h => ⟨⟨inside h.2,not_le.mpr h.1⟩,h.2⟩⟩
  rw [eq]
  exact radialBand_connected a (fun _ h => rp.trans h.1) (isConnected_Ioo lt)

/-- Un abierto conexo cuya frontera está en la traza es una componente del
complemento, siempre que sea disjunto de dicha traza. -/
theorem component_of_frontier {S T : Set Plane} (op : IsOpen S) (conn : IsPreconnected S)
    (off : S ⊆ Tᶜ) (boundary : frontier S ⊆ T) {x : Plane} (hx : x ∈ S) :
    connectedComponentIn Tᶜ x = S := by
  apply Subset.antisymm _ (conn.subset_connectedComponentIn hx off)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op ⟨x,mem_connectedComponentIn (off hx),hx⟩
  rintro y ⟨ys,yc⟩
  by_contra no
  exact connectedComponentIn_subset _ _ yc (boundary ⟨ys,fun hi => no (interior_subset hi)⟩)

end PlanarWL.Tutte.Fary
