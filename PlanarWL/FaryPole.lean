import PlanarWL.FaryRegion
import Mathlib.Topology.PartialHomeomorph

/-! Cambio de cara del dibujo sobre la esfera. En el exterior del cuadrado
de centro a y radio r, esta proyección es una involución. Intercambia el
borde del cuadrado con el infinito y es proyectiva en cada uno de los
cuatro sectores definidos por la coordenada dominante. -/

namespace PlanarWL.Tutte.Fary

open Set Filter Metric
open scoped Topology
open PolygonSeparation (Plane)

noncomputable section

def poleMap (a : Plane) (r : ℝ) (x : Plane) : Plane :=
  a + (r / (dist x a - r)) • (x - a)

theorem dist_pole {a x : Plane} {r : ℝ} (rp : 0 < r) (hx : r < dist x a) :
    dist (poleMap a r x) a = r * dist x a / (dist x a - r) := by
  rw [poleMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos rp (sub_pos.mpr hx)), ← dist_eq_norm]
  ring

theorem pole_gap {a x : Plane} {r : ℝ} (rp : 0 < r) (hx : r < dist x a) :
    dist (poleMap a r x) a - r = r^2 / (dist x a - r) := by
  rw [dist_pole rp hx]
  field_simp [(sub_pos.mpr hx).ne']
  ring

theorem pole_outside {a x : Plane} {r : ℝ} (rp : 0 < r) (hx : r < dist x a) :
    r < dist (poleMap a r x) a :=
  sub_pos.mp ((pole_gap rp hx).symm ▸ div_pos (sq_pos_of_pos rp) (sub_pos.mpr hx))

theorem pole_involution {a x : Plane} {r : ℝ} (rp : 0 < r) (hx : r < dist x a) :
    poleMap a r (poleMap a r x) = x := by
  unfold poleMap at ⊢
  rw [show dist (a + (r / (dist x a-r)) • (x-a)) a-r = r^2 / (dist x a-r) from pole_gap rp hx,
    add_sub_cancel_left,smul_smul]
  rw [show r / (r^2/(dist x a-r)) * (r/(dist x a-r)) = 1 by field_simp [rp.ne',(sub_pos.mpr hx).ne']; ring]
  rw [one_smul,add_sub_cancel]

theorem continuousOn_pole (a : Plane) (r : ℝ) :
    ContinuousOn (poleMap a r) (closedBall a r)ᶜ := by
  intro x hx
  change ¬ dist x a ≤ r at hx
  have ne : dist x a - r ≠ 0 := (sub_pos.mpr (lt_of_not_ge hx)).ne'
  apply ContinuousAt.continuousWithinAt
  unfold poleMap
  fun_prop (disch := assumption)

def poleChart (a : Plane) {r : ℝ} (rp : 0 < r) : PartialHomeomorph Plane Plane where
  toFun := poleMap a r
  invFun := poleMap a r
  source := (closedBall a r)ᶜ
  target := (closedBall a r)ᶜ
  map_source' _ hx := not_le.mpr (pole_outside rp (lt_of_not_ge hx))
  map_target' _ hx := not_le.mpr (pole_outside rp (lt_of_not_ge hx))
  left_inv' _ hx := pole_involution rp (lt_of_not_ge hx)
  right_inv' _ hx := pole_involution rp (lt_of_not_ge hx)
  open_source := isClosed_closedBall.isOpen_compl
  open_target := isClosed_closedBall.isOpen_compl
  continuousOn_toFun := continuousOn_pole a r
  continuousOn_invFun := continuousOn_pole a r

private theorem antitone_gap {r d m : ℝ} (dpos : r < d) (dm : d ≤ m) :
    r^2/(m-r) ≤ r^2/(d-r) :=
  div_le_div_of_nonneg_left (sq_nonneg r) (sub_pos.mpr dpos) (sub_le_sub_right dm r)

/-- La imagen de una región acotada que contiene un cuadrado alrededor del
polo es la componente no acotada del complemento de la traza transformada. -/
theorem bounded_face_image {T R : Set Plane} {a : Plane} {r s : ℝ} (rp : 0 < r) (rs : r < s)
    (inside : ball a s ⊆ R) (op : IsOpen R) (conn : IsPreconnected R) (bound : Bornology.IsBounded R)
    (off : R ⊆ Tᶜ) (front : frontier R ⊆ T) :
    ∃ z ∉ poleMap a r '' T,
      ¬ Bornology.IsBounded (connectedComponentIn (poleMap a r '' T)ᶜ z) ∧
      frontier (connectedComponentIn (poleMap a r '' T)ᶜ z) = poleMap a r '' frontier R := by
  let e := poleChart a rp
  let S := e '' (e.source ∩ R)
  have subS : S ⊆ e.target := fun _ ⟨w,hw,eq⟩ => eq ▸ e.map_source hw.1
  have imageR : e.IsImage R S := PartialHomeomorph.IsImage.of_image_eq
    (show S = e.target ∩ S from (inter_eq_right.mpr subS).symm)
  have sOpen : IsOpen S := by
    rw [← inter_eq_right.mpr subS]
    exact imageR.isOpen_iff.mp (e.open_source.inter op)
  have trimmed : IsConnected (e.source ∩ R) := by
    rw [inter_comm]
    exact trim_region rp rs op conn inside
  have sConn : IsConnected S := trimmed.image _ (e.continuousOn.mono inter_subset_left)
  have frontR : frontier R ⊆ e.source := by
    intro x hx
    by_contra out
    have near : dist x a ≤ r := by simpa [e,poleChart] using out
    apply hx.2
    rw [op.interior_eq]
    exact inside (lt_of_le_of_lt near rs)
  obtain ⟨M,big,cap⟩ := bound.subset_ball_lt r a
  let margin := r^2/(M-r)
  have marginPos : 0 < margin := div_pos (sq_pos_of_pos rp) (sub_pos.mpr big)
  have gap : S ⊆ {x | r + margin ≤ dist x a} := by
    rintro y ⟨x,⟨hx,hr⟩,rfl⟩
    have h : r < dist x a := lt_of_not_ge hx
    have g := pole_gap rp h
    have m := antitone_gap h (Metric.mem_ball.mp (cap hr)).le
    change r + margin ≤ dist (poleMap a r x) a
    dsimp [margin]
    linarith
  have frontS : frontier S ⊆ e.target := by
    intro x hx
    have h := closure_minimal gap (isClosed_le continuous_const (continuous_id.dist continuous_const)) hx.1
    exact not_le.mpr (lt_of_lt_of_le (lt_add_of_pos_right r marginPos) h)
  have boundary : frontier S = poleMap a r '' frontier R := by
    have h := imageR.frontier.image_eq
    rw [inter_eq_right.mpr frontR,inter_eq_right.mpr frontS] at h
    exact h.symm
  have traceOutside (v) (hv : v ∈ T) : v ∈ e.source := by
    intro near
    exact off (inside (lt_of_le_of_lt near rs)) hv
  have disj : S ⊆ (poleMap a r '' T)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact off hx.2 ((e.injOn (traceOutside y hy) hx.1 eq) ▸ hy)
  obtain ⟨z,hz⟩ := sConn.nonempty
  have component := component_of_frontier sOpen sConn.isPreconnected disj (boundary ▸ image_mono front) hz
  refine ⟨z,disj hz,component ▸ ?_,component ▸ boundary⟩
  intro bounded
  obtain ⟨N,hn,limit⟩ := bounded.subset_ball_lt r a
  let d := min ((s-r)/2) (r^2/(N-r))
  have dp : 0 < d := lt_min (by linarith) (div_pos (sq_pos_of_pos rp) (sub_pos.mpr hn))
  have ds : r + d < s := by have := min_le_left ((s-r)/2) (r^2/(N-r)); dsimp [d]; linarith
  let x : Plane := a + (r+d,0)
  have radius : dist x a = r+d := by
    rw [dist_eq_norm]
    simp [x,Prod.norm_def,Real.norm_eq_abs,abs_of_pos (add_pos rp dp), (add_pos rp dp).le]
  have hdx : r < dist x a := by rw [radius]; linarith
  have imageX : e x ∈ S := ⟨x,⟨not_le.mpr hdx,inside (show dist x a < s by rw [radius]; exact ds)⟩,rfl⟩
  have near : dist (poleMap a r x) a < N := limit imageX
  have g := pole_gap rp hdx
  rw [radius,add_sub_cancel_left] at g
  have hd : d ≤ r^2/(N-r) := min_le_right _ _
  have hd' := (le_div_iff₀ (sub_pos.mpr hn)).mp hd
  have strict : r^2/d < N-r := by linarith
  have h := (div_lt_iff₀ dp).mp strict
  nlinarith

end
end PlanarWL.Tutte.Fary
