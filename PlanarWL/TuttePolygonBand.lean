import PlanarWL.FaryWoodGeometry
import PlanarWL.EquatorOrder

/-! Una banda poligonal a ambos lados de un ciclo en posición general.
Los lados de cada polígono paralelo tienen altura orientada constante.
Los radios por un vértice separan los dos lados incidentes. -/

namespace PlanarWL.Tutte.PolygonBand

open Set Filter PolygonSeparation Fary.Wood
open scoped Topology Classical
noncomputable section

variable {n : ℕ}

private def det (a b : Plane) := a.1*b.2 - a.2*b.1

private theorem det_smul_right (a b : Plane) (t : ℝ) : det a (t • b) = t * det a b := by
  unfold det; dsimp; ring

private theorem frame (u v x : Plane) (unit : det u v=1) :
    x = det x v • u + det u x • v := by
  have scale : det u v • x = det x v • u + det u x • v := by
    ext <;> unfold det <;> dsimp <;> ring
  rwa [unit,one_smul] at scale

def tangent (u : ZMod n → Plane) (i : ZMod n) := u (i+1)-u i

def direction (u : ZMod n → Plane) (i : ZMod n) : Plane :=
  let a := tangent u (i-1)
  let b := tangent u i
  (det a b)⁻¹ • (b-a)

def parallel (u : ZMod n → Plane) (t : ℝ) (i : ZMod n) : Plane := u i + t • direction u i

@[simp] theorem parallel_zero (u : ZMod n → Plane) (i : ZMod n) : parallel u 0 i = u i := by
  simp [parallel]

def side (u : ZMod n → Plane) (i : ZMod n) (h : ℝ) := AffineMap.lineMap (u i) (u (i+1)) h

private def height (u : ZMod n → Plane) (i : ZMod n) (z : Plane) := det (tangent u i) (z-u i)
private def along (u : ZMod n → Plane) (i : ZMod n) (z : Plane) := det (z-u i) (direction u i)

private theorem normals {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u) (i : ZMod n) :
    det (tangent u (i-1)) (direction u i)=1 ∧ det (tangent u i) (direction u i)=1 := by
  let a := tangent u (i-1)
  let b := tangent u i
  letI : NeZero n := ⟨by omega⟩
  have ne (j : ZMod n) := (step_adj size j).ne
  have distinct : i-1≠i := by simpa only [sub_add_cancel] using ne (i-1)
  have turn := gp (i-1) i (i+1) distinct (Article.prev_ne_next size i) (ne i)
  have eq : det a b=orient (u (i-1)) (u i) (u (i+1)) := by
    simp only [a,b,tangent,sub_add_cancel,det,orient,Prod.fst_sub,Prod.snd_sub]; ring
  have nonzero : det a b≠0 := eq ▸ turn
  have both : det a (b-a)=det a b ∧ det b (b-a)=det a b := by
    dsimp [det]; constructor <;> ring
  change det a ((det a b)⁻¹ • (b-a))=1 ∧ det b ((det a b)⁻¹ • (b-a))=1
  simp only [det_smul_right,both.1,both.2,inv_mul_cancel₀ nonzero,and_self]

private theorem displacement_heights {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    (i : ZMod n) (t : ℝ) :
    height u i (parallel u t i)=t ∧ height u i (parallel u t (i+1))=t := by
  have l := (normals size gp i).2
  have r := (normals size gp (i+1)).1
  rw [add_sub_cancel_right] at r
  have endeq : parallel u t (i+1)-u i = tangent u i + t • direction u (i+1) := by
    unfold parallel tangent; abel
  have add (a b c : Plane) : det a (b+c)=det a b+det a c := by unfold det; dsimp; ring
  have self (a : Plane) : det a a=0 := by simp [det,mul_comm]
  constructor
  · simp [height,parallel,det_smul_right,l]
  · simp only [height,endeq,add,self,det_smul_right,r,mul_one,zero_add]

private theorem coords_mix (u : ZMod n → Plane) (i : ZMod n) (a b : Plane) (h : ℝ) :
    height u i (AffineMap.lineMap a b h)=(1-h)*height u i a+h*height u i b ∧
    along u i (AffineMap.lineMap a b h)=(1-h)*along u i a+h*along u i b := by
  simp only [AffineMap.lineMap_apply_module,height,along,det,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> ring

private theorem along_self (u : ZMod n → Plane) (i : ZMod n) (t : ℝ) :
    along u i (parallel u t i)=0 := by
  simp only [along,parallel,add_sub_cancel_left,det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

private theorem strip_height {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    (i : ZMod n) (t h : ℝ) : height u i (side (parallel u t) i h)=t := by
  rw [side,(coords_mix ..).1,(displacement_heights size gp i t).1,(displacement_heights size gp i t).2]; ring

private theorem separated_neighbors {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    (i : ZMod n) : ∀ᶠ t in 𝓝 (0 : ℝ),
    along u i (parallel u t (i-1)) < 0 ∧ 0 < along u i (parallel u t (i+1)) := by
  have pos := (normals size gp i).2
  have neg := (normals size gp i).1
  have eq : along u i (u (i-1)) = -det (tangent u (i-1)) (direction u i) := by
    simp only [along,tangent,sub_add_cancel,det,Prod.fst_sub,Prod.snd_sub]; ring
  have l : Continuous (fun t => along u i (parallel u t (i-1))) := by unfold along parallel det; fun_prop
  have r : Continuous (fun t => along u i (parallel u t (i+1))) := by unfold along parallel det; fun_prop
  exact (l.continuousAt.eventually_lt continuousAt_const (by simp [eq,neg])).and
    (continuousAt_const.eventually_lt r.continuousAt (by simpa [along,tangent] using pos.symm ▸ zero_lt_one))

/-- Si dos parámetros describen el mismo punto de la banda, tienen la
misma altura y el mismo punto de base sobre el ciclo. -/
def Faithful (u : ZMod n → Plane) (width : ℝ) : Prop :=
  ∀ (i j : ZMod n) (t s h k : ℝ), |t|<width → |s|<width → h∈Icc (0:ℝ) 1 → k∈Icc (0:ℝ) 1 →
    side (parallel u t) i h = side (parallel u s) j k → t=s ∧ side u i h=side u j k

private theorem at_common_vertex {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    (i : ZMod n) {t s h k : ℝ} (hin : h∈Icc (0:ℝ) 1) (kin : k∈Icc (0:ℝ) 1)
    (neg : along u (i+1) (parallel u t i)<0) (pos : 0<along u (i+1) (parallel u s (i+1+1)))
    (eq : side (parallel u t) i h = side (parallel u s) (i+1) k) :
    t=s ∧ side u i h = side u (i+1) k := by
  have comp := congrArg (along u (i+1)) eq
  simp only [side,(coords_mix ..).2,along_self,mul_zero,add_zero,zero_add] at comp
  have hz : (1-h)*along u (i+1) (parallel u t i)=0 := le_antisymm
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hin.2) neg.le) (comp ▸ mul_nonneg kin.1 pos.le)
  obtain rfl : h=1 := by have := (mul_eq_zero.mp hz).resolve_right neg.ne; linarith
  obtain rfl : k=0 := (mul_eq_zero.mp (comp.symm.trans hz)).resolve_right pos.ne'
  simp only [side,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] at eq ⊢
  exact ⟨(displacement_heights size gp (i+1) t).1.symm.trans
    ((congrArg (height u (i+1)) eq).trans (displacement_heights size gp (i+1) s).1),trivial⟩

theorem exists_width {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    (draw : Drawing (polygonGraph n) u) : ∃ w>0, Faithful u w := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have all := eventually_all.mpr (separated_neighbors size gp)
  have away (i j : ZMod n) : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0),
      i≠j → i≠j+1 → i+1≠j → Disjoint
        (segment ℝ (parallel u z.1 i) (parallel u z.1 (i+1)))
        (segment ℝ (parallel u z.2 j) (parallel u z.2 (j+1))) := by
    by_cases d : i≠j ∧ i≠j+1 ∧ i+1≠j
    · have old := closed_edges_disjoint draw (step_adj size i) (step_adj size j)
        d.1 d.2.1 d.2.2 (fun eq => d.1 (add_right_cancel eq))
      have c (f : ℝ×ℝ → ℝ) (hf : Continuous f) (k : ZMod n) : Continuous (fun z => parallel u (f z) k) := by
        unfold parallel; fun_prop
      have near := eventually_disjoint (c _ continuous_fst i) (c _ continuous_fst (i+1))
        (c _ continuous_snd j) (c _ continuous_snd (j+1)) (t₀:=(0,0)) (by simpa using old)
      exact near.mono (fun _ a _ _ _ => a)
    · exact .of_forall (fun _ a b c => (d ⟨a,b,c⟩).elim)
  have pair := eventually_all.mpr (fun i => eventually_all.mpr (away i))
  obtain ⟨w,hw,wide⟩ := Metric.mem_nhds_iff.mp (pair.and
    ((continuous_fst.tendsto ((0,0):ℝ×ℝ)).eventually all |>.and ((continuous_snd.tendsto ((0,0):ℝ×ℝ)).eventually all)))
  refine ⟨w,hw,?_⟩
  intro i j t s h k ht hs hin kin eq
  have ball : (t,s) ∈ Metric.ball ((0,0):ℝ×ℝ) w := by
    rw [←ball_prod_same]; simpa [Metric.mem_ball,Real.dist_eq] using And.intro ht hs
  obtain ⟨off,lt,ls⟩ := wide ball
  by_cases same : i=j
  · subst j
    obtain rfl : t=s := (strip_height size gp i t h).symm.trans ((congrArg (height u i) eq).trans (strip_height size gp i s k))
    have ne : parallel u t i ≠ parallel u t (i+1) := by
      intro equal; have pos := (lt i).2; rw [←equal,along_self] at pos; exact lt_irrefl _ pos
    exact ⟨rfl,congrArg _ (AffineMap.lineMap_injective (k:=ℝ) ne eq)⟩
  by_cases next : i+1=j
  · subst j
    exact at_common_vertex size gp i hin kin (by simpa using (lt (i+1)).1) (ls (i+1)).2 eq
  by_cases prev : j+1=i
  · subst i
    have res := at_common_vertex size gp j kin hin (by simpa using (ls (j+1)).1) (lt (j+1)).2 eq.symm
    exact ⟨res.1.symm,res.2.symm⟩
  have member (v : ZMod n → Plane) (l : ZMod n) {f : ℝ} (hf : f∈Icc (0:ℝ) 1) :
      side v l f∈segment ℝ (v l) (v (l+1)) := by
    rw [segment_eq_image_lineMap]; exact ⟨f,hf,rfl⟩
  exact (disjoint_left.mp (off i j same (Ne.symm prev) next) (member _ i hin) (eq ▸ member _ j kin)).elim

/-- El punto de base y el desplazamiento de un punto de la banda. -/
def Layer (u : ZMod n → Plane) (t : ℝ) (z base : Plane) : Prop :=
  ∃ (i : ZMod n) (h : ℝ), h∈Icc (0:ℝ) 1 ∧ side (parallel u t) i h=z ∧ side u i h=base

theorem Faithful.unique {u : ZMod n → Plane} {w t s : ℝ} (good : Faithful u w)
    (ht : |t|<w) (hs : |s|<w) {z a b : Plane} (x : Layer u t z a) (y : Layer u s z b) :
    t=s ∧ a=b := by
  obtain ⟨i,h,hin,pos,rfl⟩ := x
  obtain ⟨j,k,kin,pos',rfl⟩ := y
  exact good i j t s h k ht hs hin kin (pos.trans pos'.symm)

theorem vertex_layer (u : ZMod n → Plane) (i : ZMod n) (t : ℝ) :
    Layer u t (parallel u t i) (u i) :=
  ⟨i,0,⟨le_rfl,zero_le_one⟩,AffineMap.lineMap_apply_zero ..,AffineMap.lineMap_apply_zero ..⟩

theorem layer_iff_on {u : ZMod n → Plane} {t : ℝ} {z : Plane} :
    (∃ b, Layer u t z b) ↔ z∈boundaryTrace (parallel u t) id := by
  constructor
  · rintro ⟨_,i,h,hin,rfl,_⟩
    apply mem_iUnion.mpr ⟨i,?_⟩
    rw [segment_eq_image_lineMap]; exact ⟨h,hin,rfl⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨h,hin,eq⟩ := hi
    exact ⟨side u i h,i,h,hin,eq,rfl⟩

theorem layer_off {u : ZMod n → Plane} {w t : ℝ} (good : Faithful u w)
    (ht : |t|<w) (nz : t≠0) {z b : Plane} (h : Layer u t z b) : z∉boundaryTrace u id := by
  intro on
  have zero : parallel u 0=u := funext (parallel_zero u)
  obtain ⟨b',other⟩ := layer_iff_on.mpr (show z∈boundaryTrace (parallel u 0) id by rwa [zero])
  exact nz (good.unique ht (by rw [abs_zero]; exact (abs_nonneg t).trans_lt ht) h other).1

/-- La banda cubre un entorno del punto medio de cada lado. En la base
formada por el lado y su radio, las dos coordenadas recuperan los parámetros. -/
theorem covers_midpoint {u : ZMod n → Plane} (size : 3≤n) (gp : GeneralPosition u)
    {w : ℝ} (hw : 0<w) (i : ZMod n) :
    ∀ᶠ z in 𝓝 (side u i (1/2)), ∃ t b, |t|<w ∧ Layer u t z b := by
  let m := side u i (1/2)
  let H := height u i
  let A := along u i
  let B := fun z => A (parallel u (H z) (i+1))
  have ch : Continuous H := by unfold H height det; fun_prop
  have ca : Continuous A := by unfold A along det; fun_prop
  have cb : Continuous B := by unfold B; apply ca.comp; unfold parallel; fun_prop
  have start : A (u i)=0 := by simp [A,along,det]
  have last : A (u (i+1))=1 := (normals size gp i).2
  have hm : H m=0 := by
    have eq := strip_height size gp i 0 (1/2)
    simpa only [show parallel u 0=u from funext (parallel_zero u)] using eq
  have am : A m=1/2 := by
    change along u i (AffineMap.lineMap _ _ _) = _
    rw [(coords_mix ..).2,show along u i (u i)=0 from start,show along u i (u (i+1))=1 from last]; ring
  have bm : B m=1 := by simpa only [B,hm,parallel_zero] using last
  have small := ch.abs.continuousAt.eventually_lt continuousAt_const (by simpa [hm] using hw : |H m|<w)
  have positive := continuousAt_const.eventually_lt ca.continuousAt (show 0<A m by rw [am]; norm_num)
  have below := ca.continuousAt.eventually_lt cb.continuousAt (show A m<B m by rw [am,bm]; norm_num)
  filter_upwards [small,positive,below] with z hz az bz
  let h := A z / B z
  have pos := az.trans bz
  have hin : h∈Icc (0:ℝ) 1 := ⟨(div_pos az pos).le,(div_le_one pos).mpr bz.le⟩
  let y := side (parallel u (H z)) i h
  refine ⟨H z,side u i h,hz,i,h,hin,?_,rfl⟩
  have ay : A y = A z := by
    change along u i (AffineMap.lineMap _ _ _) = _
    rw [(coords_mix ..).2,along_self,mul_zero,zero_add]
    exact div_mul_cancel₀ _ pos.ne'
  have hy : H y=H z := strip_height size gp i _ _
  have rep (z : Plane) : z-u i = A z • tangent u i + H z • direction u i :=
    frame _ _ _ (normals size gp i).2
  exact sub_left_inj.mp ((rep y).trans (by rw [ay,hy,←rep]))

end
end PlanarWL.Tutte.PolygonBand
