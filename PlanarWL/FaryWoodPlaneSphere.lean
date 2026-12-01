import PlanarWL.FaryWoodSectors

/-! Toda circulación entera del dibujo maximal es suma de bordes de
caras. Se eliminan los vértices en orden de una proyección inyectiva.
Los radios que tienen flujo en el vértice mínimo apuntan al semiplano
superior de la proyección. Los sectores entre esos radios se descomponen
en triángulos sin volver a tocar un vértice ya eliminado. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set TriangleFaces
open PolygonSeparation (Plane)
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → Plane}

private def diff (w : V → V → ℤ) (x y : V) := w x y-w y x

private structure Weights (T : TriangleFaces G) (w : V → V → ℤ) : Prop where
  turn : ∀ i j k, T.Face i j k → w i j=w j k
  flow : Circulation G (diff w)

private theorem zero_weights (T : TriangleFaces G) : Weights T (fun _ _ => 0) :=
  ⟨by intros; rfl,⟨by simp [diff],by simp [diff],by simp [diff]⟩⟩

private theorem Weights.add {T : TriangleFaces G} {u v : V → V → ℤ}
    (a : Weights T u) (b : Weights T v) : Weights T (fun i j => u i j+v i j) := by
  have eq (i j : V) : diff (fun x y => u x y+v x y) i j=diff u i j+diff v i j := by unfold diff; ring
  exact ⟨fun i j k f => congrArg₂ (·+·) (a.turn i j k f) (b.turn i j k f),
    ⟨fun i j => by rw [eq,eq,a.flow.skew i j,b.flow.skew i j]; ring,
     fun i j off => by rw [eq,a.flow.supported i j off,b.flow.supported i j off,add_zero],
     fun i => by simp only [eq,Finset.sum_add_distrib,a.flow.closed,b.flow.closed,add_zero]⟩⟩

private theorem Weights.scale {T : TriangleFaces G} {u : V → V → ℤ} (a : Weights T u) (m : ℤ) :
    Weights T (fun i j => m*u i j) := by
  have eq (i j : V) : diff (fun x y => m*u x y) i j=m*diff u i j := by unfold diff; ring
  exact ⟨fun i j k f => congrArg (m*·) (a.turn i j k f),
    ⟨fun i j => by rw [eq,eq,a.flow.skew i j]; ring,
     fun i j off => by rw [eq,a.flow.supported i j off,mul_zero],
     fun i => by simp only [eq,←Finset.mul_sum,a.flow.closed,mul_zero]⟩⟩

private theorem sum_weights {T : TriangleFaces G} (w : V → V → V → ℤ) (valid : ∀ i, Weights T (w i)) :
    Weights T (fun x y => ∑ i, w i x y) := by
  suffices all : ∀ S : Finset V, Weights T (fun x y => ∑ i ∈ S, w i x y) from all _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using zero_weights T
  | insert i S off ih => simpa only [Finset.sum_insert off] using (valid i).add ih

private def delta (i x : V) : ℤ := if x=i then 1 else 0

private def Fan (T : TriangleFaces G) (h : V → ℝ) (s a b : V) : Prop :=
  ∃ w, Weights T w ∧ (∀ y, diff w s y=delta a y-delta b y) ∧
    ∀ x, h x<h s → ∀ y, diff w x y=0

private theorem Fan.reverse {T : TriangleFaces G} {h : V → ℝ} {s a b : V} (d : Fan T h s a b) : Fan T h s b a := by
  obtain ⟨u,hu,row,off⟩ := d
  refine ⟨_,hu.scale (-1),?_,?_⟩
  · intro y; have eq := row y; dsimp only [diff] at *; linarith
  · intro x hx y; have eq := off x hx y; dsimp only [diff] at *; linarith

private theorem Fan.join {T : TriangleFaces G} {h : V → ℝ} {s a b c : V}
    (ab : Fan T h s a b) (bc : Fan T h s b c) : Fan T h s a c := by
  obtain ⟨u,hu,r1,o1⟩ := ab
  obtain ⟨v,hv,r2,o2⟩ := bc
  refine ⟨_,hu.add hv,?_,?_⟩
  · intro y; have e := r1 y; have f := r2 y; dsimp only [diff] at *; linarith
  · intro x hx y; have e := o1 x hx y; have f := o2 x hx y; dsimp only [diff] at *; linarith

private theorem vertex_fan (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (T : TriangleFaces G) (bounded : ∀ i j k, EmptyFace G p i j k → T.Face i j k)
    (L : Plane →ₗ[ℝ] ℝ) {s a b : V} (sa : G.Adj s a) (sb : G.Adj s b)
    (upA : L (p s)<L (p a)) (upB : L (p s)<L (p b)) : Fan T (L ∘ p) s a b := by
  let h := L ∘ p
  have fan (i j : V) (si : G.Adj s i) (sj : G.Adj s j) (pos : 0<orient (p s) (p i) (p j)) :
      h s<h i → h s<h j → Fan T h s i j := by
    apply sector_induction full gp s (fun v w => h s<h v → h s<h w → Fan T h s v w) _ _ i j si sj pos
    · intro a b face ha hb
      obtain ⟨w,turn,flow,row,off⟩ := face_boundary_potential T (bounded _ _ _ face)
      exact ⟨w,⟨turn,flow⟩,row,fun x hx => off x (fun e => hx.ne (congrArg h e))
        (fun e => (hx.trans ha).ne (congrArg h e)) (fun e => (hx.trans hb).ne (congrArg h e))⟩
    · rintro a b k _ ⟨u,v,hu,hv,eq⟩ l r ha hb
      have mid : h s<h k := by
        have rep := congrArg L eq
        simp only [map_sub,map_add,map_smul,smul_eq_mul] at rep
        change L (p s)<L (p a) at ha
        change L (p s)<L (p b) at hb
        change L (p s)<L (p k)
        linarith [mul_pos hu (sub_pos.mpr ha),mul_pos hv (sub_pos.mpr hb)]
      exact (l ha mid).join (r mid hb)
  by_cases same : a=b
  · subst b
    exact ⟨_,zero_weights T,by simp [diff],by simp [diff]⟩
  rcases lt_or_gt_of_ne (gp s a b sa.ne sb.ne same) with neg|pos
  · have rev : orient (p s) (p b) (p a) = -orient (p s) (p a) (p b) := by unfold orient; ring
    exact (fan b a sb sa (rev ▸ neg_pos.mpr neg) upB upA).reverse
  · exact fan a b sa sb pos upA upB

private theorem clear_row (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (T : TriangleFaces G) (bounded : ∀ i j k, EmptyFace G p i j k → T.Face i j k)
    (L : Plane →ₗ[ℝ] ℝ) (inj : Function.Injective (L ∘ p)) (s : V)
    {f : V → V → ℤ} (flow : Circulation G f) (prior : ∀ x, L (p x)<L (p s) → ∀ y, f x y=0) :
    ∃ w, Weights T w ∧ (∀ y, diff w s y=f s y) ∧ ∀ x, L (p x)<L (p s) → ∀ y, diff w x y=0 := by
  by_cases empty : ∀ r, f s r=0
  · exact ⟨_,zero_weights T,by simp [diff,empty],by simp [diff]⟩
  obtain ⟨r,fr⟩ := not_forall.mp empty
  have active (i : V) (fi : f s i≠0) : G.Adj s i ∧ L (p s)<L (p i) := by
    have edge : G.Adj s i := Classical.byContradiction (fun e => fi (flow.supported _ _ e))
    refine ⟨edge,lt_of_not_ge (fun le => ?_)⟩
    have neq : L (p i)≠L (p s) := fun e => edge.ne (inj e).symm
    have zero := prior i (le.lt_of_ne neq) s
    exact fi (by rw [flow.skew,zero,neg_zero])
  have each (i : V) : ∃ w, Weights T w ∧ (∀ y, diff w s y=f s i*(delta i y-delta r y)) ∧
      ∀ x, L (p x)<L (p s) → ∀ y, diff w x y=0 := by
    by_cases zero : f s i=0
    · exact ⟨_,zero_weights T,by simp [diff,zero],by simp [diff]⟩
    obtain ⟨w,hw,row,off⟩ := vertex_fan full gp T bounded L (active _ zero).1 (active _ fr).1
      (active _ zero).2 (active _ fr).2
    have scale (x y : V) : diff (fun a b => f s i*w a b) x y=f s i*diff w x y := by unfold diff; ring
    exact ⟨_,hw.scale _,fun y => by rw [scale,row y],fun x hx y => by rw [scale,off x hx y,mul_zero]⟩
  choose w hw row off using each
  have sum (x y : V) : diff (fun a b => ∑ i, w i a b) x y=∑ i, diff (w i) x y := (Finset.sum_sub_distrib ..).symm
  refine ⟨_,sum_weights w hw,?_,fun x hx y => by simp only [sum,fun i => off i x hx y,Finset.sum_const_zero]⟩
  intro y
  rw [sum]
  simp only [fun i => row i y,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,flow.closed,zero_mul,sub_zero]
  simp [delta,mul_ite]

/-- La condición esférica de Wood se deduce de la geometría de las
caras vacías del dibujo maximal. -/
theorem spherical_of_empty_faces (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (T : TriangleFaces G) (bounded : ∀ i j k, EmptyFace G p i j k → T.Face i j k) : T.Spherical := by
  obtain ⟨L,inj⟩ := separating_projection full.1.1
  let h := L ∘ p
  have solve (S : Finset V) (upper : ∀ x∈S, ∀ y, h x≤h y → y∈S)
      (f : V → V → ℤ) (flow : Circulation G f) (off : ∀ x, x∉S → ∀ y, f x y=0) :
      ∃ w, Weights T w ∧ ∀ x y, diff w x y=f x y := by
    induction S using Finset.strongInductionOn generalizing f with
    | _ S ih =>
      by_cases ne : S.Nonempty
      · obtain ⟨s,hs,least⟩ := S.exists_min_image h ne
        have prior (x) (hx : h x<h s) := off x (fun mem => (not_le_of_gt hx) (least x mem))
        obtain ⟨w,hw,row,earlier⟩ := clear_row full gp T bounded L inj s flow prior
        let g (x y : V) := f x y-diff w x y
        have gf : Circulation G g :=
          ⟨fun x y => by dsimp [g]; rw [flow.skew x y,hw.flow.skew x y]; ring,
           fun x y no => by simp [g,flow.supported x y no,hw.flow.supported x y no],
           fun x => by simp only [g,Finset.sum_sub_distrib,flow.closed,hw.flow.closed,sub_zero]⟩
        have upper' : ∀ x∈S.erase s, ∀ y, h x≤h y → y∈S.erase s := by
          intro x hx y le
          obtain ⟨xs,xS⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨fun eq => not_le_of_gt ((least x xS).lt_of_ne (inj.ne xs.symm)) (eq ▸ le),upper x xS y le⟩
        have off' (x : V) (out : x∉S.erase s) (y : V) : g x y=0 := by
          by_cases eq : x=s
          · subst x; simp [g,row]
          have prev : x∉S := fun mem => out (Finset.mem_erase.mpr ⟨eq,mem⟩)
          have less : h x<h s := lt_of_not_ge (fun le => prev (upper s hs x le))
          simp [g,off x prev y,earlier x less y]
        obtain ⟨v,hv,eq⟩ := ih (S.erase s) (Finset.erase_ssubset hs) upper' g gf off'
        exact ⟨_,hw.add hv,fun x y => by have e := eq x y; dsimp [g,diff] at *; linarith only [e]⟩
      · refine ⟨_,zero_weights T,fun x y => ?_⟩
        simp [diff,off x (fun mem => ne ⟨x,mem⟩)]
  intro f flow
  obtain ⟨w,hw,eq⟩ := solve Finset.univ (by simp) f flow (by simp)
  exact ⟨w,hw.turn,fun x y _ => eq x y⟩

end
end PlanarWL.Tutte.Fary.Wood
