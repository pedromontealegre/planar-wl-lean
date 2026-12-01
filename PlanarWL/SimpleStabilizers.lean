import PlanarWL.PatchPositions
import PlanarWL.FlagGeometry

/-! Transporte de filas en una subdivisión simple de la sección 7.
Fijar los intermedios de dos aristas consecutivas fija tres esquinas. -/

namespace PlanarWL.Article

open Core
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}

/-- Los tres clavos de una arista simple tienen un determinante transversal
proporcional a t. Separan los coeficientes afines para todo t positivo. -/
theorem Occurrence.simple_edge_independent (o : Occurrence G (subdivision s.graph 1)) {t : ℝ} (positive : 0<t)
    (w : s.graph.edgeSet × Fin 1) {a b : Fin s.order} (ends : w.1.val=s(a,b)) :
    let P := coordinateMatrix (s.cloud G o.corners o.marks false t)
    AffineIndependent ℝ ![P (o.corners a),P (o.corners b),P (o.midVertex w)] := by
  let P := coordinateMatrix (s.cloud G o.corners o.marks false t)
  let A := s.vertexMatrix a
  let B := s.vertexMatrix b
  have edge : s.graph.Adj a b := (show s(a,b) ∈ s.graph.edgeSet from ends ▸ w.1.property)
  obtain ⟨c,_,base⟩ := s.edge_frame a b edge
  let C := s.vertexMatrix c
  have corners (i) : P (o.corners i)=s.vertexMatrix i := by
    funext j
    fin_cases j <;> simp [P,Solid.vertexMatrix,coordinateMatrix,o.cloud_corner]
  have middle : P (o.midVertex w)=((1+t)/2) • (A+B) := by
    funext j
    fin_cases j <;> simp [P,A,B,Solid.vertexMatrix,coordinateMatrix,o.cloud_simple_midpoint t w ends,mul_add]
  have basis : Lens.volume A B C ≠ 0 := by
    intro zero
    apply base
    apply eval_injective
    calc
      _ = Lens.volume A B C := s.vertex_det a b c
      _ = 0 := zero
      _ = eval (0 : Coeff) := by simp [eval]
  have det : Lens.volume (B-A) (((1+t)/2) • (A+B)-A) (C-A) = -t*Lens.volume A B C := by
    simp [Lens.volume,Matrix.det_fin_three]
    ring
  have four := Lens.affine_of_volume (det ▸ mul_ne_zero (neg_ne_zero.mpr positive.ne') basis)
  let inc : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
  have result := four.comp_embedding inc
  have restrict : ![A,B,((1+t)/2) • (A+B),C] ∘ (inc : Fin 3 → Fin 4) =
      ![A,B,((1+t)/2) • (A+B)] := by
    funext i
    fin_cases i <;> rfl
  rw [restrict] at result
  change AffineIndependent ℝ ![P (o.corners a),P (o.corners b),P (o.midVertex w)]
  rw [corners,corners,middle]
  exact result

omit [Fintype V] in
private theorem fixed_sum {p : V → Point3} {k : V ≃ V}
    (gram : ∀ i j, dot3 (p i) (p j) = dot3 (p (k i)) (p (k j)))
    {u a b : V} (fix : k u=u) {r : ℝ} (nr : r ≠ 0) (atMid : p u = r • (p a+p b)) :
    p (k a)+p (k b) = p a+p b := by
  let D := (p (k a)+p (k b)) - (p a+p b)
  have add (u v w : Point3) : dot3 u (v+w) = dot3 u v+dot3 u w := by simp [dot3]; ring
  have sub (u v w : Point3) : dot3 u (v-w) = dot3 u v-dot3 u w := by simp [dot3]; ring
  have scale (u v : Point3) : dot3 u (r • v) = r*dot3 u v := by simp [dot3]; ring
  have test (z : V) : dot3 (p z) D=0 := by
    obtain ⟨i,rfl⟩ := k.surjective z
    have eq := gram i u
    rw [fix,atMid,scale,scale] at eq
    have same := mul_left_cancel₀ nr eq
    simp only [add] at same
    simp only [D,sub,add,← gram i a,← gram i b]
    linarith
  have sq : dot3 D D=0 := by
    calc
      dot3 D D = dot3 (p (k a)) D + dot3 (p (k b)) D - (dot3 (p a) D + dot3 (p b) D) := by
        dsimp only [D]
        simp [dot3]
        ring
      _ = 0 := by simp [test]
  have iszero : D=0 := by
    unfold dot3 at sq
    have coord {v : ℝ} (h : v^2 ≤ 0) : v=0 := by
      by_contra ne
      exact (not_le_of_gt (sq_pos_of_ne_zero ne)) h
    apply Prod.ext <;> first | apply Prod.ext | skip
    all_goals simp only [Prod.fst_zero,Prod.snd_zero]; apply coord; nlinarith [sq_nonneg D.1,sq_nonneg D.2.1,sq_nonneg D.2.2]
  exact sub_eq_zero.mp iszero

/-- Aplicado a tres esquinas consecutivas de una cara, el determinante no
se anula porque su plano facial excluye el origen. La permutación de todos
los vértices del grafo puede provenir de cualquier alineación de filas. -/
theorem Occurrence.simple_mid_stabilizer (o : Occurrence G (subdivision s.graph 1)) {t : ℝ} (positive : 0 < t)
    (u v : s.graph.edgeSet × Fin 1) {a b c : Fin s.order} (first : u.1.val=s(a,b)) (next : v.1.val=s(b,c))
    (ac : a≠c) (basis : ConvexCertificate.det (s.coords a) (s.coords b) (s.coords c) ≠ 0)
    (inject : Function.Injective (s.cloud G o.corners o.marks false t)) :
    FixesOnlyIdentity G (s.cloud G o.corners o.marks false t) (o.midVertex u) (o.midVertex v) := by
  let P := s.cloud G o.corners o.marks false t
  let m := polyhedral_marks s 1 o
  intro k fu fv diagonal gram
  have image (i : Fin s.order) : ∃ j, o.corners j=k (o.corners i) := by
    apply (m.1 _).mp
    rw [← diagonal]
    exact (m.1 _).mpr ⟨i,rfl⟩
  let e (i : Fin s.order) := (image i).choose
  have perm (i : Fin s.order) : o.corners (e i)=k (o.corners i) := (image i).choose_spec
  have inj : Function.Injective e := fun i j h => o.corners.injective (k.injective ((perm i).symm.trans ((congrArg o.corners h).trans (perm j))))
  have coords (i : Fin s.order) : P (o.corners i)=point (s.coords i) := o.cloud_corner false t i
  have preserves {w : s.graph.edgeSet × Fin 1} {i j : Fin s.order} (ends : w.1.val=s(i,j)) (fix : k (o.midVertex w)=o.midVertex w) :
      (e i=i ∨ e i=j) ∧ (e j=i ∨ e j=j) := by
    have edge : s.graph.Adj i j := (show s(i,j) ∈ s.graph.edgeSet from ends ▸ w.1.property)
    apply s.ends_of_sum edge
    have pin : P (o.midVertex w) = ((1+t)/2) • (P (o.corners i)+P (o.corners j)) := by
      rw [coords,coords]
      exact o.cloud_simple_midpoint t w ends
    have sum := fixed_sum (p := P) gram fix (show (1+t)/2 ≠ 0 by positivity) pin
    simpa only [← perm,coords] using sum
  obtain ⟨ab,ba⟩ := preserves first fu
  obtain ⟨bc,cb⟩ := preserves next fv
  have ab' : a≠b := (show s.graph.Adj a b from (show s(a,b) ∈ s.graph.edgeSet from first ▸ u.1.property)).ne
  have bc' : b≠c := (show s.graph.Adj b c from (show s(b,c) ∈ s.graph.edgeSet from next ▸ v.1.property)).ne
  have fb : e b=b := ba.resolve_left (fun h => bc.elim (fun g => ab' (h.symm.trans g)) (fun g => ac (h.symm.trans g)))
  have fa := ab.resolve_right fun h => ab' (inj (h.trans fb.symm))
  have fc := cb.resolve_left fun h => bc' (inj (fb.trans h.symm))
  have fixed (i : Fin s.order) (hi : i ∈ ({a,b,c} : Finset _)) : k (o.corners i)=o.corners i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> rw [← perm] <;> simp [fa,fb,fc]
  intro z
  apply inject
  apply s.frame_separates basis
  intro i hi
  have match' := gram z (o.corners i)
  rw [fixed i hi] at match'
  change dot3 (P z) (P (o.corners i)) = dot3 (P (k z)) (P (o.corners i)) at match'
  simpa only [coords] using match'.symm

def Occurrence.edgeMiddle (_o : Occurrence G (subdivision s.graph 1)) (a b : Fin s.order) (edge : s.graph.Adj a b) :
    s.graph.edgeSet × Fin 1 := (⟨s(a,b),edge⟩,0)

private theorem edgeMiddle_swap (o : Occurrence G (subdivision s.graph 1)) {a b} (edge : s.graph.Adj a b) :
    o.edgeMiddle a b edge = o.edgeMiddle b a edge.symm := Prod.ext (Subtype.ext (Sym2.eq_swap ..)) rfl

theorem Occurrence.simple_mid_columns (o : Occurrence G (subdivision s.graph 1)) {t : ℝ} (positive : 0 < t)
    (inject : Function.Injective (s.cloud G o.corners o.marks false t)) (a b : Fin s.order) (edge : s.graph.Adj a b) :
    ∀ w, FrameColumn G (s.cloud G o.corners o.marks false t) (o.midVertex (o.edgeMiddle a b edge)) (o.midVertex w) := by
  let P := s.cloud G o.corners o.marks false t
  let root := o.midVertex (o.edgeMiddle a b edge)
  let reached (i j : Fin s.order) (link : s.graph.Adj i j) := FrameColumn G P root (o.midVertex (o.edgeMiddle i j link))
  have reverse {i j} (h : s.graph.Adj i j) : reached i j h ↔ reached j i h.symm := by
    simp only [reached,edgeMiddle_swap o h]
  have one {i j k} (h : s.graph.Adj i j) (g : s.graph.Adj j k) (flag : s.basisFlag i j k)
      (before : reached i j h) : reached j k g := by
    have nz : P (o.midVertex (o.edgeMiddle j k g))≠0 := by
      rw [show P (o.midVertex (o.edgeMiddle j k g)) = _ from o.cloud_simple_midpoint t _ rfl]
      exact smul_ne_zero (by positivity) (s.end_sum_nonzero g)
    exact .step before (Or.inr ⟨nz,o.simple_mid_stabilizer positive _ _ rfl rfl flag.1 flag.2 inject⟩)
  have around {i j k} (h : s.graph.Adj i j) (g : s.graph.Adj j k) (before : reached i j h) : reached j k g := by
    rcases s.connect_flags j i h.symm k g with rfl|flag|⟨l,toL,fl,fr⟩
    · exact (reverse h).mp before
    · exact one h g flag before
    · exact one (show s.graph.Adj j l from toL).symm g fr ((reverse toL).mp (one h toL fl before))
  let allAt (j : Fin s.order) := ∀ k, (g : s.graph.Adj j k) → reached j k g
  have first : allAt b := fun k g => around edge g .root
  have along {j} (path : Relation.ReflTransGen s.graph.Adj b j) : allAt j := by
    induction path with
    | refl => exact first
    | @tail x y _ h ih => exact fun k g => around h g (ih y h)
  intro w
  obtain ⟨i,j,pair⟩ : ∃ i j, w.1.val=s(i,j) := Sym2.inductionOn w.1.val fun i j => ⟨i,j,rfl⟩
  have adj : s.graph.Adj i j := (show s(i,j) ∈ s.graph.edgeSet from pair ▸ w.1.property)
  have same : w=o.edgeMiddle i j adj := Prod.ext (Subtype.ext pair) (Subsingleton.elim ..)
  exact same ▸ along ((s.graph.reachable_iff_reflTransGen _ _).mp (s.preconnected b i)) j adj

/-- Desde cualquier intermedio se transportan todas las columnas del
esqueleto de una subdivisión simple. Los vértices adicionales pueden ser
arbitrarios mientras el dibujo sea inyectivo y ninguno ocupe el origen. -/
theorem Occurrence.simple_skeleton_columns (o : Occurrence G (subdivision s.graph 1)) {t : ℝ} (positive : 0 < t)
    (inject : Function.Injective (s.cloud G o.corners o.marks false t)) (nz : ∀ x, s.cloud G o.corners o.marks false t x ≠ 0)
    (a b : Fin s.order) (edge : s.graph.Adj a b) {z : V} (pin : z ∈ markedSet G o.marks.skeleton) :
    FrameColumn G (s.cloud G o.corners o.marks false t) (o.midVertex (o.edgeMiddle a b edge)) z := by
  classical
  let m := polyhedral_marks s 1 o
  let P := s.cloud G o.corners o.marks false t
  let root := o.midVertex (o.edgeMiddle a b edge)
  have mids := o.simple_mid_columns positive inject a b edge
  rcases (show o.marks.corner _ ∨ o.marks.middle _ from pin) with iscorner|ismid
  · obtain ⟨i,rfl⟩ := (m.1 _).mp iscorner
    let B := Set.range o.corners
    let e : Fin s.order ≃ B := Equiv.ofInjective o.corners o.corners.injective
    let K := s.graph.comap e.symm
    let f : s.graph →g K := ⟨e,fun {x y} h => by change s.graph.Adj (e.symm (e x)) (e.symm (e y)); simpa using h⟩
    have connected : K.Preconnected := by
      intro u v
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      exact (s.preconnected x y).map f
    let middle (u v : B) (g : K.Adj u v) := o.midVertex (o.edgeMiddle (e.symm u) (e.symm v) g)
    let visible (r : StableColor) := ∃ x y : V, profile G x y=r ∧ 0 < PolyhedralPins.incidence G o.marks y x
    have color (x y : V) : visible (profile G x y) ↔ 0 < PolyhedralPins.incidence G o.marks y x := by
      refine ⟨fun ⟨u,v,h,hit⟩ => ?_,fun hit => ⟨x,y,rfl,hit⟩⟩
      exact PolyhedralPins.incidence_agrees G G o.marks (profile_reverse h) ▸ hit
    apply FrameColumn.corners B K connected visible middle (fun u v g => mids _) _ _ (e i)
    · intro u v g x
      rw [color]
      change 0 < PolyhedralPins.incidence G o.marks (o.midVertex (o.edgeMiddle (e.symm u) (e.symm v) g)) x ↔ _
      rw [o.incidence_ends m _ rfl]
      have eu : o.corners (e.symm u)=u.val := congrArg Subtype.val (e.apply_symm_apply u)
      have ev : o.corners (e.symm v)=v.val := congrArg Subtype.val (e.apply_symm_apply v)
      simp only [indicator,eu,ev]
      split_ifs with h <;> simp [h]
    · intro x
      obtain ⟨j,k,h⟩ := s.corner_dots_vary (nz x)
      exact ⟨e j,e k,by change dot3 _ (P (o.corners j)) ≠ dot3 _ (P (o.corners k)); simpa only [P,o.cloud_corner] using h⟩
  · obtain ⟨w,rfl⟩ := (m.2.1 _).mp ismid
    exact mids w

/-- Último paso de la sección 7 para una subdivisión simple. En un arco
que queda fuera de los rayos del esqueleto, ambos extremos se encuentran
en la normal de la misma cara. -/
theorem Occurrence.simple_patch_transport (o : Occurrence G (subdivision s.graph 1)) {t : ℝ}
    (positive : 0 < t) (inject : Function.Injective (s.cloud G o.corners o.marks false t))
    (nz : ∀ x, s.cloud G o.corners o.marks false t x ≠ 0)
    (rays : PinRayArcCover G (markedSet G o.marks.skeleton) (s.cloud G o.corners o.marks false t)) :
    PatchTransport G 1 (s.cloud G o.corners o.marks false t) := by
  have hasEdge : ∃ b, s.graph.Adj 0 b := by
    change (s.neighbors 0).Nonempty
    cases s <;> decide
  obtain ⟨b,edge⟩ := hasEdge
  exact transport_of_pin_columns (G := G) le_rfl nz _ (fun _ pin => o.simple_skeleton_columns positive inject nz 0 b edge pin) rays

end PlanarWL.Article
