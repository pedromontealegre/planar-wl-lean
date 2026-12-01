import PlanarWL.FaryWoodRealization
import PlanarWL.PolygonJordan

/-! El subgrafo original dentro de un disco triangular. La suma de los
bordes de las caras del disco debe ser el ciclo prescrito, con cualquiera
de sus dos orientaciones. Las incidencias y los coeficientes son datos
finitos, independientes de las coordenadas del dibujo. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set Filter PolygonSeparation
open scoped Topology Classical
noncomputable section
variable {V W : Type*} {H : SimpleGraph W} {n : ℕ} [NeZero n]

def corner (t : Triple W) (x : W) : Prop := x=t.1 ∨ x=t.2.1 ∨ x=t.2.2

/-- Coeficiente de un lado dirigido en una cadena de dimensión uno. -/
def sideCoeff (i j x y : W) : ℤ :=
  (if x=i ∧ y=j then 1 else 0) - (if x=j ∧ y=i then 1 else 0)

structure DiskFaces (T : TriangleFaces H) (J : SimpleGraph V) (inc : V ↪ W) (c : ZMod n ↪ V) (r s : W) where
  tiles : Finset (Triple W)
  face : ∀ t ∈ tiles, T.Face t.1 t.2.1 t.2.2
  inner : ∀ t ∈ tiles, ¬OuterDart r s t.1 t.2.1 t.2.2
  vertices : ∀ i, ∃ t ∈ tiles, corner t (inc i)
  edges : ∀ i j, J.Adj i j → ∃ t ∈ tiles, corner t (inc i) ∧ corner t (inc j)
  multiplicity : ℤ
  nonzero : multiplicity ≠ 0
  boundary : ∀ x y, ∑ t ∈ tiles, perimeter (fun i j => sideCoeff i j x y) t =
    multiplicity * ∑ i, sideCoeff (inc (c i)) (inc (c (i+1))) x y

theorem pair_finset [Fintype W] {I : Type*} (f : W → W → ℤ) (S : Finset I) (g : I → W → W → ℤ) :
    (∑ x, ∑ y, (∑ i ∈ S, g i x y)*f x y) = ∑ i ∈ S, ∑ x, ∑ y, g i x y*f x y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp only [Finset.sum_insert h,add_mul,Finset.sum_add_distrib,ih]

private theorem pair_boundary [Fintype W] {T : TriangleFaces H} {J : SimpleGraph V} {inc : V ↪ W}
    {c : ZMod n ↪ V} {r s : W} (D : DiskFaces T J inc c r s) (f : W → W → ℤ)
    (skew : ∀ i j, f i j = -f j i) :
    ∑ t ∈ D.tiles, perimeter f t = D.multiplicity * ∑ i, f (inc (c i)) (inc (c (i+1))) := by
  classical
  let pair (v : W → W → ℤ) := ∑ x, ∑ y, v x y * f x y
  have side (i j : W) : pair (sideCoeff i j) = 2*f i j := by
    simp only [pair,sideCoeff,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,ite_and]
    simp only [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const_zero]
    rw [skew j i]; ring
  have add (u v : W → W → ℤ) : pair (fun x y => u x y + v x y) = pair u+pair v := by
    simp only [pair,add_mul,Finset.sum_add_distrib]
  have scale (k : ℤ) (v : W → W → ℤ) : pair (fun x y => k*v x y) = k*pair v := by
    simp only [pair,mul_assoc,Finset.mul_sum]
  have triangle (t : Triple W) : pair (fun x y => perimeter (fun i j => sideCoeff i j x y) t)=2*perimeter f t := by
    dsimp only [perimeter]; rw [add,add,side,side,side]; ring
  have eq := congrArg pair (funext (fun x => funext (D.boundary x)))
  change pair (fun x y => ∑ t ∈ D.tiles, _) = pair (fun x y => _*∑ i, _) at eq
  let h (t : Triple W) (x y : W) := perimeter (fun i j => sideCoeff i j x y) t
  let g (i : ZMod n) := sideCoeff (inc (c i)) (inc (c (i+1)))
  have ts : pair (fun x y => ∑ t ∈ D.tiles, h t x y)=∑ t ∈ D.tiles, pair (h t) := pair_finset f D.tiles h
  have rs : pair (fun x y => ∑ i, g i x y)=∑ i, pair (g i) := pair_finset f Finset.univ g
  rw [ts,scale,rs] at eq
  dsimp only [h,g] at eq
  simp only [triangle,side,←Finset.mul_sum] at eq
  linarith only [eq]

/-- Los tres semiplanos cerrados del triángulo orientado. -/
def closedTile (a b c : Plane) : Set Plane :=
  {z | 0≤orient a b z ∧ 0≤orient b c z ∧ 0≤orient c a z}

theorem tile_convex (a b c : Plane) : Convex ℝ (closedTile a b c) := by
  intro u hu v hv s t hs ht sum
  exact ⟨(orient_mix a b u v sum) ▸ add_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hv.1),
    (orient_mix b c u v sum) ▸ add_nonneg (mul_nonneg hs hu.2.1) (mul_nonneg ht hv.2.1),
    (orient_mix c a u v sum) ▸ add_nonneg (mul_nonneg hs hu.2.2) (mul_nonneg ht hv.2.2)⟩

theorem corners_inside {a b c : Plane} (pos : 0 < orient a b c) :
    a ∈ closedTile a b c ∧ b ∈ closedTile a b c ∧ c ∈ closedTile a b c := by
  have zero (u v : Plane) : orient u v u=0 := by simp [orient]
  have last (u v : Plane) : orient u v v=0 := by unfold orient; ring
  exact ⟨⟨(zero ..).ge,(orient_cycle ..) ▸ pos.le,(last ..).ge⟩,
    ⟨(last ..).ge,(zero ..).ge,(orient_cycle ..) ▸ (orient_cycle ..) ▸ pos.le⟩,
    ⟨pos.le,(last ..).ge,(zero ..).ge⟩⟩

theorem tile_in_closure {a b c : Plane} (pos : 0 < orient a b c) :
    closedTile a b c ⊆ closure {z | Inside a b c z} := by
  let m := (1/3 : ℝ) • a + (1/3 : ℝ) • b + (1/3 : ℝ) • c
  have center : Inside a b c m := by
    have value (u v w : Plane) : orient u v ((1/3:ℝ) • u + (1/3:ℝ) • v + (1/3:ℝ) • w)=orient u v w/3 := by
      unfold orient; dsimp; ring
    have rotate : m=(1/3:ℝ) • b+(1/3:ℝ) • c+(1/3:ℝ) • a := by dsimp [m]; abel
    have rotate' : m=(1/3:ℝ) • c+(1/3:ℝ) • a+(1/3:ℝ) • b := by dsimp [m]; abel
    exact ⟨(value ..) ▸ by positivity, rotate ▸ (value ..) ▸ div_pos ((orient_cycle ..) ▸ pos) (by norm_num),
      rotate' ▸ (value ..) ▸ div_pos ((orient_cycle ..) ▸ (orient_cycle ..) ▸ pos) (by norm_num)⟩
  intro z hz
  let path (t : ℝ) := (1-t) • z + t • m
  have ct : Continuous path := by dsimp [path]; fun_prop
  have start : path 0=z := by simp [path]
  apply mem_closure_of_tendsto (start ▸ ct.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht small
  have mix (u v : Plane) (orig : 0≤orient u v z) (term : 0<orient u v m) : 0<orient u v (path t) := by
    rw [show path t=(1-t) • z+t • m from rfl,orient_mix _ _ _ _ (by ring)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (le_of_lt small)) orig) (mul_pos ht term)
  exact ⟨mix _ _ hz.1 center.1,mix _ _ hz.2.1 center.2.1,mix _ _ hz.2.2 center.2.2⟩

def flip (a : Plane) : Plane := (a.2,a.1)

theorem index_cross {a b z : Plane} (ab : a.2≠b.2) (az : a.2≠z.2) (bz : b.2≠z.2) :
    sideIndex (flip a) (flip b) (flip z)=crossing z a b := by
  let y := b.2-a.2
  let h := lineHeight (flip a) (flip b) z.2
  have eq : (h-z.1)*y = orient a b z := by
    dsimp [h,y,lineHeight,flip,orient]
    field_simp [sub_ne_zero.mpr ab.symm]; ring
  have pos (hy : 0<y) : z.1<h ↔ 0<orient a b z := by rw [←eq,mul_pos_iff_of_pos_right hy,sub_pos]
  have neg (hy : y<0) : z.1<h ↔ orient a b z<0 := by
    rw [←eq,mul_neg_iff]; simp [hy,not_lt_of_gt hy,sub_pos]
  change ((if a.2≤z.2 then (1:ℤ) else 0)-(if b.2≤z.2 then 1 else 0))*(if z.1<h then 1 else 0) = _
  rcases lt_or_gt_of_ne az with al|ar <;> rcases lt_or_gt_of_ne bz with bl|br
  · simp [crossing,crossRay,al.le,bl.le,not_lt.mpr al.le,not_lt.mpr bl.le,sub_pos,sub_neg]
  · have ph := pos (sub_pos.mpr (al.trans br))
    simp [crossing,crossRay,al.le,not_le.mpr br,al,br,sub_pos,sub_neg,ph,not_lt_of_gt br]
  · have nh := neg (sub_neg.mpr (bl.trans ar))
    simp [crossing,crossRay,not_le.mpr ar,bl.le,ar,bl,sub_pos,sub_neg,nh,not_lt_of_gt ar]
  · simp [crossing,crossRay,not_le.mpr ar,not_le.mpr br,not_lt_of_gt ar,not_lt_of_gt br,sub_pos,sub_neg]

/-- Una cizalla que conserva el área orientada separa las ordenadas
de todos los vértices de una configuración finita inyectiva. -/
theorem regular_shear [Finite W] {p : W → Plane} (inj : Function.Injective p) :
    ∃ e : Plane ≃L[ℝ] Plane, (∀ a b c, orient (e a) (e b) (e c)=orient a b c) ∧
      Function.Injective (fun i => (e (p i)).2) := by
  let bad (t : W×W) := ((p t.2).2-(p t.1).2)/((p t.1).1-(p t.2).1)
  obtain ⟨k,avoid⟩ := (finite_range bad).exists_not_mem
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ) (k • ContinuousLinearMap.id ℝ ℝ)
  refine ⟨e,?_,?_⟩
  · intro a b c
    change orient (a.1,a.2+k*a.1) (b.1,b.2+k*b.1) (c.1,c.2+k*c.1)=orient a b c
    unfold orient; dsimp; ring
  · intro i j eq
    change (p i).2+k*(p i).1=(p j).2+k*(p j).1 at eq
    by_cases h : (p i).1=(p j).1
    · exact inj (Prod.ext h (by rw [h] at eq; linarith))
    · exact False.elim (avoid ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)

private theorem regular_placement [Fintype W] (T : TriangleFaces H) (links : T.ConnectedLinks) (sp : T.Spherical)
    (conn : H.Preconnected) {a b : W} (ab : H.Adj a b) :
    ∃ q : W → Plane, Drawing H q ∧ T.Oriented a b q ∧ Function.Injective (fun i => (q i).2) := by
  obtain ⟨p,d,_,oriented,_⟩ := T.exists_drawing links sp conn ab
  obtain ⟨e,area,ys⟩ := regular_shear d.1
  exact ⟨e ∘ p,draw_affine d e.toLinearEquiv.toAffineEquiv,
    fun i j k f => area (p i) (p j) (p k) ▸ oriented i j k f,ys⟩

theorem polygon_exterior {u : ZMod n → Plane} (size : 3≤n) (draw : Drawing (polygonGraph n) u)
    (reg : ∀ i, (u i).1≠(u (i+1)).1) :
    ∃ z ∉ boundaryTrace u id, let R := connectedComponentIn (boundaryTrace u id)ᶜ z
      ¬Bornology.IsBounded R ∧ frontier R=boundaryTrace u id ∧ ∀ x∈R, crossingIndex u x=0 := by
  classical
  obtain ⟨k,low⟩ := (finite_range (fun i => (u i).1)).bddBelow
  let L : Set Plane := {x | x.1<k}
  let z : Plane := (k-1,0)
  let F := boundaryTrace u id
  let R := connectedComponentIn Fᶜ z
  have start : z∈L := by change k-1<k; linarith
  have off : L⊆Fᶜ := by
    intro x hx on
    obtain ⟨i,s,t,hs,ht,sum,rfl⟩ := PolygonSeparation.mem_trace.mp on
    have a := low (mem_range_self i)
    have b := low (mem_range_self (i+1))
    change s*(u i).1+t*(u (i+1)).1 < k at hx
    change k≤(u i).1 at a
    change k≤(u (i+1)).1 at b
    nlinarith only [hx,mul_nonneg hs (sub_nonneg.mpr a),mul_nonneg ht (sub_nonneg.mpr b),congrArg (fun t : ℝ => t*k) sum]
  have convex : Convex ℝ L := convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear k
  have inR := convex.isPreconnected.subset_connectedComponentIn start off
  have unbd : ¬Bornology.IsBounded R := by
    intro h
    obtain ⟨r,bound⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp (h.subset inR)
    have hy := bound (show (k-1,max r 0+1)∈L from start)
    change max (dist (k-1) 0) (dist (max r 0+1) 0) ≤ r at hy
    have far := (max_le_iff.mp hy).2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith [le_max_right r 0])] at far
    linarith [le_max_left r 0]
  obtain ⟨a,_,b,_,_,fa,fb,cover⟩ := polygonJordan_two_components size u draw
  have same : frontier R=F := by
    have mem : z ∈ connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := cover.symm ▸ off start
    rcases mem with h|h
    · exact (congrArg frontier (connectedComponentIn_eq h)).symm.trans fa
    · exact (congrArg frontier (connectedComponentIn_eq h)).symm.trans fb
  refine ⟨z,off start,unbd,same,?_⟩
  intro x hx
  have zero : crossingIndex u z=0 := crossingIndex_zero_left (fun i => lt_of_lt_of_le start (low (mem_range_self i)))
  rw [←zero]
  apply (isPreconnected_connectedComponentIn (F:=Fᶜ) (x:=z)).induction₂ (fun a b => crossingIndex u a=crossingIndex u b) _
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx (mem_connectedComponentIn (off start))
  intro y hy
  exact mem_nhdsWithin_of_mem_nhds ((index_locally_constant reg (connectedComponentIn_subset _ _ hy)).mono
    (fun _ h => h.symm))

/-- Retirar las caras y aristas auxiliares deja exactamente el ciclo dado
como frontera de la componente no acotada. Basta la incidencia de sus
lados en la cadena de triángulos del disco. -/
theorem outerCycle_of_disk [Fintype W] (T : TriangleFaces H) (links : T.ConnectedLinks) (sp : T.Spherical)
    (conn : H.Preconnected) {r s : W} (root : H.Adj r s) {J : SimpleGraph V}
    {inc : V ↪ W} {c : ZMod n ↪ V} (size : 3≤n) (rim : ∀ i, J.Adj (c i) (c (i+1)))
    (D : DiskFaces T J inc c r s) : OuterCycle J c := by
  classical
  obtain ⟨q,draw,marked,ys⟩ := regular_placement T links sp conn root
  let p : V → Plane := flip ∘ q ∘ inc
  let u := p ∘ c
  have sub {i j : V} (ij : J.Adj i j) : H.Adj (inc i) (inc j) := by
    obtain ⟨t,mem,first,last⟩ := D.edges i j ij
    have f := D.face _ mem
    have ab := T.side f
    have bc := T.side (T.cycle f)
    have ca := T.side (T.cycle (T.cycle f))
    have neq := inc.injective.ne ij.ne
    rcases first with h|h|h <;> rcases last with g|g|g <;> rw [h,g] at neq ⊢ <;>
      first | exact ab | exact bc | exact ca | exact ab.symm | exact bc.symm | exact ca.symm | contradiction
  have old : Drawing J p :=
    restrict_drawing inc sub (draw_affine draw (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv)
  have polygon : Drawing (polygonGraph n) u := by
    apply restrict_drawing c _ old
    rintro i j ⟨_,h|h⟩
    · exact h ▸ rim i
    · exact h ▸ (rim j).symm
  have regular (i : ZMod n) : (u i).1≠(u (i+1)).1 := ys.ne (inc.injective.ne (rim i).ne)
  obtain ⟨z,off,unbd,front,index⟩ := polygon_exterior size polygon regular
  let F := boundaryTrace p c
  let R := connectedComponentIn Fᶜ z
  have op : IsOpen R := (PolygonSeparation.trace_closed u).isOpen_compl.connectedComponentIn
  let U := flip ⁻¹' R
  have openU : IsOpen U := op.preimage (continuous_snd.prodMk continuous_fst)
  have positive (t : Triple W) (h : t ∈ D.tiles) :=
    (marked _ _ _ (D.face t h)).2 (D.inner t h)
  have avoid {w : Plane} (region : w∈U) (gen : Generic q w) (t : Triple W) (mem : t∈D.tiles)
      (inside : contains q w t) : False := by
    let f (a b : W) := crossing w (q a) (q b)
    have sum0 : (∑ i, f (inc (c i)) (inc (c (i+1))))=0 := by
      rw [←index (flip w) region,crossingIndex_eq_sum]
      exact Finset.sum_congr rfl (fun i _ => (index_cross (regular i) (gen.1 _) (gen.1 _)).symm)
    have balance := pair_boundary D f (fun a b => crossing_swap w (q a) (q b))
    rw [sum0,mul_zero] at balance
    have value (v : Triple W) (hv : v ∈ D.tiles) : perimeter f v = if contains q w v then 1 else 0 := by
      obtain ⟨ab,bc,ca⟩ := T.distinct (D.face v hv)
      have no (h : Inside (q v.2.1) (q v.1) (q v.2.2) w) : False := by
        have opp := inside_area h
        rw [orient_swap] at opp; linarith [positive v hv]
      have count := wind_count (gen.1 v.1) (gen.1 v.2.1) (gen.1 v.2.2)
        (gen.2 _ _ ab) (gen.2 _ _ bc) (gen.2 _ _ ca)
      rw [if_neg no,sub_zero] at count; exact count
    have le := Finset.single_le_sum (s:=D.tiles) (f:=perimeter f) (fun i hi => by rw [value i hi]; split_ifs <;> decide) mem
    rw [balance,value t mem,if_pos inside] at le; omega
  have clear (t : Triple W) (mem : t∈D.tiles) : Disjoint U (closedTile (q t.1) (q t.2.1) (q t.2.2)) := by
    rw [disjoint_left]
    intro x hx inTile
    obtain ⟨y,hy,inner⟩ := mem_closure_iff.mp (tile_in_closure (positive t mem) inTile) U openU hx
    obtain ⟨w,hw,gen⟩ := exists_generic_near draw.1 ((openU.inter (inside_open _ _ _)).mem_nhds ⟨hy,inner⟩)
    exact avoid hw.1 gen t mem hw.2
  have cornerIn {t : Triple W} (mem : t∈D.tiles) {x} (v : corner t x) :
      q x ∈ closedTile (q t.1) (q t.2.1) (q t.2.2) := by
    have corners := corners_inside (positive t mem)
    rcases v with h|h|h <;> rw [h] <;> first | exact corners.1 | exact corners.2.1 | exact corners.2.2
  have emptyR : R ⊆ (drawingTrace J p)ᶜ := by
    rintro w inR (⟨i,rfl⟩|⟨i,j,ij,s,t,hs,ht,sum,rfl⟩)
    · obtain ⟨v,mem,h⟩ := D.vertices i
      exact disjoint_left.mp (clear v mem) inR (cornerIn mem h)
    · obtain ⟨v,mem,one,two⟩ := D.edges i j ij
      have tile := tile_convex (q v.1) (q v.2.1) (q v.2.2) (cornerIn mem one) (cornerIn mem two) hs ht sum
      exact disjoint_left.mp (clear v mem) inR tile
  have zR : z∈R := mem_connectedComponentIn (show z∈Fᶜ from off)
  have part : connectedComponentIn (drawingTrace J p)ᶜ z=R := by
    apply component_of_frontier op isPreconnected_connectedComponentIn emptyR _ zR
    rw [show frontier R=F from front]
    rintro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr ⟨_,_,rim i,hi⟩
  exact ⟨p,z,old,emptyR zR,part ▸ unbd,part ▸ front⟩

/-- Ampliación combinatoria que pide el primer paso de Wood. No aparecen
coordenadas de salida en estos datos finitos. -/
def HasTriangularDisk {X : Type} {n : ℕ} [NeZero n] (J : SimpleGraph X) (c : ZMod n ↪ X) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (T : TriangleFaces H) (inc : X ↪ W) (r s : W),
    T.ConnectedLinks ∧ T.Spherical ∧ H.Preconnected ∧ H.Adj r s ∧ Nonempty (DiskFaces T J inc c r s)

/-- La existencia de la triangulación relativa en el encaje de entrada
implica literalmente el resultado 2 usado por el artículo. -/
theorem faryWithChosenFace_of_augmentation
    (augment : ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3≤n →
      ∀ (J : SimpleGraph X) (c : ZMod n ↪ X), (∀ i, J.Adj (c i) (c (i+1))) →
      ∀ (p : X → Plane), Drawing J p → ∀ z ∉ drawingTrace J p,
      frontier (connectedComponentIn (drawingTrace J p)ᶜ z)=boundaryTrace p c → HasTriangularDisk J c) :
    FaryWithChosenFace := by
  intro X _ n _ size J c rim p draw z off face
  obtain ⟨W,inst,H,T,inc,r,s,lk,sp,conn,edge,⟨D⟩⟩ := augment size J c rim p draw z off face
  exact T.outerCycle_of_disk lk sp conn edge size rim D

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
