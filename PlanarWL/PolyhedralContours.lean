import PlanarWL.SubdivisionDisks
import PlanarWL.DoublePositions
import PlanarWL.PolyhedralContactFaces

/-! Convexidad de los contornos perturbados en la sección 6.2. En el
plano de la cara se toma como origen su centro. El desplazamiento radial
es de primer orden y el promedio de los contactos solo interviene a
segundo orden. -/

namespace PlanarWL.Article

open Filter Core Tutte PolyhedralPins
open scoped Topology Classical

abbrev FacePlane := ℝ × ℝ

/-- Cada arista del contorno original se expone estrictamente y el origen
queda en su semiplano interior. -/
def CenteredConvexRim {n : ℕ} (p : ZMod n → FacePlane) : Prop :=
  ∀ i, ∃ L : FacePlane →ₗ[ℝ] ℝ, L (p i)=L (p (i+1)) ∧ 0<L (p i) ∧
    ∀ j, j≠i → j≠i+1 → L (p j)<L (p i)

noncomputable def perturbedContour {n : ℕ} (p q : ZMod n → FacePlane) (t : ℝ) (v : Bool × ZMod n) : FacePlane :=
  if v.1 then ((1+t)/2) • (p v.2 + p (v.2+1)) + t^2 • q v.2 else p v.2

private theorem distinguish (a b : FacePlane) (different : a≠b) :
    ∃ S : FacePlane →ₗ[ℝ] ℝ, S b<S a := by
  let X : FacePlane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let Y : FacePlane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  rcases lt_trichotomy b.1 a.1 with less|eq|more
  · exact ⟨X,less⟩
  · have ne : b.2≠a.2 := fun h => different (Prod.ext eq.symm h.symm)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨Y,h⟩
    · exact ⟨-Y,neg_lt_neg h⟩
  · exact ⟨-X,neg_lt_neg more⟩

/-- Cada medio perturbado y cada uno de sus extremos determinan una
recta soporte estricta del nuevo contorno. El término cuadrático se puede
elegir independientemente en cada arista. -/
theorem perturbedContour_strict {n : ℕ} [NeZero n] (size : 3≤n) (p q : ZMod n → FacePlane)
    (inj : Function.Injective p) (rim : CenteredConvexRim p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : ZMod n) (last : Bool), ∃ L : FacePlane →ₗ[ℝ] ℝ,
      L (perturbedContour p q t (false,ringEndpoint i last))=L (perturbedContour p q t (true,i)) ∧
      ∀ u, u≠(false,ringEndpoint i last) → u≠(true,i) → L (perturbedContour p q t u)<L (perturbedContour p q t (true,i)) := by
  letI : Fact (1<n) := ⟨by omega⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro last
  obtain ⟨L,ends,positive,strict⟩ := rim i
  let j := ringEndpoint i last
  let k := ringEndpoint i (!last)
  let E := L (p i)
  have index : i≠i+1 := fun h => (one_ne_zero : (1:ZMod n)≠0) (add_eq_left.mp h.symm)
  have jk : j≠k := by cases last <;> simp [j,k,ringEndpoint,index,index.symm]
  have levJ : L (p j)=E := by cases last <;> simp [j,ringEndpoint,E,ends]
  have levK : L (p k)=E := by cases last <;> simp [k,ringEndpoint,E,ends]
  obtain ⟨S,sep⟩ := distinguish (p j) (p k) (inj.ne jk)
  let P := perturbedContour p q
  let mid := fun t => P t (true,i)
  let D := fun t => S (p j)-S (mid t)
  let H := fun t => L (mid t)-E
  let A (t : ℝ) := D t • L + H t • S
  have formula (t : ℝ) : H t=t*(E+t*L (q i)) := by
    simp [H,mid,P,perturbedContour,E,map_add,map_smul,smul_eq_mul,ends]; ring
  have d0 : 0<D 0 := by
    have avg : S (mid 0)=(S (p j)+S (p k))/2 := by
      cases last <;> simp [mid,P,perturbedContour,j,k,ringEndpoint,smul_eq_mul] <;> ring
    change 0<S (p j)-S (mid 0)
    rw [avg]; linarith
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<H t := by
    have cont : ContinuousAt (fun t : ℝ => E+t*L (q i)) 0 := by fun_prop
    have event : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<E+t*L (q i) :=
      (continuousAt_const.eventually_lt cont (by simpa using positive : (0:ℝ)<E+0*L (q i))).filter_mono nhdsWithin_le_nhds
    filter_upwards [event,self_mem_nhdsWithin] with t h ht
    rw [formula]; exact mul_pos ht h
  have level (t) : A t (mid t)=A t (p j) := by
    simp only [A,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,D,H,levJ]; ring
  have all (r) : L (p r) ≤ E := by
    by_cases one : r=i
    · exact one ▸ le_rfl
    by_cases two : r=i+1
    · exact two ▸ ends.ge
    exact (strict r one two).le
  have initial (u : Bool × ZMod n) (offJ : u≠(false,j)) (offK : u≠(false,k)) (offI : u≠(true,i)) :
      L (P 0 u)<E := by
    obtain ⟨b,r⟩ := u
    cases b
    · have a : r≠i := by intro eq; subst r; cases last <;> first | exact offJ rfl | exact offK rfl
      have b : r≠i+1 := by intro eq; subst r; cases last <;> first | exact offJ rfl | exact offK rfl
      exact strict r a b
    · have diff : r≠i := fun h => offI (Prod.ext rfl h)
      have one : (r≠i ∧ r≠i+1) ∨ (r+1≠i ∧ r+1≠i+1) := by
        by_cases h : r=i+1
        · right
          refine ⟨?_,fun eq => diff (add_right_cancel eq)⟩
          intro eq
          have back : i+1+1=i := h ▸ eq
          have bad : (2:ZMod n)=0 := add_left_cancel (a:=i) (by rw [show i+2=i+1+1 by ring,back,add_zero])
          have val := ZMod.val_natCast_of_lt (show 2<n from size)
          change ((2:ℕ):ZMod n).val=2 at val
          rw [show ((2:ℕ):ZMod n)=0 from bad,ZMod.val_zero] at val
          omega
        · exact Or.inl ⟨diff,h⟩
      simp only [P,perturbedContour,if_true,zero_add,add_zero,zero_pow (by decide : 2≠0),zero_smul,map_smul,map_add,smul_eq_mul]
      rcases one with h|h
      · linarith [strict r h.1 h.2,all (r+1)]
      · linarith [all r,strict (r+1) h.1 h.2]
  have continuousP (u : Bool × ZMod n) : Continuous (fun t => P t u) := by
    unfold P perturbedContour; split <;> fun_prop
  have contD : Continuous D := continuous_const.sub (S.continuous_of_finiteDimensional.comp (continuousP (true,i)))
  have contH : Continuous H := (L.continuous_of_finiteDimensional.comp (continuousP (true,i))).sub continuous_const
  have stable (u : Bool × ZMod n) (h : L (P 0 u)<E) : ∀ᶠ t in 𝓝[>] (0:ℝ), A t (P t u)<A t (p j) := by
    have lhs : Continuous (fun t => A t (P t u)) :=
      (contD.mul (L.continuous_of_finiteDimensional.comp (continuousP u))).add (contH.mul (S.continuous_of_finiteDimensional.comp (continuousP u)))
    have rhs : Continuous (fun t => A t (p j)) := (contD.mul continuous_const).add (contH.mul continuous_const)
    apply (lhs.continuousAt.eventually_lt rhs.continuousAt _).filter_mono nhdsWithin_le_nhds
    simp only [A,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,formula,zero_mul,add_zero,levJ]
    exact mul_lt_mul_of_pos_left h d0
  have each (u : Bool × ZMod n) : ∀ᶠ t in 𝓝[>] (0:ℝ), u≠(false,j) → u≠(true,i) → A t (P t u)<A t (p j) := by
    by_cases one : u=(false,j)
    · exact Eventually.of_forall (fun _ h => (h one).elim)
    by_cases two : u=(true,i)
    · exact Eventually.of_forall (fun _ _ h => (h two).elim)
    by_cases other : u=(false,k)
    · subst u
      filter_upwards [pos] with t hp
      intro _ _
      change D t*L (p k)+H t*S (p k)<D t*L (p j)+H t*S (p j)
      rw [levK,levJ]; exact add_lt_add_left (mul_lt_mul_of_pos_left sep hp) _
    exact (stable u (initial u one other two)).mono (fun _ less _ _ => less)
  filter_upwards [eventually_all.mpr each] with t bound
  exact ⟨A t,(level t).symm,fun u x y => (bound u x y).trans_eq (level t).symm⟩

private theorem strict_slots {n : ℕ} [NeZero n] (size : 3≤n) (p q : ZMod n → FacePlane)
    (inj : Function.Injective p) (rim : CenteredConvexRim p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), StrictConvexRim (perturbedContour p q t ∘ ringFaceSlots n) := by
  filter_upwards [perturbedContour_strict size p q inj rim] with t strict
  intro j
  obtain ⟨i,last,h|h⟩ := ringFaceSlots_step (by omega : 2≤n) j
  all_goals obtain ⟨L,eq,less⟩ := strict i last
  · simp only [Function.comp_apply,h.1,h.2]
    exact ⟨L,eq,fun k one two => (less _ (h.1 ▸ (ringFaceSlots n).injective.ne one)
      (h.2 ▸ (ringFaceSlots n).injective.ne two)).trans_eq eq.symm⟩
  · simp only [Function.comp_apply,h.1,h.2]
    exact ⟨L,eq.symm,fun k one two => less _ (h.1 ▸ (ringFaceSlots n).injective.ne two)
      (h.2 ▸ (ringFaceSlots n).injective.ne one)⟩

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}
local notation "K" => subdivision s.graph k
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin k)

private theorem projected_middle (o : Occurrence G K) (f : SubdivisionBoundary K) (R : Lens.Vec →ₗ[ℝ] FacePlane) :
    let c := fun i => R (s.vertexMatrix (f.corner i))
    ∃ δ : ZMod f.length → FacePlane, ∀ t i, R (coordinateMatrix
      (s.cloud G o.corners o.marks (decide (k=2)) t) (o.midVertex (f.middle i))) =
      perturbedContour c δ t (true,i) := by
  intro c
  by_cases d : k=2
  · subst k
    let X := coordinateMatrix (s.cornerPoint o.corners)
    have coord (j) : X (o.corners j)=s.vertexMatrix j := by
      funext l; fin_cases l <;> simp [X,coordinateMatrix,Solid.vertexMatrix,s.cornerPoint_at]
    let m (i) := Lens.middle (s.vertexMatrix (f.corner i)) (s.vertexMatrix (f.corner (i+1)))
    refine ⟨fun i => R (o.contactAverage (f.middle i)-m i),?_⟩
    intro t i
    have mid := o.cloud_double_pin (f.middle i) (subdivision_boundary_ends f i) t
    change _=Lens.pin (Lens.middle (X (o.corners (f.corner i))) (X (o.corners (f.corner (i+1))))) _ _ at mid
    rw [coord,coord] at mid
    change R (coordinateMatrix (s.cloud G o.corners o.marks true t) _) = _
    rw [mid]
    simp only [Lens.pin,Lens.middle,perturbedContour,if_true,m,c,map_add,map_smul,smul_smul]
    rw [div_eq_mul_inv]
  · refine ⟨fun _ => 0,?_⟩
    intro t i
    have mid := o.cloud_incidence_midpoint t (f.middle i) (subdivision_boundary_ends f i)
    let edge := fun j => s.vertexMatrix (f.corner j)
    have vec : coordinateMatrix (s.cloud G o.corners o.marks false t) (o.midVertex (f.middle i)) =
        ((1+t)/2) • (edge i+edge (i+1)) := by
      funext l; fin_cases l <;> simp [coordinateMatrix,mid,edge,Solid.vertexMatrix,point]
    simp only [d,decide_false,vec,map_smul,map_add,perturbedContour,if_true,smul_zero,add_zero,c,edge]

/-- Tutte en el disco efectivo de una cara original. Basta certificar el
contorno de las esquinas proyectadas en el parámetro cero. La conclusión
incluye todos los vértices interiores y todos los intermedios de la cara. -/
theorem subdivided_face_injective (o : Occurrence G K) {p : V → FacePlane} (draw : Drawing G.graph p)
    (three : ThreeConnected G.graph) (jordan : PolygonJordan) (fary : FaryWithChosenFace) (tutte : ConvexBarycentricEmbedding)
    {m : ℕ} (map : SubdivisionFaceMap K (p ∘ o.vertex) m) (i : Fin m) (size : 3≤(map.face i).length)
    (R : Lens.Vec →ₗ[ℝ] FacePlane) (inj : Function.Injective (fun j => R (s.vertexMatrix ((map.face i).corner j))))
    (convex : CenteredConvexRim (fun j => R (s.vertexMatrix ((map.face i).corner j)))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Set.InjOn (s.cloud G o.corners o.marks (decide (k=2)) t)
      {x | x ∈ Set.range ((map.face i).rim.trans o.vertex) ∨ p x ∈ map.region i} := by
  let F := markedSet G o.marks.skeleton
  let f := map.face i
  let c := fun j => R (s.vertexMatrix (f.corner j))
  have sub : DrawnSkeleton G.graph K p o.vertex := ⟨draw,fun h => (o.iso.map_rel_iff.mpr h).1⟩
  obtain ⟨disk,slots,pins,step,vertices⟩ := map.disk sub jordan fary F (o.subdivision_support (polyhedral_marks s k o)) i
  obtain ⟨δ,middle⟩ := projected_middle o f R
  filter_upwards [strict_slots size c δ inj convex] with t strict
  let cloud := s.cloud G o.corners o.marks (decide (k=2)) t
  let raw := coefficients G o.marks (decide (k=2)) t * coordinateMatrix (s.cornerPoint o.corners)
  let plane (u : V) := R (raw u)
  have corner (j) : coordinateMatrix cloud (o.corners j)=s.vertexMatrix j := by
    funext l; fin_cases l <;> simp [cloud,coordinateMatrix,Solid.vertexMatrix,o.cloud_corner,point]
  have boundary (j) : plane (disk.pin (slots j))=perturbedContour c δ t (ringFaceSlots _ j) := by
    have on : o.vertex (f.rim j) ∈ F := by
      change o.vertex _ ∈ markedSet G o.marks.skeleton
      rw [o.subdivision_support (polyhedral_marks s k o)]
      exact ⟨_,rfl⟩
    have atPin : raw (o.vertex (f.rim j))=coordinateMatrix cloud (o.vertex (f.rim j)) :=
      funext (fun l => (cloud_at_pin o _ t on l).symm)
    change R (raw (disk.pin (slots j)).val)=_
    rw [pins,atPin]
    obtain ⟨⟨b,u⟩,rfl⟩ := (ringFaceSlots f.length).symm.surjective j
    rw [Equiv.apply_symm_apply]
    cases b
    · rw [f.rim_corner]
      exact congrArg R (corner (f.corner u))
    · rw [f.rim_middle]
      exact middle t u
  have rim : StrictConvexRim (fun j => plane (disk.pin j)) := by
    intro j
    obtain ⟨u,rfl⟩ := slots.surjective j
    obtain ⟨L,eq,less⟩ := strict u
    dsimp only
    rw [←step,boundary,boundary]
    refine ⟨L,eq,?_⟩
    intro l ne other
    obtain ⟨v,rfl⟩ := slots.surjective l
    rw [boundary]
    exact less v (fun h => ne (congrArg slots h)) (fun h => other (congrArg slots h))
  have drawing := disk.drawing tutte three plane rim
  have placement (u : V) : R (coordinateMatrix cloud u)=harmonicPlacement G F plane u := by
    rw [cloud_as_harmonic]
    simp [harmonicPlacement,plane,raw,F]
  intro x hx y hy equal
  have aligned : R (coordinateMatrix cloud x)=R (coordinateMatrix cloud y) :=
    congrArg R (congrArg (fun v : Point3 => ![v.1,v.2.1,v.2.2]) equal)
  rw [placement,placement] at aligned
  exact congrArg Subtype.val (drawing.1 (a₁:=⟨x,(vertices x).mpr hx⟩) (a₂:=⟨y,(vertices y).mpr hy⟩) aligned)

end PlanarWL.Article
