import PlanarWL.PolyhedralRowDirections
import PlanarWL.AxialTransport

/-! El grupo espacial que preserva una fila etiquetada. En ausencia de
raíz especular contiene una rotación propia no trivial alrededor de la
raíz. La regla del espejo común se aplica a ese subgrupo efectivo. -/

namespace PlanarWL.Article

open Core Module
open scoped Classical InnerProductSpace
abbrev SpatialIsometry := Euclidean3 ≃ₗᵢ[ℝ] Euclidean3

noncomputable def spatialDet : SpatialIsometry →* ℝˣ where
  toFun g := g.toLinearEquiv.det
  map_one' := LinearEquiv.det.map_one
  map_mul' g h := LinearEquiv.det.map_mul g.toLinearEquiv h.toLinearEquiv

noncomputable def spatialOrientation : SpatialIsometry →* Orientation where
  toFun g := if 0<(spatialDet g : ℝ) then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,Units.val_mul]
    have neg {u : ℝˣ} (h : ¬0<(u : ℝ)) : (u : ℝ)<0 := lt_of_le_of_ne (le_of_not_gt h) u.ne_zero
    by_cases a : 0<(spatialDet g : ℝ) <;> by_cases b : 0<(spatialDet h : ℝ)
    · simp [a,b,mul_pos a b]
    · simp [a,b,not_lt_of_gt (mul_neg_of_pos_of_neg a (neg b))]
    · simp [a,b,not_lt_of_gt (mul_neg_of_neg_of_pos (neg a) b)]
    · simp only [a,b,if_false,if_pos (mul_pos_of_neg_of_neg (neg a) (neg b))]
      decide

private theorem orientation_pos (g : SpatialIsometry) (pos : 0<(spatialDet g : ℝ)) : spatialOrientation g=1 :=
  if_pos pos

/-- Estabilizador de la dirección orientada de la raíz en el grupo
completo de las esquinas. La marca de las esquinas permite restringir
cualquier realineación a este grupo. -/
noncomputable def solidAxisGroup (s : Solid) (u : Euclidean3) : Subgroup SpatialIsometry where
  carrier := {g | g u=u ∧ g '' Set.range (spatialVertex s)=Set.range (spatialVertex s)}
  one_mem' := ⟨rfl,Set.image_id _⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨by change g (h u)=u; rw [hh.1,hg.1],?_⟩
    calc
      (g*h) '' Set.range (spatialVertex s)=g '' (h '' Set.range (spatialVertex s)) :=
        (Set.image_image (⇑g) (⇑h) (Set.range (spatialVertex s))).symm
      _ = _ := by rw [hh.2,hg.2]
  inv_mem' := by
    intro g hg
    refine ⟨g.symm_apply_eq.mpr hg.1.symm,?_⟩
    change g.symm '' Set.range (spatialVertex s)=_
    conv_lhs => rw [←hg.2]
    simp only [Set.image_image,g.symm_apply_apply,Set.image_id']

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid} {k : ℕ}

noncomputable def rowSpatialGroup (G : Graph V) (p : V → Point3) (x : V) : Subgroup SpatialIsometry where
  carrier := {g | ∃ σ : Equiv.Perm V, σ x=x ∧
    (∀ z, profile G x z=profile G x (σ z)) ∧ ∀ z, g (euclideanPoint (p z))=euclideanPoint (p (σ z))}
  one_mem' := ⟨Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨σ,sx,srow,sact⟩ ⟨τ,tx,trow,tact⟩
    refine ⟨τ.trans σ,by simp [tx,sx],fun z => (trow z).trans (srow (τ z)),fun z => ?_⟩
    change g (h _)=_; rw [tact,sact]; rfl
  inv_mem' := by
    rintro g ⟨σ,root,row,act⟩
    refine ⟨σ.symm,σ.symm_apply_eq.mpr root.symm,fun z => ?_,fun z => ?_⟩
    · simpa only [σ.apply_symm_apply] using (row (σ.symm z)).symm
    · apply g.symm_apply_eq.mpr
      simpa only [σ.apply_symm_apply] using (act (σ.symm z)).symm

/-- Una involución con eje como único subespacio fijo es la media vuelta:
fija el eje y cambia el signo de su plano perpendicular. -/
theorem involution_on_axis {g : SpatialIsometry} {u : Euclidean3} (root : g u=u) (square : g*g=1)
    (fixed : ∀ z, g z=z → z∈Submodule.span ℝ {u}) : g=(Submodule.span ℝ {u}).reflection := by
  let X := Submodule.span ℝ {u}
  have twice (z) : g (g z)=z := congrArg (fun h : SpatialIsometry => h z) square
  have on (z) (hz : z∈X) : g z=z := by
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,root]
  have across (z) (hz : z∈Xᗮ) : g z= -z := by
    have member : z+g z∈X := fixed _ (by rw [map_add,twice,add_comm])
    have perp : g z∈Xᗮ := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [←root,g.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz
    have zero : z+g z=0 := X.orthogonal_disjoint.le_bot ⟨member,Xᗮ.add_mem hz perp⟩
    exact eq_neg_of_add_eq_zero_left ((add_comm (g z) z).trans zero)
  ext z
  have whole : X⊔Xᗮ=⊤ := (Submodule.isCompl_orthogonal_of_completeSpace (K:=X)).sup_eq_top
  have all : z∈X⊔Xᗮ := whole ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp all
  rw [map_add,map_add,on a ha,across b hb,Submodule.reflection_mem_subspace_eq_self ha,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hb]

private theorem direct_of_small_fixed_space (S : Subgroup SpatialIsometry) (u : Euclidean3) (nz : u≠0)
    (fixRoot : ∀ g∈S, g u=u)
    (axis : ∀ z, (∀ g∈S, g z=z) → z∈Submodule.span ℝ {u}) :
    ∃ g∈S, spatialOrientation g=1 ∧ g≠1 := by
  let X := Submodule.span ℝ {u}
  have dim : finrank ℝ X=1 := finrank_span_singleton nz
  have dimE : finrank ℝ Euclidean3=3 := by simp
  by_contra absent
  have trivial (g) (inG : g∈S) (direct : spatialOrientation g=1) : g=1 :=
    Classical.byContradiction (fun ne => absent ⟨g,inG,direct,ne⟩)
  have any : ∃ g∈S, g≠1 := by
    by_contra none
    have all : (⊤ : Submodule ℝ Euclidean3)≤X := fun v _ => axis v (fun g hg => by
      rw [show g=1 from Classical.byContradiction (fun ne => none ⟨g,hg,ne⟩)]; rfl)
    have full := top_unique all
    rw [full,finrank_top,dimE] at dim
    contradiction
  obtain ⟨g,inG,ne⟩ := any
  have rev : spatialOrientation g≠1 := fun h => ne (trivial g inG h)
  have only (h) (inH : h∈S) : h=1 ∨ h=g := by
    by_cases orient : spatialOrientation h=1
    · exact Or.inl (trivial h inH orient)
    · have parity : ∀ a b : Orientation, a≠1 → b≠1 → a*b⁻¹=1 := by decide
      exact Or.inr (eq_of_mul_inv_eq_one (trivial _ (S.mul_mem inH (S.inv_mem inG))
        (by rw [map_mul,map_inv]; exact parity _ _ orient rev)))
  have square : g*g=1 := by
    have parity : ∀ a : Orientation, a*a=1 := by decide
    exact trivial _ (S.mul_mem inG inG) (by rw [map_mul]; exact parity _)
  have reflection : g=X.reflection := involution_on_axis (fixRoot g inG) square (fun z hz =>
    axis z (fun h hh => (only h hh).elim (fun eq => eq ▸ rfl) (fun eq => eq ▸ hz)))
  have perpdim := X.finrank_add_finrank_orthogonal
  rw [dim,dimE] at perpdim
  have det : (spatialDet g : ℝ)=1 := by
    change (g.toLinearEquiv.det : ℝ)=1
    rw [reflection,X.linearEquiv_det_reflection,show finrank ℝ Xᗮ=2 by omega]
    norm_num
  exact rev (orientation_pos _ (det ▸ zero_lt_one))

/-- Toda fila sin raíz especular admite una rotación propia no trivial
que conserva todas sus etiquetas y todas las posiciones del dibujo. -/
theorem polyhedral_row_rotates (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume)
    (double : Bool) (t : ℝ) (inject : Function.Injective (s.cloud G o.corners o.marks double t))
    (x : V) (nz : s.cloud G o.corners o.marks double t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks double t)) :
    ∃ g∈rowSpatialGroup G (s.cloud G o.corners o.marks double t) x, spatialOrientation g=1 ∧ g≠1 := by
  let P := s.cloud G o.corners o.marks double t
  have euNz : euclideanPoint (P x)≠0 := by
    intro zero
    apply nz
    exact Prod.ext (congrArg (fun z : Euclidean3 => z 0) zero)
      (Prod.ext (congrArg (fun z : Euclidean3 => z 1) zero) (congrArg (fun z : Euclidean3 => z 2) zero))
  apply direct_of_small_fixed_space _ (euclideanPoint (P x)) euNz
  · rintro g ⟨σ,root,_,action⟩
    exact (action x).trans (congrArg (fun i => euclideanPoint (P i)) root)
  · intro v fixed
    obtain ⟨hess⟩ := s.hessianData_of_izmestiev (izm s s.polytopeModel)
    have m := polyhedral_marks s k o
    apply Submodule.mem_span_singleton.mpr
    apply fixed_direction_on_root_axis x nz (s.cloud_gram o.corners o.marks double t hess o.cornerEdge m.1 (o.cornerEdge_iff m)) noMirror
    intro y z same
    obtain ⟨σ,g,root,pair,row,action,_,_⟩ := polyhedral_row_alignment o izm double t inject nz (profile_reverse same)
    have fix := fixed g ⟨σ,root,row,action⟩
    have eq := g.inner_map_map v (euclideanPoint (s.cloud G o.corners o.marks double t y))
    rw [fix,action,pair] at eq
    exact eq.symm

noncomputable def axialOrientation (s : Solid) (u : Euclidean3) : solidAxisGroup s u →* Orientation :=
  spatialOrientation.comp (solidAxisGroup s u).subtype

private theorem row_lies_in_axis_group (o : Occurrence G (subdivision s.graph k)) (double : Bool) (t : ℝ) (x : V) :
    let P := s.cloud G o.corners o.marks double t
    rowSpatialGroup G P x ≤ solidAxisGroup s (euclideanPoint (P x)) := by
  intro P g mem
  obtain ⟨σ,root,row,act⟩ := mem
  exact ⟨(act x).trans (congrArg (fun z => euclideanPoint (P z)) root),
    polyhedral_corner_image o double t σ g (fun z => profile_right_endpoint (row z)) act⟩

local instance : MulAction SpatialIsometry Euclidean3 where
  smul g v := g v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def rowRotations (G : Graph V) (s : Solid) (p : V → Point3) (x : V) :
    Subgroup (axialOrientation s (euclideanPoint (p x))).ker :=
  (rowSpatialGroup G p x).comap ((solidAxisGroup s (euclideanPoint (p x))).subtype.comp
    (axialOrientation s (euclideanPoint (p x))).ker.subtype)

theorem rowRotations_nontrivial (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume)
    (double : Bool) (t : ℝ) (inject : Function.Injective (s.cloud G o.corners o.marks double t))
    (x : V) (nz : s.cloud G o.corners o.marks double t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks double t)) :
    ∃ r∈rowRotations G s (s.cloud G o.corners o.marks double t) x, r≠1 := by
  obtain ⟨g,hg,orient,ne⟩ := polyhedral_row_rotates o izm double t inject x nz noMirror
  let P := s.cloud G o.corners o.marks double t
  let h : solidAxisGroup s (euclideanPoint (P x)) := ⟨g,row_lies_in_axis_group o double t x hg⟩
  refine ⟨⟨h,orient⟩,hg,fun eq => ne ?_⟩
  exact congrArg (fun r : (axialOrientation s (euclideanPoint (P x))).ker => r.val.val) eq

def PrimeMirror (s : Solid) (u v : Euclidean3) : Prop :=
  (Nat.card (axialOrientation s u).ker).Prime ∧
    ∃ h : solidAxisGroup s u, axialOrientation s u h≠1 ∧ h.val v=v

/-- Regla del espejo común aplicada a los colores verdaderos del grafo.
Las condiciones sobre el orden y el espejo conciernen solo a las dos
direcciones en el grupo del sólido. -/
theorem polyhedral_arc_of_common_mirror (o : Occurrence G (subdivision s.graph k)) (izm : IzmestievPolarVolume)
    (double : Bool) (t : ℝ) (inject : Function.Injective (s.cloud G o.corners o.marks double t))
    {a x y : V} (nz : s.cloud G o.corners o.marks double t x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks double t)) :
    let P := s.cloud G o.corners o.marks double t
    PrimeMirror s (euclideanPoint (P x)) (euclideanPoint (P y)) → FrameArc G P a x y := by
  intro P mirror
  obtain ⟨prime,h,rev,fixed⟩ := mirror
  apply FrameArc.stabilizer (FrameColumn.root (G:=G) (p:=P) (a:=a)) nz
  intro σ _ sx diag gram
  obtain ⟨g,act⟩ := polyhedral_isometry_of_gram o double t σ gram
  let u := euclideanPoint (P x)
  let group := solidAxisGroup s u
  let orientation := axialOrientation s u
  let element : group := ⟨g,(act x).trans (congrArg (fun i => euclideanPoint (P i)) sx),
    polyhedral_corner_image o double t σ g diag act⟩
  have injSpace : Function.Injective (euclideanPoint ∘ P) := by
    intro i j eq
    apply inject
    exact Prod.ext (congrArg (fun v : Euclidean3 => v 0) eq)
      (Prod.ext (congrArg (fun v : Euclidean3 => v 1) eq) (congrArg (fun v : Euclidean3 => v 2) eq))
  apply common_mirror_color orientation (rowRotations G s P x) prime
    (rowRotations_nontrivial o izm double t inject x nz noMirror) (euclideanPoint ∘ P) injSpace (profile G x)
    (s:=h) (h:=element) (y:=y) (z:=σ y) _ rev fixed (act y).symm
  rintro r ⟨τ,_,row,moves⟩ v
  exact ⟨τ v,(moves v).symm,(row v).symm⟩

end PlanarWL.Article
