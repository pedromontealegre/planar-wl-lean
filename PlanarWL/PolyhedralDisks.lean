import PlanarWL.PolyhedralProjector
import PlanarWL.IzmestievVolume
import PlanarWL.PolyhedralPins
import PlanarWL.CoreIdentification
import PlanarWL.AxialTransport

/-! Composición de las secciones 6 y 7 sobre un mismo dibujo. Las esquinas
ocupan sus posiciones euclídeas exactas y los demás puntos resultan de
multiplicar sus coordenadas por las matrices T y W de la sección 6.2. -/

namespace PlanarWL.Core

open Matrix
open scoped Classical
variable {V : Type*} [Fintype V] {G : Graph V}

noncomputable def Solid.adjacency (s : Solid) : Matrix (Fin s.order) (Fin s.order) ℕ :=
  fun i j => if s.graph.Adj i j then 1 else 0

noncomputable def Solid.cornerPoint (s : Solid) (c : Fin s.order ↪ V) (x : V) : Point3 :=
  if h : x ∈ Set.range c then point (s.coords h.choose) else 0

omit [Fintype V] in
theorem Solid.cornerPoint_at (s : Solid) (c : Fin s.order ↪ V) (i : Fin s.order) :
    s.cornerPoint c (c i) = point (s.coords i) := by
  have h : c i ∈ Set.range c := ⟨i,rfl⟩
  simp only [Solid.cornerPoint,dif_pos h,c.injective h.choose_spec]

/-- La forma por grados de la diagonal y la descripción del núcleo son
las propiedades geométricas del hessiano que usa el artículo. -/
structure HessianData (s : Solid) where
  beta : ℝ
  alpha : ℕ → ℝ
  coefficients : s.negativeVolumeHessian = degreeHessian s.adjacency beta alpha
  corank : Module.finrank ℝ (LinearMap.ker s.negativeVolumeHessian.mulVecLin) = 3

theorem HessianData.kernel {s : Solid} (h : HessianData s) (v : Fin s.order → ℝ) :
    degreeHessian s.adjacency h.beta h.alpha *ᵥ v = 0 ↔ ∃ w, s.vertexMatrix *ᵥ w = v := by
  rw [← h.coefficients]
  exact s.volumeHessian_kernel h.corank v

private theorem HessianData.hermitian {s : Solid} (h : HessianData s) :
    (degreeHessian s.adjacency h.beta h.alpha).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases eq : i = j
  · subst j; simp
  · simp [degreeHessian,Solid.adjacency,eq,Ne.symm eq,s.graph.adj_comm j i]

theorem Solid.cornerPointGram {s : Solid} (hess : HessianData s) (c : Fin s.order ↪ V)
    (m : PolyhedralPins.Marks) (edge : StableColor → Prop)
    (mark : ∀ x, m.corner (profile G x x) ↔ x ∈ Set.range c)
    (visible : ∀ i j, s.graph.Adj i j ↔ edge (profile G (c i) (c j))) :
    let p := s.cornerPoint c
    Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)) := by
  dsimp only
  intro x y u v colors
  have hx : x ∈ Set.range c ↔ u ∈ Set.range c := (mark x).symm.trans
    ((Iff.of_eq (congrArg m.corner (profile_right_endpoint (profile_reverse colors)))).trans (mark u))
  have hy : y ∈ Set.range c ↔ v ∈ Set.range c := (mark y).symm.trans
    ((Iff.of_eq (congrArg m.corner (profile_right_endpoint colors))).trans (mark v))
  by_cases onX : x ∈ Set.range c
  · by_cases onY : y ∈ Set.range c
    · obtain ⟨i,rfl⟩ := onX
      obtain ⟨j,rfl⟩ := onY
      obtain ⟨k,rfl⟩ := hx.mp ⟨i,rfl⟩
      obtain ⟨l,rfl⟩ := hy.mp ⟨j,rfl⟩
      simp only [s.cornerPoint_at]
      exact s.cornerGram_from_izmestiev c m.corner edge mark s.adjacency
        (fun i j => by simp only [Solid.adjacency,visible i j]) hess.beta hess.alpha hess.hermitian hess.kernel colors
    · simp only [Solid.cornerPoint,dif_neg onY,dif_neg (hy.not.mp onY),dot3,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
  · simp only [Solid.cornerPoint,dif_neg onX,dif_neg (hx.not.mp onX),dot3,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero]

noncomputable def Solid.cloud (s : Solid) (G : Graph V) (c : Fin s.order ↪ V)
    (m : PolyhedralPins.Marks) (double : Bool) (t : ℝ) (v : V) : Point3 :=
  let W := boundaryWeights G (markedSet G m.skeleton)
  let X := (W * PolyhedralPins.coefficients G m double t) * coordinateMatrix (s.cornerPoint c)
  (X v 0,X v 1,X v 2)

theorem Solid.cloud_gram {s : Solid} (c : Fin s.order ↪ V) (m : PolyhedralPins.Marks) (double : Bool)
    (t : ℝ) (hess : HessianData s) (edge : StableColor → Prop)
    (mark : ∀ x, m.corner (profile G x x) ↔ x ∈ Set.range c)
    (visible : ∀ i j, s.graph.Adj i j ↔ edge (profile G (c i) (c j))) :
    let p := s.cloud G c m double t
    Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)) := by
  let X := coordinateMatrix (s.cornerPoint c)
  let A := boundaryWeights G (markedSet G m.skeleton) * PolyhedralPins.coefficients G m double t
  have gr : Agrees G G (X * Xᵀ) (X * Xᵀ) := by
    intro x y u v colors
    simpa [X,Matrix.mul_apply,Fin.sum_univ_three,coordinateMatrix,dot3] using
      (s.cornerPointGram hess c m edge mark visible colors)
  have all := PolyhedralPins.transported_gram G G m double t gr
  change Agrees G G (A*(X*Xᵀ)*Aᵀ) (A*(X*Xᵀ)*Aᵀ) at all
  have form : (A*X)*(A*X)ᵀ = A*(X*Xᵀ)*Aᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← form] at all
  dsimp only
  intro x y u v colors
  simpa only [Solid.cloud,dot3,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,A,X] using all colors

/-- La fila elegida distingue sus puntos salvo el espejo del lema de la raíz. -/
def MirrorPatch (G : Graph V) (p : V → Point3) : Prop :=
  ∃ (a : V) (f : Point3 ≃ₗ[ℝ] Point3), p a ≠ 0 ∧ (∀ x y, dot3 (f x) (f y) = dot3 x y) ∧
    ∀ x y, profile G x a = profile G y a → f (p x) = f (p y) ∨ f (p x) = mirror (f (p y))

/-- Las dos conclusiones de los argumentos de estabilizadores de las
secciones 6.2 y 7 para una misma nube de puntos. -/
def PatchTransport (G : Graph V) (k : ℕ) (p : V → Point3) : Prop :=
  MirrorPatch G p ∨
  (k ≤ 1 ∧ ∃ a, p a ≠ 0 ∧ ∀ x y, G.graph.Adj x y → FrameArc G p a x y)

def PinRayArcCover (G : Graph V) (F : Set V) (p : V → Point3) : Prop :=
  let onPin := fun x => ∃ v ∈ F, RowFrame.minor (p v) (p x)=0
  ∀ x y, G.graph.Adj x y → onPin x ∨ onPin y ∨ RowFrame.minor (p x) (p y)=0

theorem transport_of_pin_columns {F : Set V} {k : ℕ} {p : V → Point3} (small : k ≤ 1)
    (nz : ∀ x, p x≠0) (root : V) (columns : ∀ v ∈ F, FrameColumn G p root v) (cover : PinRayArcCover G F p) :
    PatchTransport G k p := by
  have known {x} (h : ∃ v ∈ F, RowFrame.minor (p v) (p x)=0) : FrameColumn G p root x := by
    obtain ⟨v,hv,axis⟩ := h
    exact .step (columns v hv) (Or.inl ⟨nz v,axis⟩)
  refine Or.inr ⟨small,root,nz root,fun x y xy => ?_⟩
  rcases cover x y xy with hx|hy|axis
  · exact .reverse (.column (known hx) y)
  · exact .column (known hy) x
  · exact .collinear (nz x) axis

/-- Posiciones y datos que deben producir los parches del poliedro y sus
simetrías. El espejo se permite en cualquier sistema ortogonal de coordenadas. -/
structure PolyhedralDisks (G : Graph V) (s : Solid) (k : ℕ) where
  corners : Fin s.order ↪ V
  marks : PolyhedralPins.Marks
  edge : StableColor → Prop
  marked : ∀ v, marks.corner (profile G v v) ↔ v ∈ Set.range corners
  visible : ∀ i j, s.graph.Adj i j ↔ edge (profile G (corners i) (corners j))
  hessian : HessianData s
  t : ℝ
  positive : 0 < t
  injective : Function.Injective (s.cloud G corners marks (decide (k=2)) t)
  transport : PatchTransport G k (s.cloud G corners marks (decide (k=2)) t)

theorem PolyhedralDisks.cases {s : Solid} {k : ℕ} (d : PolyhedralDisks G s k) :
    HasMirrorRoot G ∨ (k ≤ 1 ∧ HasPropagatingFrame G) := by
  let p := s.cloud G d.corners d.marks (decide (k=2)) d.t
  have gram := s.cloud_gram d.corners d.marks (decide (k=2)) d.t d.hessian d.edge d.marked d.visible
  rcases d.transport with ⟨a,f,nonzero,orth,fibers⟩ | ⟨small,a,nonzero,arcs⟩
  · left
    refine ⟨a,f ∘ p,fun zero => nonzero (f.injective (zero.trans (map_zero f).symm)),f.injective.comp d.injective,?_,fibers⟩
    intro x y u v h
    exact (orth _ _).trans ((gram h).trans (orth _ _).symm)
  · exact Or.inr ⟨small,p,a,d.injective,nonzero,gram,arcs⟩

end PlanarWL.Core
