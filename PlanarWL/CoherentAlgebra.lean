import PlanarWL.Spectrum
import PlanarWL.Cycles
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! El álgebra de colores estables del §1 y su transporte con los mismos
nombres de color entre dos entradas 2-WL equivalentes. -/

namespace PlanarWL

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : Graph V} {H : Graph W}

noncomputable def colorMatrix (G : Graph V) (c : StableColor) : Matrix V V ℝ :=
  fun x y => indicator (profile G x y = c)

theorem colorMatrix_agrees (G : Graph V) (H : Graph W) (c : StableColor) :
    Agrees G H (colorMatrix G c) (colorMatrix H c) := by
  intro x y u v eq
  simp only [colorMatrix,eq]

variable [DecidableEq V] [DecidableEq W]

private theorem scalar_agrees (G : Graph V) (H : Graph W) (t : ℝ) :
    Agrees G H (algebraMap ℝ (Matrix V V ℝ) t) (algebraMap ℝ (Matrix W W ℝ) t) := by
  intro x y u v eq
  simp only [Matrix.algebraMap_matrix_apply,profile_diagonal eq]

/-- Las matrices constantes en los colores forman un álgebra real. -/
def coherentAlgebra (G : Graph V) : Subalgebra ℝ (Matrix V V ℝ) where
  carrier := {A | Agrees G G A A}
  mul_mem' := Agrees.mul
  add_mem' := by
    intro A B ha hb x y u v eq
    exact congrArg₂ (· + ·) (ha eq) (hb eq)
  algebraMap_mem' := scalar_agrees G G

/-- Es exactamente el álgebra generada por las indicadoras de los colores.
Se permiten todas las estructuras finitas, incluso la de universo vacío. -/
theorem coherentAlgebra_eq_adjoin (G : Graph V) :
    coherentAlgebra G = Algebra.adjoin ℝ (Set.range (colorMatrix G)) := by
  classical
  apply le_antisymm
  · intro A hA
    let color (xy : V × V) := profile G xy.1 xy.2
    let entry (xy : V × V) := A xy.1 xy.2
    have factors : entry.FactorsThrough color := fun _ _ eq => hA eq
    let weight := Function.extend color entry (fun _ => 0)
    let colors := Finset.univ.image color
    have expand : A = ∑ c ∈ colors, weight c • colorMatrix G c := by
      ext x y
      rw [Matrix.sum_apply, Finset.sum_eq_single (color (x,y))]
      · simpa [Matrix.smul_apply,colorMatrix,indicator,color] using (factors.extend_apply (fun _ => 0) (x,y)).symm
      · intro c _ ne
        simp [Matrix.smul_apply,colorMatrix,indicator,show profile G x y ≠ c from Ne.symm ne]
      · exact fun h => (h (Finset.mem_image_of_mem _ (Finset.mem_univ (x,y)))).elim
    rw [expand]
    apply Subalgebra.sum_mem
    intro c _
    exact (Algebra.adjoin ℝ (Set.range (colorMatrix G))).smul_mem
      (Algebra.subset_adjoin (Set.mem_range_self c)) _
  · apply Algebra.adjoin_le
    rintro _ ⟨c,rfl⟩
    exact colorMatrix_agrees G G c

theorem ones_mem_coherentAlgebra (G : Graph V) : (fun _ _ => (1 : ℝ)) ∈ coherentAlgebra G :=
  fun {_ _ _ _} _ => rfl

theorem transpose_mem_coherentAlgebra {A : Matrix V V ℝ} (h : A ∈ coherentAlgebra G) :
    A.transpose ∈ coherentAlgebra G := Agrees.transpose h

theorem hadamard_mem_coherentAlgebra {A B : Matrix V V ℝ} (hA : A ∈ coherentAlgebra G)
    (hB : B ∈ coherentAlgebra G) : (fun i j => A i j * B i j) ∈ coherentAlgebra G := by
  intro x y u v eq
  exact congrArg₂ (· * ·) (hA eq) (hB eq)

omit [DecidableEq V] [DecidableEq W] in
private theorem Agrees.flip {A : Matrix V V ℝ} {B : Matrix W W ℝ} (h : Agrees G H A B) :
    Agrees H G B A := by
  intro i j x y e
  exact (h e.symm).symm

omit [DecidableEq V] [DecidableEq W] in
private theorem target_constant {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (eqv : TwoEquivalent G H) (h : Agrees G H A B) : Agrees H H B B := by
  obtain ⟨p,hp⟩ := twoEquivalent_iff.mp eqv
  intro i j k l eq
  obtain ⟨⟨x,y⟩,hxy⟩ := p.surjective (i,j)
  have color : profile G x y = profile H i j := by simpa [hxy] using hp (x,y)
  exact (h color).symm.trans (h (color.trans eq))

omit [DecidableEq V] [DecidableEq W] in
private theorem transport_ext {A : Matrix V V ℝ} {B C : Matrix W W ℝ}
    (eqv : TwoEquivalent G H) (h : Agrees G H A B) (k : Agrees G H A C) : B = C :=
  (existsUnique_transport eqv (target_constant (fun n => (eqv n).symm) h.flip)).unique h k

/-- El morfismo de álgebras está caracterizado entrada a entrada por los nombres de los colores. -/
noncomputable def transportHom (eqv : TwoEquivalent G H) : coherentAlgebra G →ₐ[ℝ] coherentAlgebra H := by
  let f (A : coherentAlgebra G) := (existsUnique_transport eqv A.property).exists.choose
  have agrees (A : coherentAlgebra G) : Agrees G H A.val (f A) :=
    (existsUnique_transport eqv A.property).exists.choose_spec
  refine {
    toFun := fun A => ⟨f A,target_constant eqv (agrees A)⟩
    map_mul' := fun A B => Subtype.ext (transport_ext eqv (agrees (A*B)) ((agrees A).mul (agrees B)))
    map_zero' := Subtype.ext (transport_ext eqv (agrees 0) (fun {_ _ _ _} _ => rfl))
    map_add' := by
      intro A B
      apply Subtype.ext
      change f (A+B) = f A + f B
      apply transport_ext eqv (agrees (A+B))
      intro x y u v eq
      exact congrArg₂ (· + ·) (agrees A eq) (agrees B eq)
    map_one' := by
      apply Subtype.ext
      change f 1 = (1 : Matrix W W ℝ)
      apply transport_ext eqv (agrees 1)
      intro x y u v eq
      simp only [OneMemClass.coe_one,Matrix.one_apply,profile_diagonal eq]
    commutes' := fun t => Subtype.ext (transport_ext eqv (agrees _) (scalar_agrees G H t)) }

theorem transportHom_agrees (eqv : TwoEquivalent G H) (A : coherentAlgebra G) :
    Agrees G H A.val ((transportHom eqv) A).val :=
  (existsUnique_transport eqv A.property).exists.choose_spec

private theorem transportHom_comp_reverse (h : TwoEquivalent G H) (k : TwoEquivalent H G) :
    (transportHom k).comp (transportHom h) = AlgHom.id ℝ (coherentAlgebra G) := by
  ext1 A
  exact Subtype.ext (transport_ext k (transportHom_agrees k _) (transportHom_agrees h A).flip)

noncomputable def coherentEquiv (eqv : TwoEquivalent G H) : coherentAlgebra G ≃ₐ[ℝ] coherentAlgebra H := by
  let rev : TwoEquivalent H G := fun n => (eqv n).symm
  exact AlgEquiv.ofAlgHom (transportHom eqv) (transportHom rev)
    (transportHom_comp_reverse rev eqv) (transportHom_comp_reverse eqv rev)

theorem coherentEquiv_agrees (eqv : TwoEquivalent G H) (A : coherentAlgebra G) :
    Agrees G H A.val ((coherentEquiv eqv) A).val := transportHom_agrees eqv A

theorem coherentEquiv_colorMatrix (eqv : TwoEquivalent G H) (c : StableColor) :
    ((coherentEquiv eqv) ⟨colorMatrix G c,colorMatrix_agrees G G c⟩).val = colorMatrix H c :=
  transport_ext eqv (coherentEquiv_agrees eqv _) (colorMatrix_agrees G H c)

theorem coherentEquiv_transpose (eqv : TwoEquivalent G H) (A : coherentAlgebra G) :
    ((coherentEquiv eqv) ⟨A.val.transpose,transpose_mem_coherentAlgebra A.property⟩).val =
      ((coherentEquiv eqv) A).val.transpose :=
  transport_ext eqv (coherentEquiv_agrees eqv _) (coherentEquiv_agrees eqv A).transpose

theorem coherentEquiv_hadamard (eqv : TwoEquivalent G H) (A B : coherentAlgebra G) :
    ((coherentEquiv eqv) ⟨fun i j => A.val i j * B.val i j,
      hadamard_mem_coherentAlgebra A.property B.property⟩).val =
      fun i j => ((coherentEquiv eqv) A).val i j * ((coherentEquiv eqv) B).val i j := by
  apply transport_ext eqv (coherentEquiv_agrees eqv _)
  intro x y u v h
  exact congrArg₂ (· * ·) (coherentEquiv_agrees eqv A h) (coherentEquiv_agrees eqv B h)

end PlanarWL
