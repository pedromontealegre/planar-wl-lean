import PlanarWL.SpacePropagation

/-! Gram de esquinas por recuentos de paseos en un núcleo reconocible
dentro del grafo ambiente. La relación de adyacencia del núcleo puede
provenir de una subdivisión. -/

namespace PlanarWL.Core

abbrev Coeff := ℤ × ℤ
abbrev ExactPoint := Coeff × Coeff × Coeff

def plus (a b : Coeff) : Coeff := (a.1+b.1,a.2+b.2)
def times (a b : Coeff) : Coeff := (a.1*b.1+5*a.2*b.2,a.1*b.2+a.2*b.1)
def exactDot (u v : ExactPoint) : Coeff := plus (plus (times u.1 v.1) (times u.2.1 v.2.1)) (times u.2.2 v.2.2)

noncomputable def eval (a : Coeff) : ℝ := a.1 + a.2 * Real.sqrt 5
noncomputable def point (p : ExactPoint) : Point3 := (eval p.1,eval p.2.1,eval p.2.2)

theorem eval_plus (a b : Coeff) : eval (plus a b) = eval a + eval b := by
  simp only [eval,plus,Int.cast_add]
  ring

theorem eval_times (a b : Coeff) : eval (times a b) = eval a * eval b := by
  simp only [eval,times,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(a.2:ℝ)*b.2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))

theorem eval_exactDot (u v : ExactPoint) : eval (exactDot u v) = dot3 (point u) (point v) := by
  simp only [exactDot,eval_plus,eval_times,point,dot3]

variable {I V : Type*} [DecidableEq I]

def walks (N : I → Finset I) : ℕ → I → I → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k+1, i, j => ∑ t ∈ N i, walks N k t j

abbrev Key := ℕ × ℕ × List ℕ

def signature (N : I → Finset I) (depth : ℕ) (i j : I) : Key :=
  ((N i).card,(N j).card,(List.range (depth+1)).map (fun k => walks N k i j))

variable [Fintype V] {G : Graph V}

omit [DecidableEq I] in
private theorem sum_neighbors (corner : I ↪ V) (N : Finset I) (edge : V → Prop) [DecidablePred edge]
    (visible : ∀ v, edge v ↔ ∃ t ∈ N, corner t = v) (f : V → ℕ) :
    (∑ v, if edge v then f v else 0) = ∑ t ∈ N, f (corner t) := by
  classical
  have setEq : Finset.univ.filter edge = N.map corner := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,visible]
  rw [← Finset.sum_filter,setEq,Finset.sum_map]

/-- Las dos valencias y los recuentos de paseos entre esquinas son
funciones del color de la pareja en el grafo completo. -/
theorem signature_agrees (N : I → Finset I) (corner : I ↪ V) (edge : StableColor → Prop)
    (visible : ∀ i v, edge (profile G (corner i) v) ↔ ∃ t ∈ N i, corner t = v)
    (depth : ℕ) {i j k l : I} (h : profile G (corner i) (corner j) = profile G (corner k) (corner l)) :
    signature N depth i j = signature N depth k l := by
  classical
  let A : Matrix V V ℕ := fun x y => if edge (profile G x y) then 1 else 0
  have coherent : Agrees G G A A := by intro x y u v colors; simp only [A,colors]
  have entries (m : ℕ) (u v : I) : (A^m) (corner u) (corner v) = walks N m u v := by
    induction m generalizing u with
    | zero => simp only [pow_zero,Matrix.one_apply,corner.injective.eq_iff,walks]
    | succ m ih =>
      rw [pow_succ',Matrix.mul_apply]
      simp only [A,ite_mul,one_mul,zero_mul]
      rw [sum_neighbors corner (N u) _ (visible u)]
      exact Finset.sum_congr rfl fun z _ => ih z
  have degree (u v : I) (pair : profile G (corner u) (corner u) = profile G (corner v) (corner v)) :
      (N u).card = (N v).card := by
    have counts (t : I) := sum_neighbors corner (N t) _ (visible t) (fun _ => 1)
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at counts
    obtain ⟨f,hf⟩ := match_witnesses pair
    exact (counts u).symm.trans ((Fintype.sum_equiv f _ _ fun t =>
      congrArg (fun s => if edge s then (1:ℕ) else 0) (hf t).1).trans (counts v))
  apply Prod.ext (degree _ _ (profile_right_endpoint (profile_reverse h)))
  apply Prod.ext (degree _ _ (profile_right_endpoint h))
  exact List.map_congr_left fun m _ => (entries m i j).symm.trans (((coherent.pow m) h).trans (entries m k l))

/-- Un certificado finito de la tabla de productos escalares se aplica a
cualquier grafo coloreado que contenga el núcleo con incidencia coherente. -/
theorem gram_of_walk_table (N : I → Finset I) (coords : I → ExactPoint) (depth : ℕ) (decode : Key → Coeff)
    (table : ∀ i j, decode (signature N depth i j) = exactDot (coords i) (coords j))
    (corner : I ↪ V) (edge : StableColor → Prop)
    (visible : ∀ i v, edge (profile G (corner i) v) ↔ ∃ t ∈ N i, corner t = v)
    {i j k l : I} (h : profile G (corner i) (corner j) = profile G (corner k) (corner l)) :
    dot3 (point (coords i)) (point (coords j)) = dot3 (point (coords k)) (point (coords l)) :=
  (eval_exactDot _ _).symm.trans ((congrArg eval
    ((table i j).symm.trans ((congrArg decode (signature_agrees N corner edge visible depth h)).trans (table k l)))).trans
      (eval_exactDot _ _))

end PlanarWL.Core
