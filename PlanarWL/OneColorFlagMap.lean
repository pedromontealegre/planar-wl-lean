import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! Verificación del paso de unicidad de los poliedros regulares de la sección 3.
Se numeran las aristas orientadas de un modelo finito. Una bandera gira
alrededor de su vértice o cruza la arista. El certificado comprueba que
estas dos operaciones se transportan usando exclusivamente las relaciones
de vuelta alrededor de un vértice, de una cara y de una arista. -/

namespace PlanarWL.Article.FlagMap

abbrev Word := List Bool

/-- false gira en el vértice y true cruza la arista. -/
def run {A : Type} (step : Bool → A → A) (x : A) (w : Word) : A :=
  w.foldl (fun y b => step b y) x

@[simp] theorem run_nil {A : Type} (step : Bool → A → A) (x : A) : run step x [] = x := rfl
@[simp] theorem run_cons {A : Type} (step : Bool → A → A) (x : A) (b : Bool) (w : Word) :
    run step x (b::w) = run step (step b x) w := rfl

theorem run_append {A : Type} (step : Bool → A → A) (x : A) (u v : Word) :
    run step x (u++v) = run step (run step x u) v := List.foldl_append

def around (p : ℕ) (first : Bool) : Word := (List.replicate p [first,!first]).flatten

theorem run_around {A : Type} (step : Bool → A → A) (x : A) (p : ℕ) (b : Bool) :
    run step x (around p b) = (step (!b) ∘ step b)^[p] x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    rw [around,List.replicate_succ,List.flatten_cons,run_append,Function.iterate_succ_apply]
    exact ih _

theorem run_replicate {A : Type} (step : Bool → A → A) (x : A) (q : ℕ) (b : Bool) :
    run step x (List.replicate q b) = (step b)^[q] x := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ,run_cons,Function.iterate_succ_apply,ih]

/-- q aristas por vértice y p por contorno. -/
structure Relations {A : Type} (step : Bool → A → A) (q p : ℕ) : Prop where
  vertex : ∀ x, (step false)^[q] x = x
  edge : ∀ x, step true (step true x) = x
  face : ∀ b x, (step (!b) ∘ step b)^[p] x = x

/-- Una tabla de transiciones y una palabra que representa cada fila. -/
structure Table (n : ℕ) where
  next : Bool → Fin n → Fin n
  word : Fin n → Word

abbrev Key (n : ℕ) := Fin n × Bool

/-- Cada instrucción justifica una transición por su palabra (0), por el
giro completo (1), por el cruce inverso (2) o por el contorno de una cara (3). -/
structure Instruction (n : ℕ) where
  key : Key n
  rule : Fin 4
  deriving DecidableEq

private def ready {n : ℕ} (t : Table n) (known : List (Key n)) (u : Fin n) : Word → Bool
  | [] => true
  | b :: w => known.contains (u,b) && ready t known (t.next b u) w

private def loopPrefix (q p : ℕ) (b : Bool) (r : Fin 4) : Word :=
  match r.val with
  | 1 => List.replicate (q-1) false
  | 2 => [true]
  | _ => around (p-1) (!b) ++ [!b]

private def test {n : ℕ} (t : Table n) (q p : ℕ) (known : List (Key n)) (key : Key n) (r : Fin 4) : Bool :=
  let (u,b) := key
  let v := t.next b u
  if r = 0 then t.word v == t.word u ++ [b]
  else
    let w := loopPrefix q p b r
    (r != 1 || (0 < q && !b)) && (r != 2 || b) && (r != 3 || 0 < p) &&
      ready t known v w && run t.next v w == u

private def checkAux {n : ℕ} (t : Table n) (q p : ℕ) (known : List (Key n)) : List (Instruction n) → Bool
  | [] => (List.finRange n).all fun v => known.contains (v,false) && known.contains (v,true)
  | s :: todo => test t q p known s.key s.rule && checkAux t q p (s.key::known) todo

def check {n : ℕ} (t : Table n) (q p : ℕ) (proof : List (Instruction n)) : Bool := checkAux t q p [] proof

private theorem loop_closed {A : Type} {step : Bool → A → A} {q p : ℕ} (R : Relations step q p)
    (b : Bool) (r : Fin 4) (nr : r ≠ 0)
    (vertex : r ≠ 1 ∨ (0 < q ∧ b = false)) (edge : r ≠ 2 ∨ b = true) (face : r ≠ 3 ∨ 0 < p) (x : A) :
    step b (run step x (loopPrefix q p b r)) = x := by
  fin_cases r
  · contradiction
  · obtain ⟨pos,rfl⟩ := vertex.resolve_left (not_not.mpr rfl)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change step false (run step x (List.replicate q false)) = x
    rw [run_replicate]; simpa only [Function.iterate_succ_apply'] using R.vertex x
  · obtain rfl := edge.resolve_left (not_not.mpr rfl)
    exact R.edge x
  · have pos := face.resolve_left (not_not.mpr rfl)
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change step b (run step x (around p (!b) ++ [!b])) = x
    rw [run_append,run_around]
    change step b (step (!b) ((step (!(!b)) ∘ step (!b))^[p] x)) = x
    simpa only [Bool.not_not,Function.iterate_succ_apply',Function.comp_apply] using R.face (!b) x

private theorem lift_ready {n : ℕ} {A : Type} (t : Table n) (step : Bool → A → A) (f : Fin n → A)
    (known : List (Key n)) (good : ∀ z ∈ known, step z.2 (f z.1) = f (t.next z.2 z.1))
    (v : Fin n) (w : Word) (hw : ready t known v w = true) : run step (f v) w = f (run t.next v w) := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp hw
    rw [run_cons,run_cons,good (v,b) (List.contains_iff_mem.mp hb)]
    exact ih _ tail

/-- Toda tabla aceptada admite una aplicación a cualquier sistema de banderas
que satisfaga las tres relaciones, fijada una bandera inicial. -/
theorem realized {n q p : ℕ} {A : Type} (t : Table n) (s : List (Instruction n))
    (cert : check t q p s = true) (step : Bool → A → A) (R : Relations step q p) (root : A) :
    ∃ f : Fin n → A, ∀ v b, step b (f v) = f (t.next b v) := by
  let f (v : Fin n) := run step root (t.word v)
  refine ⟨f,?_⟩
  have aux (known : List (Key n)) (todo : List (Instruction n))
      (good : ∀ z ∈ known, step z.2 (f z.1) = f (t.next z.2 z.1))
      (ok : checkAux t q p known todo = true) : ∀ v b, step b (f v) = f (t.next b v) := by
    induction todo generalizing known with
    | nil =>
      intro v b
      have cover := List.all_eq_true.mp ok v (List.mem_finRange v)
      cases b
      · exact good (v,false) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp cover).1)
      · exact good (v,true) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp cover).2)
    | cons s todo ih =>
      obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
      apply ih (s.key::known) _ tail
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · obtain ⟨⟨u,b⟩,r⟩ := s
        change step b (f u) = f (t.next b u)
        by_cases base : r = 0
        · have eq : t.word (t.next b u) = t.word u ++ [b] := by simpa [test,base] using yes
          change _ = run step root _
          rw [eq,run_append]; rfl
        · simp only [test,base,if_false,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
            decide_eq_true_eq,Bool.not_eq_true'] at yes
          obtain ⟨⟨⟨⟨v,e⟩,p⟩,path⟩,last⟩ := yes
          have back := lift_ready t step f known good _ _ path
          rw [beq_iff_eq.mp last] at back
          rw [←back]
          exact loop_closed R b r base v e p _
      · exact good z h
  exact aux [] s (by simp) cert

end PlanarWL.Article.FlagMap
