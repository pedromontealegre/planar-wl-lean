import PlanarWL.SingleBoundary
import PlanarWL.HarmonicPlacement
import PlanarWL.Lens

/-! Los polos y el polígono ecuatorial de la sección 5. Las pruebas se aplican
a cualquier número de intermedios y permiten vértices fuera del esqueleto. -/

namespace PlanarWL

open Matrix

variable {V : Type*} [Fintype V] {G : Graph V}

noncomputable def equatorPins {n : ℕ} [NeZero n] (c : ZMod n → V) (x : V) : ℝ × ℝ := by
  classical
  exact if h : x ∈ Set.range c then equatorPoint h.choose else 0

omit [Fintype V] in
theorem equatorPins_on {n : ℕ} [NeZero n] (c : ZMod n → V) (inj : Function.Injective c) (i : ZMod n) :
    equatorPins c (c i) = equatorPoint i := by
  classical
  have h : c i ∈ Set.range c := ⟨i,rfl⟩
  simp only [equatorPins,dif_pos h,inj h.choose_spec]

/-- La parte horizontal del Gram de clavos se lee en el ciclo de la traza.
Los dos polos y los vértices fuera del esqueleto tienen fila horizontal nula. -/
theorem equatorPinGram_coherent {n : ℕ} [NeZero n] (c : ZMod n → V) (inj : Function.Injective c)
    {r : StableColor → Prop} (vis : VisibleCycle G r (fun i : ℤ => c i))
    (tag : StableColor → Prop) (marked : ∀ v, tag (profile G v v) ↔ v ∈ Set.range c) :
    Agrees G G (fun x y => planarDot (equatorPins c x) (equatorPins c y))
      (fun x y => planarDot (equatorPins c x) (equatorPins c y)) := by
  classical
  intro x y u v h
  have sx : x ∈ Set.range c ↔ u ∈ Set.range c := (marked x).symm.trans
    ((Iff.of_eq (congrArg tag (profile_right_endpoint (profile_reverse h)))).trans (marked u))
  have sy : y ∈ Set.range c ↔ v ∈ Set.range c := (marked y).symm.trans
    ((Iff.of_eq (congrArg tag (profile_right_endpoint h))).trans (marked v))
  by_cases hx : x ∈ Set.range c
  · by_cases hy : y ∈ Set.range c
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      obtain ⟨k,rfl⟩ := sx.mp ⟨i,rfl⟩
      obtain ⟨l,rfl⟩ := sy.mp ⟨j,rfl⟩
      simp only [equatorPins_on c inj,equatorPoint]
      exact regularPin_gram inj vis h
    · simp [equatorPins,hy,sy.not.mp hy,planarDot]
  · simp [equatorPins,hx,sx.not.mp hx,planarDot]

noncomputable def poleHeight (a b x : V) : ℝ := by classical exact if x = a then 1 else if x = b then -1 else 0

theorem poleHeightGram_coherent (a b : V) (ne : a ≠ b) (tag : StableColor → Prop)
    (marked : ∀ x, tag (profile G x x) ↔ x = a ∨ x = b) :
    Agrees G G (fun x y => poleHeight a b x * poleHeight a b y)
      (fun x y => poleHeight a b x * poleHeight a b y) := by
  classical
  have formula (x y : V) : poleHeight a b x * poleHeight a b y =
      if tag (profile G x x) ∧ tag (profile G y y) then (if x=y then 1 else -1) else 0 := by
    simp only [marked,poleHeight]
    split_ifs <;> simp_all
  intro x y u v h
  change poleHeight a b x * poleHeight a b y = poleHeight a b u * poleHeight a b v
  rw [formula,formula,profile_diagonal h,profile_right_endpoint (profile_reverse h),profile_right_endpoint h]

noncomputable def harmonicLayerPoint (G : Graph V) (mark : StableColor → Prop)
    (pins : V → ℝ × ℝ) (height : V → ℝ) (x : V) : Point3 :=
  let S := markedSet G mark
  let q := harmonicPlacement G S pins x
  (q.1,q.2,harmonicPlacement G S height x)

noncomputable def harmonicPolePoint {n : ℕ} [NeZero n] (G : Graph V) (mark : StableColor → Prop)
    (c : ZMod n → V) (north south : V) : V → Point3 :=
  harmonicLayerPoint G mark (equatorPins c) (poleHeight north south)

theorem weightedPlanarGram (A : Matrix V V ℝ) (q : V → ℝ × ℝ) (x y : V) :
    planarDot (∑ i, A x i • q i) (∑ j, A y j • q j) =
      (A * (show Matrix V V ℝ from fun i j => planarDot (q i) (q j)) * Aᵀ) x y := by
  have comm (i j : ℝ × ℝ) : planarDot i j = planarDot j i := by unfold planarDot; ring
  rw [planarDot_weighted_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (· * A y j)
  rw [comm,planarDot_weighted_sum]
  change _ = ∑ i, A x i * planarDot (q i) (q j)
  exact Finset.sum_congr rfl fun i _ => by rw [comm,mul_comm]

/-- Los productos de Gram horizontal y vertical se extienden por las mismas
medidas de primer impacto en ambas familias infinitas de la sección 5. -/
theorem harmonicLayer_grams (G : Graph V) (mark : StableColor → Prop) (q : V → ℝ × ℝ) (z : V → ℝ)
    (flat : Agrees G G (fun i j => planarDot (q i) (q j)) (fun i j => planarDot (q i) (q j)))
    (heights : Agrees G G (fun i j => z i * z j) (fun i j => z i * z j)) :
    let p := harmonicLayerPoint G mark q z
    Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)) ∧
      Agrees G G (fun x y => (p x).2.2 * (p y).2.2) (fun x y => (p x).2.2 * (p y).2.2) := by
  let S := markedSet G mark
  let W := boundaryWeights G S
  have weights : Agrees G G W W := by
    apply hitLimit_agrees (transition_agrees G G)
    · intro x y u v h; exact congrArg mark (profile_right_endpoint h)
    · intro x y u v h; exact congrArg mark (profile_right_endpoint (profile_reverse h))
  have horizontal (x y : V) : planarDot (harmonicPlacement G S q x) (harmonicPlacement G S q y) =
      (W * (show Matrix V V ℝ from fun i j => planarDot (q i) (q j)) * Wᵀ) x y := weightedPlanarGram W q x y
  have vertical (x y : V) : harmonicPlacement G S z x * harmonicPlacement G S z y =
      (W * (show Matrix V V ℝ from fun i j => z i * z j) * Wᵀ) x y := by
    unfold harmonicPlacement
    simp only [smul_eq_mul,Finset.mul_sum,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by dsimp [W]; ring
  have hq := weights.extendGram flat
  have hz := weights.extendGram heights
  dsimp only
  constructor
  · intro x y u v h
    change planarDot (harmonicPlacement G S q x) (harmonicPlacement G S q y) +
      harmonicPlacement G S z x * harmonicPlacement G S z y = _
    exact congrArg₂ (· + ·) ((horizontal x y).trans ((hq h).trans (horizontal u v).symm))
      ((vertical x y).trans ((hz h).trans (vertical u v).symm))
  · intro x y u v h
    exact (vertical x y).trans ((hz h).trans (vertical u v).symm)

theorem harmonicPole_grams {n : ℕ} [NeZero n] (c : ZMod n ↪ V) (north south : V) (ne : north ≠ south)
    {r : StableColor → Prop} (vis : VisibleCycle G r (fun i : ℤ => c i))
    (equator poles mark : StableColor → Prop)
    (middle : ∀ v, equator (profile G v v) ↔ v ∈ Set.range c)
    (ends : ∀ v, poles (profile G v v) ↔ v = north ∨ v = south) :
    let p := harmonicPolePoint G mark c north south
    Agrees G G (fun x y => dot3 (p x) (p y)) (fun x y => dot3 (p x) (p y)) ∧
      Agrees G G (fun x y => (p x).2.2 * (p y).2.2) (fun x y => (p x).2.2 * (p y).2.2) :=
  harmonicLayer_grams G mark _ _ (equatorPinGram_coherent c c.injective vis equator middle)
    (poleHeightGram_coherent north south ne poles ends)

private noncomputable def flatten (x : ℝ × ℝ) : Fin 2 → ℝ := ![x.1,x.2]

/-- Tras la extensión armónica, o hay una raíz de altura y proyección no
nulas, o la nube plana marcada omite a lo sumo los dos polos. -/
theorem two_poles_layer_cases (p : V → Point3) (ip : Function.Injective p)
    (total : Agrees G G (fun i j => dot3 (p i) (p j)) (fun i j => dot3 (p i) (p j)))
    (vertical : Agrees G G (fun i j => (p i).2.2 * (p j).2.2) (fun i j => (p i).2.2 * (p j).2.2))
    (north south : V) (axis : ∀ x, (p x).1 = 0 → (p x).2.1 = 0 → x = north ∨ x = south) :
    HasMirrorRoot G ∨ HasPlaneAfterTwo G := by
  classical
  by_cases general : ∃ x, (p x).2.2 ≠ 0 ∧ ((p x).1 ≠ 0 ∨ (p x).2.1 ≠ 0)
  · obtain ⟨x,hz,hxy⟩ := general
    exact Or.inl (mirror_root_of_layers p ip total vertical x hz hxy)
  let mark (s : StableColor) := ∃ x, profile G x x = s ∧ (p x).2.2 = 0
  have isFlat (x : V) : x ∈ markedSet G mark ↔ (p x).2.2 = 0 := by
    constructor
    · rintro ⟨y,eq,hy⟩
      have same := vertical eq
      change (p y).2.2 * (p y).2.2 = (p x).2.2 * (p x).2.2 at same
      rw [hy,zero_mul] at same
      exact (mul_self_eq_zero.mp same.symm)
    · exact fun hx => ⟨x,rfl,hx⟩
  have poles (x : V) (hx : x ∉ markedSet G mark) : x = north ∨ x = south := by
    have hz := (isFlat x).not.mp hx
    exact axis x (not_not.mp fun h => general ⟨x,hz,Or.inl h⟩) (not_not.mp fun h => general ⟨x,hz,Or.inr h⟩)
  have small : OmitsAtMostTwo (markedSet G mark) := by
    intro x y z hx hy hz
    rcases poles x hx with rfl | rfl <;> rcases poles y hy with rfl | rfl <;> rcases poles z hz with rfl | rfl <;> simp
  let flat (x : markedSet G mark) := flatten ((p x).1,(p x).2.1)
  right
  refine ⟨mark,small,flat,?_,?_⟩
  · intro x y h
    apply Subtype.ext (ip (Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) ?_)))
    exact ((isFlat _).mp x.property).trans ((isFlat _).mp y.property).symm
  · intro i j k l h
    have eq := total h
    change dot3 (p i) (p j) = dot3 (p k) (p l) at eq
    simpa [flat,flatten,gram,Fin.sum_univ_two,dot3,(isFlat _).mp i.property,(isFlat _).mp k.property] using eq

/-- En cada cara de K₂,m los dos polos y los dos clavos ecuatoriales
consecutivos son afínmente independientes. El ángulo exterior es 2π/m. -/
theorem affine_pole_face (m : ℕ) (hm : 3 ≤ m) (θ : ℝ) :
    let δ := 2*Real.pi/(m : ℝ)
    let circle := fun t : ℝ => (![Real.cos t,Real.sin t,0] : Lens.Vec)
    AffineIndependent ℝ ![(![0,0,1] : Lens.Vec),(![0,0,-1] : Lens.Vec),circle θ,circle (θ+δ)] := by
  dsimp only
  let δ := 2*Real.pi/(m : ℝ)
  have large : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have dm : (0 : ℝ) < m := by linarith
  have angle : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi (by dsimp [δ]; positivity) (by
    dsimp [δ]; apply (div_lt_iff₀ dm).mpr; nlinarith [Real.pi_pos])
  apply Lens.affine_of_volume
  change Lens.volume _ _ _ ≠ 0
  simp [Lens.volume,Matrix.det_fin_three,Real.cos_add,Real.sin_add]
  nlinarith [Real.sin_sq_add_cos_sq θ,mul_pos angle (show (0 : ℝ) < 2 by norm_num),
    congrArg (· * Real.sin δ) (Real.sin_sq_add_cos_sq θ)]

end PlanarWL
