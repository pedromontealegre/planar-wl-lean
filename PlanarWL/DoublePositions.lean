import PlanarWL.PatchPositions

/-! Los promedios de contactos de la sección 6.2 y los cuatro clavos
de una lente de un núcleo poliédrico doblemente subdividido. -/

namespace PlanarWL.Article

open Matrix Core PolyhedralPins Filter
open scoped Classical Topology
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}
variable (o : Occurrence G (subdivision s.graph 2))

/-- El punto de referencia de cada contacto es su posición inicial en el
esqueleto, con el intermedio colocado en el punto medio de sus extremos. -/
noncomputable def Occurrence.contactAverage (w : s.graph.edgeSet × Fin 2) : Lens.Vec :=
  ∑ v, normalizeRows (outsideBundle G o.marks) (o.midVertex w) v •
    coordinateMatrix (s.cloud G o.corners o.marks false 0) v

private theorem average_row (w : s.graph.edgeSet × Fin 2) (j : Fin 3) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    ((normalizeRows (outsideBundle G o.marks) * initial G o.marks)*X) (o.midVertex w) j = o.contactAverage w j := by
  let X := coordinateMatrix (s.cornerPoint o.corners)
  let m := o.marks
  let W := normalizeRows (outsideBundle G m)
  change ((W*initial G m)*X) _ j = _
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Occurrence.contactAverage,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro v _
  by_cases on : v ∈ markedSet G m.skeleton
  · have h := cloud_at_pin o false 0 on j
    simp only [coefficients,Bool.false_eq_true,if_false,sub_self,smul_zero,add_zero,
      one_smul] at h
    exact congrArg (W (o.midVertex w) v * ·) h.symm
  · have away : ¬ SkeletonContact G.graph (markedSet G m.skeleton) (o.midVertex w) v := fun h => on h.2.1
    have zero : W (o.midVertex w) v = 0 := by simp [W,normalizeRows,outsideBundle,indicator,away]
    change W _ v * _ = W _ v * _
    rw [zero,zero_mul,zero_mul]

theorem Occurrence.cloud_double_pin (w : s.graph.edgeSet × Fin 2) {a b : Fin s.order}
    (ends : w.1.val = s(a,b)) (t : ℝ) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    coordinateMatrix (s.cloud G o.corners o.marks true t) (o.midVertex w) =
      Lens.pin (Lens.middle (X (o.corners a)) (X (o.corners b))) (o.contactAverage w) t := by
  let X := coordinateMatrix (s.cornerPoint o.corners)
  let p := Lens.middle (X (o.corners a)) (X (o.corners b))
  let m := o.marks
  let D := cornerDiag G m
  let M := (2:ℝ)⁻¹ • incidence G m
  let Q := normalizeRows (outsideBundle G m) * initial G m
  let u := o.midVertex w
  let marks := polyhedral_marks s 2 o
  have on : u ∈ markedSet G m.skeleton := Or.inr (o.middle_at marks w)
  have off : ¬m.corner (profile G u u) := by
    rintro h
    obtain ⟨i,eq⟩ := (marks.1 _).mp h
    exact o.mid_off w i eq.symm
  have diag (v : V) : D u v = 0 := by
    by_cases e : u=v
    · subst v; simp [D,cornerDiag,indicator,off]
    · simp [D,cornerDiag,indicator,e]
  have Dzero (j : Fin 3) : (D*X) u j = 0 := by simp [Matrix.mul_apply,diag]
  have init : coefficients G m false 0 = D+M := by simp [coefficients,D,M]
  have start := o.cloud_incidence_midpoint 0 w ends
  rw [← s.cornerPoint_at o.corners a,← s.cornerPoint_at o.corners b] at start
  have mid (j : Fin 3) : (M*X) u j=p j := by
    have h := cloud_at_pin o false 0 on j
    change _ = (coefficients G m false 0 * X) u j at h
    rw [init,Matrix.add_mul,Matrix.add_apply,Dzero,zero_add] at h
    rw [← h]
    fin_cases j <;> simp [u,start,p,Lens.middle,X,coordinateMatrix] <;> ring
  have expansion : coefficients G m true t * X =
      D*X + (1+t) • (M*X) + t^2 • (Q*X-M*X) := by
    change (D+(1+t) • M+t^2 • (Q-M))*X = _
    simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul]
  funext j
  rw [cloud_at_pin o true t on,expansion]
  change (D*X) u j + (1+t)*(M*X) u j + t^2*((Q*X) u j-(M*X) u j) = _
  rw [Dzero,zero_add,mid,show (Q*X) u j = o.contactAverage w j from average_row o w j]
  rfl

/-- La forma lineal nula en el plano radial del haz. -/
noncomputable def radialForm (a b : Lens.Vec) : Lens.Vec →ₗ[ℝ] ℝ where
  toFun z := Lens.volume (b-a) (Lens.middle a b) z
  map_add' u v := by simp [Lens.volume,Matrix.det_fin_three]; ring
  map_smul' r v := by simp [Lens.volume,Matrix.det_fin_three]; ring

theorem Occurrence.average_strict (three : ThreeConnected G.graph) (w : s.graph.edgeSet × Fin 2)
    (L : Lens.Vec →ₗ[ℝ] ℝ) (side : ∀ v, 0 < outsideBundle G o.marks (o.midVertex w) v →
      0 < L (coordinateMatrix (s.cloud G o.corners o.marks false 0) v)) :
    0 < L (o.contactAverage w) := by
  let T := outsideBundle G o.marks
  let u := o.midVertex w
  have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
  have pos := o.outsideBundle_positive (polyhedral_marks s 2 o) size three w
  change 0 < ∑ v, T u v at pos
  have somePos : ∃ v, 0 < T u v := by
    by_contra! h
    exact (not_le_of_gt pos) (Finset.sum_nonpos fun v _ => h v)
  obtain ⟨v,pv⟩ := somePos
  simp only [Occurrence.contactAverage,map_sum,map_smul,smul_eq_mul]
  have nn (z : V) : 0 ≤ T u z := by unfold T outsideBundle indicator; split <;> norm_num
  have term {z : V} (p : 0 < T u z) : 0 < normalizeRows T u z * L (coordinateMatrix (s.cloud G o.corners o.marks false 0) z) :=
    mul_pos (div_pos p pos) (side z p)
  apply Finset.sum_pos' _ ⟨v,Finset.mem_univ _,term pv⟩
  intro z _
  by_cases p : 0 < T u z
  · exact (term p).le
  · have zero := le_antisymm (le_of_not_gt p) (nn z)
    change 0 ≤ (T u z / _) * _
    simp [zero]

/-- Si los contactos exteriores de los dos gemelos están en semiespacios
radiales opuestos, sus posiciones reales en la nube forman una lente afínmente
independiente para todo parámetro positivo suficientemente pequeño. -/
theorem Occurrence.double_lens (three : ThreeConnected G.graph) (w v : s.graph.edgeSet × Fin 2)
    {a b : Fin s.order} (hw : w.1.val = s(a,b)) (hv : v.1.val = s(a,b)) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    let A := X (o.corners a)
    let B := X (o.corners b)
    let positions := coordinateMatrix (s.cloud G o.corners o.marks false 0)
    (∀ z, 0 < outsideBundle G o.marks (o.midVertex w) z → 0 < radialForm A B (positions z)) →
    (∀ z, 0 < outsideBundle G o.marks (o.midVertex v) z → radialForm A B (positions z) < 0) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), let P := coordinateMatrix (s.cloud G o.corners o.marks true t)
      AffineIndependent ℝ ![A,B,P (o.midVertex w),P (o.midVertex v)] := by
  intro X A B positions plus minus
  have right := o.average_strict three w (radialForm A B) plus
  have left := o.average_strict three v (-radialForm A B) (fun z p => neg_pos.mpr (minus z p))
  change 0 < -(radialForm A B (o.contactAverage v)) at left
  have opposite := mul_neg_of_pos_of_neg right (neg_pos.mp left)
  filter_upwards [Lens.independent_lens (a := A) (b := B) (u := o.contactAverage w) (v := o.contactAverage v) opposite] with t indep
  simp only [o.cloud_double_pin w hw,o.cloud_double_pin v hv]
  exact indep

/-- El desplazamiento cuadrático transversal saca el clavo de todas las
rectas de una lista finita para el mismo parámetro pequeño. -/
theorem shifted_pin_off_axes {I : Type*} [Finite I] (axes : I → Lens.Vec)
    {m q : Lens.Vec} (L : Lens.Vec →ₗ[ℝ] ℝ) (nz : m≠0) (zero : L m=0) (pos : 0 < L q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, Lens.pin m q t ∉ Submodule.span ℝ {axes i} := by
  apply eventually_all.mpr
  intro i
  let line := Submodule.span ℝ {axes i}
  by_cases old : m ∈ line
  · obtain ⟨r,rep⟩ := Submodule.mem_span_singleton.mp old
    have nr : r ≠ 0 := fun h => nz (by simpa [h] using rep.symm)
    have kills : L (axes i) = 0 := by
      have e := (congrArg L rep).trans zero
      simp only [map_smul,smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left nr
    filter_upwards [self_mem_nhdsWithin] with t ht inside
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp inside
    change k • axes i = Lens.pin m q t at hk
    have eq := congrArg L hk
    simp only [Lens.pin,map_add,map_sub,map_smul,smul_eq_mul,kills,zero,mul_zero,zero_add,sub_zero] at eq
    exact (mul_pos (sq_pos_of_pos ht) pos).ne' eq.symm
  · have cont : ContinuousAt (Lens.pin m q) 0 := by unfold Lens.pin; fun_prop
    have openSet : IsOpen ((line : Set Lens.Vec)ᶜ) := line.closed_of_finiteDimensional.isOpen_compl
    have starts : Lens.pin m q 0 ∈ (line : Set Lens.Vec)ᶜ := by simpa [Lens.pin] using old
    exact (cont.eventually (openSet.mem_nhds starts)).filter_mono nhdsWithin_le_nhds

/-- El intermedio perturbado evita simultáneamente cualquier lista finita
de ejes que pase por el origen. En el eje antiguo la forma radial ya es
estricta para cada t positivo. Los demás se excluyen por continuidad. -/
theorem Occurrence.double_pin_off_axes {I : Type*} [Finite I] (axes : I → Lens.Vec)
    (three : ThreeConnected G.graph) (w : s.graph.edgeSet × Fin 2)
    {a b : Fin s.order} (ends : w.1.val=s(a,b)) :
    let X := coordinateMatrix (s.cornerPoint o.corners)
    let A := X (o.corners a)
    let B := X (o.corners b)
    (∀ z, 0 < outsideBundle G o.marks (o.midVertex w) z →
      0 < radialForm A B (coordinateMatrix (s.cloud G o.corners o.marks false 0) z)) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, coordinateMatrix (s.cloud G o.corners o.marks true t) (o.midVertex w) ∉
      Submodule.span ℝ {axes i} := by
  intro X A B side
  let m := Lens.middle A B
  let q := o.contactAverage w
  let L := radialForm A B
  have pos : 0 < L q := o.average_strict three w L side
  have zero : L m = 0 := by
    change Lens.volume (B-A) m m = 0
    simp [Lens.volume,Matrix.det_fin_three]
    ring
  have nz : m ≠ 0 := by
    intro h
    have eq : L q = 0 := by change Lens.volume (B-A) m q = 0; simp [h,Lens.volume,Matrix.det_fin_three]
    exact pos.ne' eq
  filter_upwards [shifted_pin_off_axes axes L nz zero pos] with t off i
  rw [o.cloud_double_pin w ends]
  exact off i

end PlanarWL.Article
