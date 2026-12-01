import PlanarWL.RingConstruction
import PlanarWL.PatchCycle

/-! Cada parche del anillo toca al menos un intermedio. Los dos bloques
llenos de la traza proporcionan ramas conexas que tocan todas las esquinas. -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} (d : RingContours o)

private def RingContours.sideSet (s : Bool) : Set V :=
  {v | (∃ i, d.pin s i = v) ∨ ∃ i j, i ≠ j ∧
    v ∈ contactBranch G.graph (markedSet G o.marks.skeleton) (d.pin s i) (d.pin s j)}

private theorem RingContours.side_pin (s : Bool) (i : ZMod n) : d.pin s i ∈ d.sideSet s := Or.inl ⟨i,rfl⟩

private theorem RingContours.side_on {s : Bool} {v : V} (h : v ∈ d.sideSet s) (on : v ∈ markedSet G o.marks.skeleton) :
    ∃ i, d.pin s i=v := by
  rcases h with pin | ⟨i,j,_,branch⟩
  · exact pin
  · exact ⟨i,(contactBranch_pin on branch).symm⟩

private theorem RingContours.side_near (s : Bool) {z : {v // v ∉ markedSet G o.marks.skeleton}}
    (h : z.val ∈ d.sideSet s) (marks : o.matchesSubdivision o.marks) :
    ∃ i j, i ≠ j ∧ d.pin s i ∈ contacts G.graph (patchSet G.graph _ z) ∧
      d.pin s j ∈ contacts G.graph (patchSet G.graph _ z) := by
  have off (i : ZMod n) : z.val ≠ d.pin s i := fun eq => z.property (eq ▸ (Or.inr (o.middle_at marks _) : d.pin s i ∈ markedSet G o.marks.skeleton))
  rcases h with ⟨i,h⟩ | ⟨i,j,diff,branch⟩
  · exact (off i h.symm).elim
  · obtain ⟨_,hi,hj⟩ := branch.resolve_left (off i)
    exact ⟨i,j,diff,hi,hj⟩

private theorem RingContours.side_connected (s : Bool) (marks : o.matchesSubdivision o.marks)
    (fills : ∀ i j, ringClass G o.marks (d.pin s i) (d.pin s j)) :
    (G.graph.induce (d.sideSet s)).Connected := by
  let F := markedSet G o.marks.skeleton
  let A := d.sideSet s
  let J := G.graph.induce A
  let atPin (i : ZMod n) : A := ⟨d.pin s i,d.side_pin s i⟩
  have reach {v : V} (walk : ringClass G o.marks (d.pin s 0) v) : ∃ hv : v ∈ A, J.Reachable (atPin 0) ⟨v,hv⟩ := by
    induction walk with
    | refl => exact ⟨d.side_pin s 0,.refl _⟩
    | @tail x y prior link ih =>
      obtain ⟨i,rfl⟩ := (d.walk marks prior).1
      obtain ⟨j,rfl⟩ := (d.walk marks (prior.tail link)).1
      obtain ⟨_,path⟩ := ih
      have data := (o.ring_link_iff marks _ _).mp link
      have diff : i ≠ j := fun eq => data.1.2.2.1 (congrArg (d.pin s) eq)
      let B := contactBranch G.graph F (d.pin s i) (d.pin s j)
      have sub : B ⊆ A := fun _ h => Or.inr ⟨i,j,diff,h⟩
      obtain ⟨u,hu,edge⟩ := contactBranch_edge data.1
      let into := G.graph.induceHomOfLE sub
      have within := (contactBranch_connected (J := G.graph) (S := F) (d.pin s i) (d.pin s j)).preconnected
        (⟨d.pin s i,Or.inl rfl⟩ : B) ⟨u,hu⟩
      have last : J.Adj (into ⟨u,hu⟩) (atPin j) := edge
      exact ⟨d.side_pin s j,path.trans ((within.map into.toHom).trans last.reachable)⟩
  have reaches (i : ZMod n) : J.Reachable (atPin 0) (atPin i) := (reach (fills 0 i)).choose_spec
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨atPin 0,fun z => ?_⟩
  rcases z.property with ⟨i,h⟩ | ⟨i,j,ne,h⟩
  · exact (show atPin i=z from Subtype.ext h) ▸ reaches i
  · let B := contactBranch G.graph F (d.pin s i) (d.pin s j)
    let inc := G.graph.induceHomOfLE (show B ⊆ A from fun _ h => Or.inr ⟨i,j,ne,h⟩)
    have path := (contactBranch_connected (J := G.graph) (S := F) (d.pin s i) (d.pin s j)).preconnected
      (⟨_,Or.inl rfl⟩ : B) ⟨z.val,h⟩
    exact (reaches i).trans (path.map inc.toHom)

private theorem RingContours.sides_disjoint (faces : d.patch_faces) (marks : o.matchesSubdivision o.marks) :
    Disjoint (d.sideSet false) (d.sideSet true) := by
  apply Set.disjoint_left.mpr
  intro z h g
  by_cases on : z ∈ markedSet G o.marks.skeleton
  · obtain ⟨i,hi⟩ := d.side_on h on
    obtain ⟨j,hj⟩ := d.side_on g on
    exact Bool.noConfusion (congrArg Prod.fst (d.pin_inj (hi.trans hj.symm)))
  · let v : {z // z ∉ markedSet G o.marks.skeleton} := ⟨z,on⟩
    obtain ⟨i,j,ne,hi,hj⟩ := d.side_near false (z := v) h marks
    obtain ⟨k,_,_,hk,_⟩ := d.side_near true (z := v) g marks
    rcases faces v with ⟨a,side⟩ | ⟨a,order,_⟩
    · exact Bool.noConfusion ((side _ _ hi).trans (side _ _ hk).symm)
    · exact ne ((order _ _ hi).trans (order _ _ hj).symm)

/-- La componente sin intermedios daría un tercer conjunto conexo que
toca tres ramas ya tocadas por ambos bloques, es decir un menor K₃,₃. -/
theorem RingContours.patch_touches_middle (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (size : 3 ≤ n) (faces : d.patch_faces)
    (exclude : ¬ HasK33ContactModel G.graph) (v : {z // z ∉ markedSet G o.marks.skeleton}) :
    ∃ s i, d.pin s i ∈ contacts G.graph (patchSet G.graph _ v) := by
  classical
  let marks := ring_marks n size o
  let F := markedSet G o.marks.skeleton
  let C := patchSet G.graph F v
  let T := contacts G.graph C
  obtain ⟨x,y,ne,link⟩ := d.has_link euler planar three marks size faces
  have fills (s : Bool) (i j : ZMod n) := (d.classes marks size ⟨x,y,ne,link⟩ s s i j).mpr rfl
  apply Classical.byContradiction
  intro no
  have missing (s : Bool) (i : ZMod n) : d.pin s i ∉ T := fun h => no ⟨s,i,h⟩
  have midF (s : Bool) (i : ZMod n) : d.pin s i ∈ F := Or.inr (o.middle_at marks _)
  have sideC (s : Bool) : Disjoint (d.sideSet s) C := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨off,path⟩
    obtain ⟨i,j,_,hit,_⟩ := d.side_near s (z := ⟨z,off⟩) hz marks
    apply missing s i
    change d.pin s i ∈ contacts G.graph (patchSet G.graph F v)
    rw [patch_of_reachable (J := G.graph) path]
    exact hit
  have card := three_contacts three (show C.Nonempty from ⟨v,v.property,.refl _⟩)
    (fun h => h.choose (midF true 0) : d.pin true 0 ∉ C) (missing true 0)
  have corner (z : V) (h : z ∈ T) : ∃ j, o.ringCorner j = z := by
    have on := patch_contacts_subset v h
    refine (o.ring_marked marks z).mp ((show o.marks.corner _ ∨ o.marks.middle _ from on).resolve_right ?_)
    rintro mid
    obtain ⟨s,i,rfl⟩ := (d.is_mid marks _).mp mid
    exact missing s i h
  have facesHit (s : Bool) (j : ZMod n) : o.ringCorner j ∈ contacts G.graph (d.sideSet s) := by
    have on : o.ringCorner j ∈ F := Or.inl ((o.ring_marked marks _).mpr ⟨j,rfl⟩)
    refine ⟨fun h => ?_,d.pin s j,d.side_pin s j,?_⟩
    · obtain ⟨i,eq⟩ := d.side_on h on
      exact o.mid_off (d.mid (s,i)) _ eq
    · exact names_are_edges o.edge ((marks.2.2 _ _).mpr (d.endpoints s j ▸ Sym2.mem_mk_left ..))
  apply exclude
  refine ⟨d.sideSet false,d.sideSet true,C,T.toFinite.toFinset,d.side_connected false marks (fills false),
    d.side_connected true marks (fills true),patchSet_connected v,d.sides_disjoint faces marks,
    sideC false,sideC true,card,?_⟩
  intro z hz
  have h := (Set.Finite.mem_toFinset _).mp hz
  obtain ⟨j,rfl⟩ := corner z h
  exact ⟨facesHit false j,facesHit true j,h⟩

/-- La proyección vertical distingue puntos interiores de los dos contornos
grandes. Un contacto de peso positivo en un intermedio da la desigualdad estricta. -/
def RingContours.onSide (s : Bool) (x : V) : Prop :=
  ∀ u i, 0 < boundaryWeights G (markedSet G o.marks.skeleton) x (d.pin u i) → u=s

theorem RingContours.strict_height (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (size : 3 ≤ n) (faces : d.patch_faces)
    (exclude : ¬ HasK33ContactModel G.graph) (s : Bool) {x : V} (side : d.onSide s x)
    (away : x ∉ Set.range o.ringCorner) {t : ℝ} (pos : 0 < t) :
    let z := harmonicPlacement G (markedSet G o.marks.skeleton) (ringHeight G o.marks d.sign t) x
    if s then 0 < z else z < 0 := by
  classical
  let marks := ring_marks n size o
  let F := markedSet G o.marks.skeleton
  let w := boundaryWeights G F x
  let sign : ℝ := if s then 1 else -1
  have nonneg (u : V) : 0 ≤ w u := hitLimit_nonneg (transition_stochastic G) _ _ _ _
  have one : ∃ k i, 0 < w (d.pin k i) := by
    by_cases on : x ∈ F
    · have mid := (show o.marks.corner _ ∨ o.marks.middle _ from on).resolve_left (away ∘ (o.ring_marked marks x).mp)
      obtain ⟨k,i,rfl⟩ := (d.is_mid marks x).mp mid
      exact ⟨k,i,by change 0 < hitLimit _ _ _ _ _; rw [hitLimit_boundary_value G _ _ _ (Or.inl on)]; simp [indicator,on]⟩
    · let v : {z // z ∉ F} := ⟨x,on⟩
      obtain ⟨k,i,h⟩ := d.patch_touches_middle euler planar three size faces exclude v
      exact ⟨k,i,(hit_pos_iff_patch_contact G v _).mpr h⟩
  let term (u : V) := w u * ringHeight G o.marks d.sign t u
  have value {k i} (h : 0 < w (d.pin k i)) : sign * term (d.pin k i) = w (d.pin k i) * t := by
    have sk := side k i h
    subst s
    have marked := o.middle_at marks (d.mid (k,i))
    change o.marks.middle (profile G (d.pin k i) (d.pin k i)) at marked
    simp only [term,ringHeight,marked,if_true,d.sign_at,sign]
    cases k <;> simp
  have nn (u : V) : 0 ≤ sign * term u := by
    by_cases positive : 0 < w u
    · by_cases mid : o.marks.middle (profile G u u)
      · obtain ⟨k,i,rfl⟩ := (d.is_mid marks _).mp mid
        exact value positive ▸ (mul_nonneg (nonneg _) pos.le)
      · simp [term,ringHeight,mid]
    · simp [term,le_antisymm (le_of_not_gt positive) (nonneg u)]
  obtain ⟨k,i,hi⟩ := one
  have sum := Finset.sum_pos' (s := (Finset.univ : Finset V)) (fun u _ => nn u)
    ⟨d.pin k i,Finset.mem_univ _,(value hi).symm ▸ mul_pos hi pos⟩
  rw [← Finset.mul_sum] at sum
  change (if s then 0 < ∑ u, term u else (∑ u, term u) < 0)
  cases s <;> simpa [sign] using sum

/-- Un cuadrángulo lente da dibujos locales de Tutte. Toda componente omite
al menos un intermedio, por lo que las filas de primer impacto son distintas. -/
theorem RingContours.rows (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    (tutte : Tutte.RegularDiskTutte) (size : 3 ≤ n) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph)
    (faces : d.patch_faces) : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton)) := by
  let marks := ring_marks n size o
  let i : ZMod n := 0
  have edge := (cycle_neighbors_mod size i (i+1)).mpr (Or.inr rfl)
  have diff : i ≠ i+1 := fun eq => edge.ne ((congrArg (ZMod.finEquiv n).symm eq).symm)
  let a := o.ringCorner i
  let b := o.ringCorner (i+1)
  let u := d.pin true i
  let v := d.pin false i
  have ab : a ≠ b := o.ringCorner.injective.ne diff
  have uv : u ≠ v := fun eq => Bool.noConfusion (congrArg Prod.fst (d.pin_inj eq))
  have midOff (s : Bool) (j : ZMod n) : d.pin s i ≠ o.ringCorner j := o.mid_off _ _
  have ua := midOff true i; have ub := midOff true (i+1)
  have va := midOff false i; have vb := midOff false (i+1)
  change u ≠ a at ua; change u ≠ b at ub; change v ≠ a at va; change v ≠ b at vb
  let quad : Fin 4 → V := ![a,u,b,v]
  have inject : Function.Injective quad := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [quad,ne_comm]
  let c : ZMod 4 ↪ V := ⟨quad,inject⟩
  have left (s : Bool) : G.graph.Adj (d.pin s i) a :=
    names_are_edges o.edge ((marks.2.2 _ _).mpr (d.endpoints s i ▸ Sym2.mem_mk_left ..))
  have right (s : Bool) : G.graph.Adj (d.pin s i) b :=
    names_are_edges o.edge ((marks.2.2 _ _).mpr (d.endpoints s i ▸ Sym2.mem_mk_right ..))
  have steps (j : ZMod 4) : G.graph.Adj (c j) (c (j+1)) := by
    fin_cases j
    · exact (left true).symm
    · exact right true
    · exact (right false).symm
    · exact left false
  have mid (s : Bool) (j : ZMod n) : d.pin s j ∈ markedSet G o.marks.skeleton := Or.inr (o.middle_at marks _)
  have corner (j : ZMod n) : o.ringCorner j ∈ markedSet G o.marks.skeleton :=
    Or.inl ((o.ring_marked marks _).mpr ⟨j,rfl⟩)
  apply boundaryWeights_injective three exclude
  · intro x
    rcases faces x with ⟨s,h⟩ | ⟨k,h,_⟩
    · exact ⟨d.pin (!s) i,mid _ _,fun ht => (Bool.not_eq_self s).mp (h _ _ ht)⟩
    · by_cases same : i=k
      · exact ⟨d.pin true (i+1),mid _ _,fun ht => diff (same.trans (h _ _ ht).symm)⟩
      · exact ⟨d.pin true i,mid _ _,fun ht => same (h _ _ ht)⟩
  · apply Tutte.patch_drawings_of_cycle jordan fary tutte planar three c (by decide) steps
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact corner i
    · exact mid true i
    · exact corner (i+1)
    · exact mid false i

end PlanarWL.Article
