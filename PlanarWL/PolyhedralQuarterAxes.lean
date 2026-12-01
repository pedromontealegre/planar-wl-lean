import PlanarWL.PolyhedralAxisModels

/-! Las seis esquinas sobre los ejes de orden cuatro del octaedro y del
dodecaedro rómbico. Su marca se recupera del grado en la relación de
aristas del núcleo. La media vuelta conserva la fila real de 2-WL. -/

namespace PlanarWL.Article

open Core Core.AxisData Submodule
open scoped Classical InnerProductSpace

def quarterIndex : (s : Solid) → SignedAxis → Fin s.order
  | .octahedron, (i,b) => if b then ![3,5,4] i else ![0,2,1] i
  | .rhombicDodecahedron, (i,b) => if b then ![13,12,11] i else ![8,9,10] i
  | _, _ => 0

private def quarterRadius (s : Solid) : ℤ := if s=.rhombicDodecahedron then 4 else 1
private def quarterHeight (s : Solid) : ℝ := quarterRadius s

private def signedVector (k : ℤ) (x : SignedAxis) : ExactPoint :=
  let z : ℤ := if x.2 then k else -k
  ((if x.1=0 then z else 0,0),(if x.1=1 then z else 0,0),(if x.1=2 then z else 0,0))

private theorem quarter_table {s : Solid} (kind : s=.octahedron ∨ s=.rhombicDodecahedron) :
    Function.Injective (quarterIndex s) ∧ ∀ i, (FourCorner s i ↔ ∃ z, quarterIndex s z=i) := by
  rcases kind with rfl|rfl <;> exact ⟨by decide,by decide⟩

private theorem quarter_coords {s : Solid} (kind : s=.octahedron ∨ s=.rhombicDodecahedron) (x : SignedAxis) :
    point (s.coords (quarterIndex s x))=axisPosition (quarterHeight s) x := by
  have certificate : ∀ z, s.coords (quarterIndex s z)=signedVector (quarterRadius s) z := by
    rcases kind with rfl|rfl <;> decide
  rw [certificate]
  obtain ⟨i,b⟩ := x
  fin_cases i <;> cases b <;> norm_num [axisPosition,axisSign,quarterHeight,signedVector,point,eval,Fin.ext_iff]

private theorem axis_line {x y : SignedAxis} (h : ℝ) (same : x.1=y.1) :
    ∃ r : ℝ, r • euclideanPoint (axisPosition h x)=euclideanPoint (axisPosition h y) := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  dsimp at same
  subst j
  by_cases signs : b=c
  · subst c
    exact ⟨1,one_smul _ _⟩
  refine ⟨-1,?_⟩
  fin_cases i <;> cases b <;> cases c
  all_goals first
    | exact (signs rfl).elim
    | ext k; fin_cases k <;> simp [axisPosition,axisSign,euclideanPoint,Fin.ext_iff]

private theorem half_on_signed (h : ℝ) (x y : SignedAxis) :
    (span ℝ {euclideanPoint (axisPosition h x)}).reflection (euclideanPoint (axisPosition h y)) =
      euclideanPoint (axisPosition h (halfImage x y)) := by
  by_cases same : x.1=y.1
  · rw [halfImage,if_pos same]
    exact Submodule.reflection_mem_subspace_eq_self (mem_span_singleton.mpr (axis_line h same))
  · rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg]
    · obtain ⟨i,b⟩ := y
      simp only [halfImage,if_neg same]
      fin_cases i <;> cases b <;> ext j <;> fin_cases j <;> simp [axisPosition,axisSign,euclideanPoint]
    · apply mem_orthogonal_singleton_iff_inner_right.mpr
      rw [euclideanPoint_inner,axisPosition_dot]
      simp [axisDot,same]

variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}
local notation "K" => subdivision s.graph 0

private theorem core_degree_agrees (o : Occurrence G K) {i j : Fin s.order}
    (color : profile G (o.corners i) (o.corners i)=profile G (o.corners j) (o.corners j)) :
    (s.neighbors i).card=(s.neighbors j).card := by
  have marks := polyhedral_marks s 0 o
  apply congrArg Prod.fst (signature_agrees (G:=G) s.neighbors o.corners o.cornerEdge ?_ 0 color)
  intro t v
  constructor
  · intro hit
    obtain ⟨a,b,ab,same⟩ := hit
    have diag := profile_right_endpoint same
    obtain ⟨l,hl⟩ := (marks.1 v).mp (diag ▸ (marks.1 _).mpr (Set.mem_range_self b))
    subst v
    exact ⟨l,(o.cornerEdge_iff marks t l).mpr ⟨a,b,ab,same⟩,rfl⟩
  · rintro ⟨b,ab,rfl⟩
    exact (o.cornerEdge_iff marks t b).mp ab

def axialAnchor (o : Occurrence G K) : V := o.corners (quarterIndex s (0,true))

theorem arc_of_four_corners (o : Occurrence G K) (active : s.usesCornerPaths=false)
    (izm : IzmestievPolarVolume)
    (inject : Function.Injective (s.cloud G o.corners o.marks false 0))
    (nz : ∀ x, s.cloud G o.corners o.marks false 0 x≠0)
    (noMirror : ¬MirrorPatch G (s.cloud G o.corners o.marks false 0))
    {i j : Fin s.order} (first : FourCorner s i) (last : FourCorner s j) :
    FrameArc G (s.cloud G o.corners o.marks false 0) (axialAnchor o) (o.corners i) (o.corners j) := by
  let P := s.cloud G o.corners o.marks false 0
  have tab := quarter_table first.1
  obtain ⟨x,rfl⟩ := (tab.2 i).mp first
  obtain ⟨y,rfl⟩ := (tab.2 j).mp last
  let corner := (⟨quarterIndex s,tab.1⟩ : SignedAxis ↪ _).trans o.corners
  let h := quarterHeight s
  let a : SignedAxis := (0,true)
  have coords (z : SignedAxis) : P (corner z)=axisPosition h z :=
    (o.cloud_corner false 0 _).trans (quarter_coords first.1 z)
  have tag (v : V) : (∃ z, profile G (corner z) (corner z)=profile G v v) ↔ v∈Set.range corner := by
    constructor
    · rintro ⟨z,same⟩
      have marks := polyhedral_marks s 0 o
      obtain ⟨j,atJ⟩ := (marks.1 v).mp (same ▸ (marks.1 _).mpr (Set.mem_range_self (quarterIndex s z)))
      subst v
      have degree := core_degree_agrees o same
      obtain ⟨u,hu⟩ := (tab.2 j).mp ⟨first.1,degree ▸ ((tab.2 _).mpr ⟨z,rfl⟩).2⟩
      exact ⟨u,congrArg o.corners hu⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
  change FrameArc G P (corner a) (corner x) (corner y)
  by_cases par : a.1=x.1
  · have line := axis_line h par
    simp only [←coords] at line
    obtain ⟨r,eq⟩ := line
    exact .reverse (.column (.step .root (Or.inl ⟨nz _,(minor_of_scaled eq).1⟩)) _)
  have checked := (checked_latitudes s active).1 (quarterIndex s x)
  obtain ⟨off,count⟩ := checked
  rw [if_pos first] at count
  have ring : AxisRing s (euclideanPoint (P (corner x))) 4 := by
    change AxisRing s (euclideanPoint (s.cloud G o.corners o.marks false 0 (o.corners (quarterIndex s x)))) 4
    rw [o.cloud_corner,←count]
    exact ring_of_parallel _ _ _ off
  obtain ⟨σ,_,row,moves⟩ := row_half_turn_of_four o izm false 0 inject (corner x) (nz _) noMirror ring
  apply frameArc_of_two_axes_of_half corner h (by unfold h quarterHeight quarterRadius; split <;> norm_num) coords
    (fun color => ∃ z : SignedAxis, profile G (corner z) (corner z)=color) tag a x y par .root
  intro z
  have effect := moves (corner z)
  change (span ℝ {euclideanPoint (P (corner x))}).reflection (euclideanPoint (P (corner z)))=
    euclideanPoint (P (σ (corner z))) at effect
  rw [coords,coords,half_on_signed,←coords] at effect
  have image : corner (halfImage x z)=σ (corner z) := inject (Prod.ext (congrArg (fun v : Euclidean3 => v 0) effect)
    (Prod.ext (congrArg (fun v : Euclidean3 => v 1) effect) (congrArg (fun v : Euclidean3 => v 2) effect)))
  rw [image]
  exact (row (corner z)).symm

end PlanarWL.Article
