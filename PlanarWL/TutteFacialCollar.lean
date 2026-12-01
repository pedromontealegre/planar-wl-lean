import PlanarWL.TuttePolygonBand
import PlanarWL.FaryWoodPosition

/-! Inserción del anillo en una cara de un dibujo. El parámetro de la
banda se elige en la componente vacía, también para una cara cóncava. -/

namespace PlanarWL.Tutte.PolygonBand

open Set Filter PolygonSeparation Fary.Wood
open scoped Topology Classical
noncomputable section

variable {X : Type} [Fintype X] {n : ℕ} [NeZero n]
variable {J : SimpleGraph X} {c : ZMod n ↪ X} {p : X → Plane}

theorem scaled_width {t r w : ℝ} (ht : |t|<w) (hr : r∈Ioc (0:ℝ) 1) : |r*t|<w := by
  rw [abs_mul,abs_of_pos hr.1]
  exact ((mul_le_mul_of_nonneg_right hr.2 (abs_nonneg t)).trans_eq (one_mul _)).trans_lt ht

/-- La banda toca la cara prescrita cerca del punto medio de un lado.
La conexidad del polígono paralelo y de las trayectorias de sus puntos
sitúa todos los segmentos nuevos en esa misma componente. -/
theorem parallel_in_face (size : 3≤n) (rim : ∀ i, J.Adj (c i) (c (i+1)))
    (gp : GeneralPosition (p ∘ c)) {w : ℝ} (hw : 0<w) (good : Faithful (p ∘ c) w)
    {z : Plane} (off : z∉drawingTrace J p)
    (face : frontier (connectedComponentIn (drawingTrace J p)ᶜ z)=boundaryTrace p c) :
    ∃ t : ℝ, t≠0 ∧ |t|<w ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ y b, Layer (p ∘ c) (r*t) y b → y∉drawingTrace J p := by
  let u := p ∘ c
  let F := boundaryTrace u id
  let R := connectedComponentIn Fᶜ z
  let m := side u 0 (1/2)
  have inside : m∈F := by
    apply mem_iUnion.mpr ⟨0,?_⟩
    rw [segment_eq_image_lineMap]; exact ⟨1/2,by constructor <;> norm_num,rfl⟩
  have reg := chosen_region_of_cycle rim off face
  have border : m∈closure R := by
    have h : m∈frontier (connectedComponentIn (drawingTrace J p)ᶜ z) := face ▸ inside
    change m∈closure (connectedComponentIn (boundaryTrace p c)ᶜ z)
    rw [←reg.1]; exact h.1
  obtain ⟨x,⟨t,b,ht,layer⟩,inR⟩ := (mem_closure_iff_nhds.mp border _ (covers_midpoint size gp hw 0))
  have nz : t≠0 := by
    rintro rfl
    have on := layer_iff_on.mp ⟨b,layer⟩
    rw [show parallel u 0=u from funext (parallel_zero u)] at on
    exact connectedComponentIn_subset _ _ inR on
  have whole {A : Set Plane} (pre : IsPreconnected A) (avoid : A ⊆ Fᶜ)
      {pt : Plane} (on : pt∈A) (hit : pt∈R) : A⊆R := by
    rw [show R=connectedComponentIn Fᶜ pt from connectedComponentIn_eq hit]
    exact pre.subset_connectedComponentIn on avoid
  have ring : boundaryTrace (parallel u t) id⊆R := by
    apply whole (trace_connected (parallel u t)).isPreconnected _ (layer_iff_on.mp ⟨b,layer⟩) inR
    intro y hy
    obtain ⟨v,h⟩ := layer_iff_on.mpr hy
    exact layer_off good ht nz h
  refine ⟨t,nz,ht,?_⟩
  rintro r hr y b' ⟨i,h,hin,rfl,rfl⟩
  let f := fun a : ℝ => side (parallel u (a*t)) i h
  have cont : Continuous f := by unfold f side parallel; simp only [AffineMap.lineMap_apply_module]; fun_prop
  have lift (a : ℝ) : Layer u (a*t) (f a) (side u i h) := ⟨i,h,hin,rfl,rfl⟩
  have one : (1:ℝ)∈Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have start : f 1∈R := ring (layer_iff_on.mp ⟨_,by simpa using lift 1⟩)
  apply reg.2
  exact whole ((convex_Ioc (0:ℝ) 1).isPreconnected.image _ cont.continuousOn)
    (by rintro _ ⟨a,ha,rfl⟩; exact layer_off good (scaled_width ht ha) (mul_ne_zero ha.1.ne' nz) (lift a))
    (mem_image_of_mem f one) start (mem_image_of_mem f hr)

private def Site {A : Type*} (G : SimpleGraph A) (v : A → Plane) (z : Plane) (e : Sym2 A) : Prop :=
  (∃ x, v x=z ∧ s(x,x)=e) ∨ ∃ a b, G.Adj a b ∧ z∈openSegment ℝ (v a) (v b) ∧ s(a,b)=e

/-- El par no ordenado de los extremos identifica cada vértice o interior
de arista de un dibujo. En los vértices ambos extremos coinciden. -/
private theorem site_labels {A : Type*} [Nonempty A] {G : SimpleGraph A} {v : A → Plane} (draw : Drawing G v) :
    ∃ label : Plane → Sym2 A, (∀ x, label (v x)=s(x,x)) ∧
      ∀ a b, G.Adj a b → ∀ z∈openSegment ℝ (v a) (v b), label z=s(a,b) := by
  classical
  have uniq {z e f} (one : Site G v z e) (two : Site G v z f) : e=f := by
    rcases one with ⟨x,rfl,rfl⟩|⟨a,b,ab,on,rfl⟩
    · rcases two with ⟨y,eq,rfl⟩|⟨a,b,ab,on,rfl⟩
      · rw [draw.1 eq]
      · exact (no_vertex_in_edge draw ab x on).elim
    · rcases two with ⟨x,rfl,rfl⟩|⟨d,f,df,here,rfl⟩
      · exact (no_vertex_in_edge draw ab x on).elim
      · by_contra ne
        exact disjoint_left.mp (draw.2.2 _ _ _ _ ab df (fun h => ne (Sym2.eq_iff.mpr (Or.inl h)))
          (fun h => ne (Sym2.eq_iff.mpr (Or.inr h)))) on here
  letI : Nonempty (Sym2 A) := ⟨s(Classical.arbitrary A,Classical.arbitrary A)⟩
  let L (z : Plane) := Classical.epsilon (Site G v z)
  have val {z e} (meet : Site G v z e) : L z=e := uniq (Classical.epsilon_spec ⟨_,meet⟩) meet
  exact ⟨L,fun x => val (Or.inl ⟨x,rfl,rfl⟩),fun a b ab z on => val (Or.inr ⟨a,b,ab,on,rfl⟩)⟩

private theorem drawing_of_labels {A : Type*} {G : SimpleGraph A} {v : A → Plane} (L : Plane → Sym2 A)
    (vertex : ∀ x, L (v x)=s(x,x))
    (edge : ∀ a b, G.Adj a b → ∀ z∈openSegment ℝ (v a) (v b), L z=s(a,b)) : Drawing G v := by
  refine ⟨fun x y eq => ?_,?_,?_⟩
  · exact ((Sym2.eq_iff.mp ((vertex x).symm.trans ((congrArg L eq).trans (vertex y)))).elim And.left And.left)
  · intro a b x ab xa xb on
    rcases Sym2.eq_iff.mp ((vertex x).symm.trans (edge a b ab _ on)) with h|h
    · exact xa h.1
    · exact xb h.1
  · intro a b d f ab df direct reverse
    exact disjoint_left.mpr (fun z one two =>
      (Sym2.eq_iff.mp ((edge a b ab z one).symm.trans (edge d f df z two))).elim direct reverse)

private def Spoke (u : ZMod n → Plane) (t : ℝ) (z : Plane) (i : ZMod n) : Prop :=
  ∃ r∈Ioo (0:ℝ) 1, parallel u (r*t) i=z

theorem drawing_with_collar (size : 3≤n) (rim : ∀ i, J.Adj (c i) (c (i+1)))
    (draw : Drawing J p) (gp : GeneralPosition (p ∘ c))
    {z : Plane} (off : z∉drawingTrace J p)
    (face : frontier (connectedComponentIn (drawingTrace J p)ᶜ z)=boundaryTrace p c) :
    Planar (collarGraph J (polygonGraph n) c) := by
  classical
  let u := p ∘ c
  have cycle : Drawing (polygonGraph n) u := by
    apply restrict_drawing c _ draw
    rintro i j ⟨_,h|h⟩
    · exact h ▸ rim i
    · exact h ▸ (rim j).symm
  obtain ⟨w,hw,faithful⟩ := exists_width size gp cycle
  obtain ⟨t,nz,ht,clear⟩ := parallel_in_face size rim gp hw faithful off face
  have clearRing {z b : Plane} (on : Layer u t z b) : z∉drawingTrace J p :=
    clear 1 ⟨zero_lt_one,le_rfl⟩ z b (by simpa using on)
  letI : Nonempty X := ⟨c 0⟩
  obtain ⟨old,oldV,oldE⟩ := site_labels draw
  obtain ⟨new,newV,newE⟩ := site_labels cycle
  let L (z : Plane) : Sym2 (X ⊕ ZMod n) :=
    if z∈drawingTrace J p then (old z).map Sum.inl
    else if h : ∃ b, Layer u t z b then (new h.choose).map Sum.inr
    else let i := Classical.epsilon (Spoke u t z); s(Sum.inl (c i), Sum.inr i)
  have inner {z : Plane} (on : z∈drawingTrace J p) : L z=(old z).map Sum.inl := by simp [L,on]
  have outer {z b : Plane} (on : Layer u t z b) : L z=(new b).map Sum.inr := by
    have someBase : ∃ b, Layer u t z b := ⟨b,on⟩
    have eq := (faithful.unique ht ht someBase.choose_spec on).2
    simp only [L,if_neg (clearRing on),dif_pos someBase,eq]
  have spoke {z : Plane} {i : ZMod n} (on : Spoke u t z i) : L z=s(Sum.inl (c i), Sum.inr i) := by
    obtain ⟨r,hr,rfl⟩ := on
    have hi : r∈Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
    have light := vertex_layer u i (r*t)
    have width := scaled_width ht hi
    have diff : r*t≠t := fun eq => hr.2.ne ((mul_eq_right₀ nz).mp eq)
    have no : ¬∃ b, Layer u t (parallel u (r*t) i) b := by
      rintro ⟨b,h⟩; exact diff (faithful.unique width ht light h).1
    let pick := Classical.epsilon (Spoke u t (parallel u (r*t) i))
    obtain ⟨s,hs,eq⟩ : Spoke u t (parallel u (r*t) i) pick := Classical.epsilon_spec ⟨i,r,hr,rfl⟩
    have id : pick=i := cycle.1 (faithful.unique (scaled_width ht ⟨hs.1,hs.2.le⟩) width
      (eq ▸ vertex_layer u pick (s*t)) light).2
    simp only [L,if_neg (clear _ hi _ _ light),dif_neg no]
    change s(Sum.inl (c pick),Sum.inr pick)=_
    rw [id]
  let P := Sum.elim p (parallel u t)
  refine ⟨P,drawing_of_labels L ?_ ?_⟩
  · rintro (x|i)
    · change L (p x)=_; rw [inner (Or.inl ⟨x,rfl⟩),oldV,Sym2.map_pair_eq]
    · change L (parallel u t i)=_; rw [outer (vertex_layer u i t),newV,Sym2.map_pair_eq]
  have radial (i : ZMod n) {z : Plane} (h : z∈openSegment ℝ (p (c i)) (parallel u t i)) :
      L z=s(Sum.inl (c i),Sum.inr i) := by
    rw [openSegment_eq_image'] at h
    obtain ⟨r,hr,rfl⟩ := h
    apply spoke
    exact ⟨r,hr,by simp [parallel,u,smul_smul]⟩
  have sideLabel (i : ZMod n) {z : Plane} (h : z∈openSegment ℝ (parallel u t i) (parallel u t (i+1))) :
      L z=s(Sum.inr i,Sum.inr (i+1)) := by
    rw [openSegment_eq_image_lineMap] at h
    obtain ⟨k,hk,rfl⟩ := h
    have on : Layer u t (side (parallel u t) i k) (side u i k) := ⟨i,k,⟨hk.1.le,hk.2.le⟩,rfl,rfl⟩
    have edge : side u i k∈openSegment ℝ (u i) (u (i+1)) := by
      rw [openSegment_eq_image_lineMap]; exact ⟨k,hk,rfl⟩
    exact (outer on).trans (by rw [newE _ _ (step_adj size i) _ edge,Sym2.map_pair_eq])
  rintro (a|i) (b|j) e z h
  · have ab : J.Adj a b := e
    rw [inner (Or.inr ⟨a,b,ab,openSegment_subset_segment ℝ _ _ h⟩),oldE a b ab z h,Sym2.map_pair_eq]
  · obtain rfl : a=c j := e
    exact radial j h
  · obtain rfl : b=c i := e
    rw [Sym2.eq_swap]
    apply radial i
    rwa [openSegment_symm]
  · rcases (show (polygonGraph n).Adj i j from e).2 with h'|h'
    · subst j; exact sideLabel i h
    · subst i; exact (sideLabel j (z:=z) (by rwa [openSegment_symm])).trans Sym2.eq_swap

end
end PlanarWL.Tutte.PolygonBand
