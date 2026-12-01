import PlanarWL.FaryStraightening
import Mathlib.Data.Finset.Sort

/-! Subdivisión ordenada de una arista poligonal. Los cortes se escogen
en el parámetro del segmento original, incluidos sus dos extremos. -/

namespace PlanarWL.Tutte.Fary

open Set
open PolygonSeparation (Plane)
noncomputable section

/-- Dos cortes consecutivos de una subdivisión finita del intervalo. -/
def Consecutive (s : Finset ℝ) (l r : ℝ) : Prop :=
  l ∈ s ∧ r ∈ s ∧ l < r ∧ ∀ t ∈ s, t ∉ Ioo l r

/-- La subdivisión usa parámetros del segmento original. Además de la
cobertura, conserva los extremos de cada tramo. -/
structure EdgeCuts (f : Plane → Plane) (x y : Plane) where
  cuts : Finset ℝ
  zero : 0 ∈ cuts
  one : 1 ∈ cuts
  unit : ∀ t ∈ cuts, t ∈ Icc 0 1
  straight : ∀ l r, Consecutive cuts l r →
    let a := AffineMap.lineMap x y l
    let b := AffineMap.lineMap x y r
    f '' segment ℝ a b = segment ℝ (f a) (f b)

private theorem interval_partition {s : Finset ℝ} (zero : 0 ∈ s) (one : 1 ∈ s)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    t ∈ s ∨ ∃ l r, Consecutive s l r ∧ t ∈ Ioo l r := by
  classical
  by_cases hit : t ∈ s
  · exact Or.inl hit
  right
  let lower := s.filter (· ≤ t)
  let upper := s.filter (t ≤ ·)
  have lo : lower.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,ht.1⟩⟩
  have hi : upper.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨one,ht.2⟩⟩
  let l := lower.max' lo
  let r := upper.min' hi
  have hl := Finset.mem_filter.mp (lower.max'_mem lo)
  have hr := Finset.mem_filter.mp (upper.min'_mem hi)
  have lt : l < t := lt_of_le_of_ne hl.2 (fun e => hit (e ▸ hl.1))
  have gt : t < r := lt_of_le_of_ne hr.2 (fun e => hit (e.symm ▸ hr.1))
  refine ⟨l,r,⟨hl.1,hr.1,lt.trans gt,?_⟩,lt,gt⟩
  intro u hu between
  rcases le_total u t with h|h
  · exact (not_le_of_gt between.1) (Finset.le_max' lower u (Finset.mem_filter.mpr ⟨hu,h⟩))
  · exact (not_le_of_gt between.2) (Finset.min'_le upper u (Finset.mem_filter.mpr ⟨hu,h⟩))

theorem EdgeCuts.cover {f : Plane → Plane} {x y : Plane} (d : EdgeCuts f x y)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    t ∈ d.cuts ∨ ∃ l r, Consecutive d.cuts l r ∧ t ∈ Ioo l r :=
  interval_partition d.zero d.one ht

/-- Una aplicación continua e inyectiva del segmento es un homeomorfismo
sobre su imagen. Así, la preimagen de cada tramo recto contenido en la
imagen es un intervalo cerrado de parámetros. -/
private theorem segment_preimage {g : ℝ → Plane} (cont : ContinuousOn g (Icc 0 1))
    (inj : InjOn g (Icc 0 1)) {a b : Plane} (whole : segment ℝ a b ⊆ g '' Icc 0 1) :
    ∃ l r, l ∈ Icc (0:ℝ) 1 ∧ r ∈ Icc (0:ℝ) 1 ∧
      Icc 0 1 ∩ g ⁻¹' segment ℝ a b = Icc l r := by
  let D := Icc (0:ℝ) 1 ∩ g ⁻¹' segment ℝ a b
  have emb : Topology.IsClosedEmbedding (fun t : Icc (0:ℝ) 1 => g t) :=
    (continuousOn_iff_continuous_restrict.mp cont).isClosedEmbedding (inj.injective)
  have image : (fun t : Icc (0:ℝ) 1 => g t) '' (Subtype.val ⁻¹' D) = segment ℝ a b := by
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht.2
    · intro hw
      obtain ⟨t,ht,rfl⟩ := whole hw
      exact ⟨⟨t,ht⟩,⟨ht,hw⟩,rfl⟩
  have img : Subtype.val '' (Subtype.val ⁻¹' D : Set (Icc (0:ℝ) 1)) = D :=
    (Subtype.image_preimage_coe _ _).trans (inter_eq_right.mpr (fun _ h => h.1))
  have pre := emb.isEmbedding.isInducing.isPreconnected_image.mp
    (image.symm ▸ (convex_segment a b (𝕜 := ℝ)).isPreconnected)
  have compact : IsCompact D := by
    rw [←img]
    apply IsCompact.image _ continuous_subtype_val
    have eq : (Subtype.val ⁻¹' D : Set (Icc (0:ℝ) 1)) =
        (fun t : Icc (0:ℝ) 1 => g t) ⁻¹' segment ℝ a b := by
      ext t; exact ⟨And.right,fun h => ⟨t.property,h⟩⟩
    rw [eq]
    exact ((PolygonSeparation.closed_segment a b).preimage cont.restrict).isCompact
  obtain ⟨t,ht,eq⟩ := whole (left_mem_segment ℝ a b)
  have conn : IsConnected D := ⟨⟨t,ht,eq.symm ▸ left_mem_segment ℝ a b⟩,img ▸ pre.image _ continuous_subtype_val.continuousOn⟩
  exact ⟨_,_,(compact.sInf_mem conn.nonempty).1,(compact.sSup_mem conn.nonempty).1,
    eq_Icc_of_connected_compact conn compact⟩

private theorem straight_subinterval {g : ℝ → Plane} (cont : ContinuousOn g (Icc 0 1))
    (inj : InjOn g (Icc 0 1)) {a b : Plane} {l r : ℝ} (lr : l < r)
    (unit : Icc l r ⊆ Icc 0 1) (sub : g '' Icc l r ⊆ segment ℝ a b) :
    g '' Icc l r = segment ℝ (g l) (g r) := by
  have left := sub (mem_image_of_mem g (left_mem_Icc.mpr lr.le))
  have right := sub (mem_image_of_mem g (right_mem_Icc.mpr lr.le))
  by_cases same : a = b
  · subst b
    simp only [segment_same,mem_singleton_iff] at left right
    exact False.elim (lr.ne (inj (unit (left_mem_Icc.mpr lr.le)) (unit (right_mem_Icc.mpr lr.le))
      (left.trans right.symm)))
  let line := AffineMap.lineMap (k := ℝ) a b
  let coord (z : Plane) : ℝ := if a.1 = b.1 then (z.2-a.2)/(b.2-a.2) else (z.1-a.1)/(b.1-a.1)
  have inv (t : ℝ) : coord (line t) = t := by
    dsimp [coord,line,AffineMap.lineMap_apply_module]
    split_ifs with h
    · have d : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun e => same (Prod.ext h e.symm))
      simp only [AffineMap.lineMap_apply_module,smul_eq_mul]; field_simp; ring
    · simp only [AffineMap.lineMap_apply_module,smul_eq_mul]; field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
  have back {z : Plane} (hz : z ∈ segment ℝ a b) : line (coord z) = z := by
    obtain ⟨t,_,rfl⟩ := (segment_eq_image_lineMap ℝ a b) ▸ hz
    rw [inv]
  have cinv : Continuous coord := by unfold coord; split <;> fun_prop
  let k := coord ∘ g
  have ic : ContinuousOn k (Icc l r) := cinv.comp_continuousOn (cont.mono unit)
  have ki : InjOn k (Icc l r) := by
    intro u hu v hv eq
    apply inj (unit hu) (unit hv)
    rw [←back (sub (mem_image_of_mem _ hu)),←back (sub (mem_image_of_mem _ hv))]
    exact congrArg line eq
  have hl := left_mem_Icc.mpr lr.le
  have hr := right_mem_Icc.mpr lr.le
  have eq : k '' Icc l r = segment ℝ (k l) (k r) := by
    rw [segment_eq_uIcc]
    have ivt := intermediate_value_uIcc (f := k) (a := l) (b := r) (by simpa only [uIcc_of_le lr.le] using ic)
    rw [uIcc_of_le lr.le] at ivt
    apply Subset.antisymm _ ivt
    rintro _ ⟨t,ht,rfl⟩
    rcases ic.strictMonoOn_of_injOn_Icc' lr.le ki with inc|dec
    · exact mem_uIcc_of_le (inc.monotoneOn hl ht ht.1) (inc.monotoneOn ht hr ht.2)
    · exact mem_uIcc_of_ge (dec.antitoneOn ht hr ht.2) (dec.antitoneOn hl ht ht.1)
  calc
    g '' Icc l r = line '' (k '' Icc l r) := by
      rw [image_image]; exact image_congr (fun t ht => (back (sub (mem_image_of_mem _ ht))).symm)
    _ = _ := by rw [eq,image_segment]; exact congrArg₂ (segment ℝ) (back left) (back right)

/-- Una arista simple dada como unión finita de segmentos admite cortes
consecutivos que trazan esos segmentos en el orden del arco original. -/
theorem edgeCuts_of_polygonal {ι : Type*} [Finite ι] {f : Plane → Plane} {x y : Plane}
    (xy : x ≠ y) (cont : ContinuousOn f (segment ℝ x y)) (inj : InjOn f (segment ℝ x y))
    (parts : ι → Set Plane) (cover : f '' segment ℝ x y = ⋃ i, parts i)
    (pieces : ∀ i, parts i = ∅ ∨ ∃ a b, parts i = segment ℝ a b) : Nonempty (EdgeCuts f x y) := by
  classical
  letI := Fintype.ofFinite ι
  let line := AffineMap.lineMap (k := ℝ) x y
  let g := f ∘ line
  have param : line '' Icc 0 1 = segment ℝ x y := (segment_eq_image_lineMap ℝ x y).symm
  have maps : MapsTo line (Icc 0 1) (segment ℝ x y) := fun _ h => param ▸ mem_image_of_mem _ h
  have cl : Continuous line := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x y t)
    simp only [AffineMap.lineMap_apply_module]; fun_prop
  have cg : ContinuousOn g (Icc 0 1) := cont.comp cl.continuousOn maps
  have ig : InjOn g (Icc 0 1) := inj.comp (AffineMap.lineMap_injective (k := ℝ) xy).injOn maps
  have all : g '' Icc 0 1 = ⋃ i, parts i := by rw [←cover,←param,image_image]; rfl
  have intervals (i : ι) : ∃ low high : ℝ, low ∈ Icc (0:ℝ) 1 ∧ high ∈ Icc (0:ℝ) 1 ∧
      (parts i = ∅ ∨ ∃ a b, parts i = segment ℝ a b ∧ Icc 0 1 ∩ g ⁻¹' parts i = Icc low high) := by
    rcases pieces i with empty|⟨a,b,eq⟩
    · exact ⟨0,0,by simp,by simp,Or.inl empty⟩
    · have sub : segment ℝ a b ⊆ g '' Icc 0 1 := all ▸ eq ▸ subset_iUnion parts i
      obtain ⟨l,r,hl,hr,range⟩ := segment_preimage cg ig sub
      exact ⟨l,r,hl,hr,Or.inr ⟨a,b,eq,eq ▸ range⟩⟩
  choose low high hl hr mode using intervals
  let s : Finset ℝ := insert 0 (insert 1 (Finset.univ.image low ∪ Finset.univ.image high))
  have lowMem (i : ι) : low i ∈ s := by simp [s]
  have highMem (i : ι) : high i ∈ s := by simp [s]
  have unit (t : ℝ) (ht : t ∈ s) : t ∈ Icc (0:ℝ) 1 := by
    simp only [s,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at ht
    rcases ht with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · simp
    · simp
    · exact hl i
    · exact hr i
  refine ⟨⟨s,by simp [s],by simp [s],unit,?_⟩⟩
  intro l r adj
  let t := (l+r)/2
  have between : t ∈ Ioo l r := ⟨by dsimp [t]; linarith [adj.2.2.1],by dsimp [t]; linarith [adj.2.2.1]⟩
  have subUnit : Icc l r ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (unit l adj.1).1 (unit r adj.2.1).2
  have ht := subUnit (Ioo_subset_Icc_self between)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (all ▸ mem_image_of_mem g ht)
  rcases mode i with empty|⟨a,b,part,pre⟩
  · rw [empty] at hi; exact hi.elim
  have span : t ∈ Icc (low i) (high i) := pre ▸ ⟨ht,hi⟩
  have lb : low i ≤ l := le_of_not_gt (fun h => adj.2.2.2 _ (lowMem i) ⟨h,span.1.trans_lt between.2⟩)
  have ub : r ≤ high i := le_of_not_gt (fun h => adj.2.2.2 _ (highMem i) ⟨between.1.trans_le span.2,h⟩)
  have inside : g '' Icc l r ⊆ segment ℝ a b := by
    rintro _ ⟨w,hw,rfl⟩
    exact part ▸ (show w ∈ Icc 0 1 ∩ g ⁻¹' parts i from pre.symm ▸ Icc_subset_Icc lb ub hw).2
  have straight := straight_subinterval cg ig adj.2.2.1 subUnit inside
  change f '' segment ℝ (line l) (line r) = _
  rw [←image_segment ℝ line,segment_eq_Icc adj.2.2.1.le,image_image]
  exact straight

end
end PlanarWL.Tutte.Fary
