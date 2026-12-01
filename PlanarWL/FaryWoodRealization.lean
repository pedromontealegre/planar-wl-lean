import PlanarWL.FaryWoodWinding
import PlanarWL.FaryWoodInduction

/-! Los signos de las caras de la realización inductiva garantizan un
dibujo por segmentos. En un cruce propio habría una región abierta dentro
de dos caras positivas. El recuento de vueltas lo impide. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem exists_generic_near {p : V → Plane} (inj : Function.Injective p) {z : Plane}
    {U : Set Plane} (near : U ∈ 𝓝 z) : ∃ q ∈ U, Generic p q := by
  classical
  obtain ⟨A,hA,B,hB,box⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨y,hy,good⟩ := ((infinite_of_mem_nhds _ hB).diff (finite_range (fun i => (p i).2))).nonempty
  let bad (e : V × V) := (p e.1).1+((p e.2).1-(p e.1).1)*(y-(p e.1).2)/((p e.2).2-(p e.1).2)
  obtain ⟨x,hx,avoid⟩ := ((infinite_of_mem_nhds _ hA).diff (finite_range bad)).nonempty
  have ys (i : V) : (p i).2≠y := fun eq => good ⟨i,eq⟩
  refine ⟨(x,y),box ⟨hx,hy⟩,ys,?_⟩
  intro i j ij flat
  change ((p j).1-(p i).1)*(y-(p i).2)-((p j).2-(p i).2)*(x-(p i).1)=0 at flat
  by_cases h : (p j).2=(p i).2
  · rw [h,sub_self,zero_mul,sub_zero] at flat
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp flat).resolve_right (sub_ne_zero.mpr (ys i).symm))
    exact ij.symm (inj (Prod.ext eq h))
  · apply avoid
    refine ⟨(i,j),?_⟩
    change (p i).1+_/((p j).2-(p i).2)=x
    have eq : ((p j).1-(p i).1)*(y-(p i).2)/((p j).2-(p i).2)=x-(p i).1 :=
      (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)
    linarith

theorem inside_open (a b c : Plane) : IsOpen {z | Inside a b c z} := by
  have op (a b : Plane) : IsOpen {z : Plane | 0 < orient a b z} := by
    apply isOpen_lt continuous_const; unfold orient; fun_prop
  exact (op a b).inter ((op b c).inter (op c a))

private theorem mix_positive {a b k z : Plane} (pos : 0<orient a b k) (h : z ∈ openSegment ℝ a b) :
    0 < orient b k z ∧ 0 < orient k a z := by
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := h
  rw [orient_mix _ _ _ _ sum,orient_mix _ _ _ _ sum]
  have first : orient b k a=orient a b k := (orient_cycle ..).symm
  have last : orient k a b=orient a b k := orient_cycle ..
  simp only [show orient b k b=0 by simp [orient],show orient k a a=0 by unfold orient; ring,
    mul_zero,add_zero,zero_add,first,last]
  exact ⟨mul_pos hs pos,mul_pos ht pos⟩

private theorem left_endpoint {a b c d z : Plane} (line : orient a b z=0)
    (edge : z ∈ openSegment ℝ c d) (non : orient a b c≠0) :
    ∃ x ∈ ({c,d} : Set Plane), 0 < orient a b x := by
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := edge
  rw [orient_mix _ _ _ _ sum] at line
  rcases lt_or_gt_of_ne non with neg|pos
  · exact ⟨d,mem_insert_of_mem _ (mem_singleton _),lt_of_not_ge (fun bad => by
      linarith [mul_neg_of_pos_of_neg hs neg,mul_nonpos_of_nonneg_of_nonpos ht.le bad])⟩
  · exact ⟨c,mem_insert _ _,pos⟩

private theorem interior_after {a b k z y : Plane} (pos : 0 < orient a b k)
    (onEdge : z ∈ openSegment ℝ a b) (toward : 0 < orient a b y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Inside a b k ((1-t) • z+t • y) := by
  let path (t : ℝ) := (1-t) • z+t • y
  have starts : path 0=z := by simp [path]
  obtain ⟨bk,ka⟩ := mix_positive pos onEdge
  have stays (u v : Plane) (good : 0<orient u v z) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < orient u v (path t) := by
    have ct : Continuous (fun t => orient u v (path t)) := by unfold orient path; fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((ct.tendsto 0) (Ioi_mem_nhds (starts ▸ good)))
  have flat := flat_segment (openSegment_subset_segment ℝ _ _ onEdge)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),stays b k bk,stays k a ka] with t ht h1 h2
  refine ⟨?_,h1,h2⟩
  rw [orient_mix _ _ _ _ (by ring),flat,mul_zero,zero_add]; exact mul_pos ht toward

private theorem overlap_near_crossing {a b c d k l z : Plane} (ab : z ∈ openSegment ℝ a b)
    (cd : z ∈ openSegment ℝ c d) (first : 0 < orient a b k) (second : 0 < orient c d l)
    (ac : orient a b c≠0) (ca : orient c d a≠0) :
    ∃ q, Inside a b k q ∧ Inside c d l q := by
  obtain ⟨x,hx,left⟩ := left_endpoint (flat_segment (openSegment_subset_segment ℝ a b ab)) cd ac
  obtain ⟨y,hy,right⟩ := left_endpoint (flat_segment (openSegment_subset_segment ℝ c d cd)) ab ca
  have flatX : orient c d x=0 := by rcases hx with h|h <;> rw [h] <;> unfold orient <;> ring
  have flatY : orient a b y=0 := by rcases hy with h|h <;> rw [h] <;> unfold orient <;> ring
  let mid := (1/2 : ℝ) • x+(1/2 : ℝ) • y
  have turn1 : 0 < orient a b mid := by
    change 0 < orient a b (_ • _ + _ • _)
    rw [orient_mix _ _ _ _ (by norm_num),flatY]; linarith
  have turn2 : 0 < orient c d mid := by
    change 0 < orient c d (_ • _ + _ • _)
    rw [orient_mix _ _ _ _ (by norm_num),flatX]; linarith
  obtain ⟨t,h,k⟩ := ((interior_after first ab turn1).and (interior_after second cd turn2)).exists
  exact ⟨_,h,k⟩

omit [Fintype V] in
private theorem placement_injective (T : TriangleFaces G) {a b : V} (ab : G.Adj a b) {p : V → Plane}
    (gp : GeneralPosition p) : Function.Injective p := by
  intro i j eq
  by_contra ij
  have cover (k : V) : k=i ∨ k=j := by
    by_cases ki : k=i
    · exact Or.inl ki
    by_contra! miss
    exact gp i j k ij (Ne.symm ki) (Ne.symm miss.2) (by rw [eq]; simp [orient])
  obtain ⟨c,f,_⟩ := T.incident ab
  obtain ⟨x,y,w⟩ := T.distinct f
  rcases cover a with h|h <;> rcases cover b with k|k <;> rcases cover c with l|l <;>
    first | exact x (h.trans k.symm) | exact y (k.trans l.symm) | exact w (l.trans h.symm)

omit [Fintype V] in
theorem positive_side (T : TriangleFaces G) {a b : V} (ab : G.Adj a b) {p : V → Plane}
    (marked : T.Oriented a b p) {i j : V} (edge : G.Adj i j) :
    ∃ x y k, ((x=i ∧ y=j) ∨ (x=j ∧ y=i)) ∧ T.Face x y k ∧ 0 < orient (p x) (p y) (p k) := by
  obtain ⟨k,f,_⟩ := T.incident edge
  by_cases out : OuterDart a b i j k
  · obtain ⟨l,g,_⟩ := T.incident edge.symm
    obtain ⟨c,o,_⟩ := T.incident ab.symm
    have e1 := (T.outer_orbit o (t:=(i,j,k)) f).mp out
    have inner : ¬OuterDart a b j i l := by
      intro other
      have e2 := (T.outer_orbit o (t:=(j,i,l)) g).mp other
      have ne := T.distinct o
      rcases e1 with h|h|h <;> rcases e2 with h'|h'|h'
      all_goals
        have u := congrArg Prod.fst h
        have v := congrArg (fun t => t.2.1) h
        have w := congrArg Prod.fst h'
        have t := congrArg (fun t => t.2.1) h'
        dsimp [rot] at u v w t
        rcases ne with ⟨n1,n2,n3⟩
        subst_vars; contradiction
    exact ⟨j,i,l,Or.inr ⟨rfl,rfl⟩,g,(marked _ _ _ g).2 inner⟩
  · exact ⟨i,j,k,Or.inl ⟨rfl,rfl⟩,f,(marked _ _ _ f).2 out⟩

/-- Un mapa triangular cuyos signos realizan la cara marcada tiene todas
las aristas disjuntas en sus interiores, salvo la coincidencia de lados. -/
theorem drawing_of_oriented (T : TriangleFaces G) {a b : V} (ab : G.Adj a b) {p : V → Plane}
    (gp : GeneralPosition p) (marked : T.Oriented a b p) : Drawing G p := by
  have inj := placement_injective T ab gp
  apply drawing_of_separated inj gp
  intro i j k l ij kl ik il jk jl
  rw [disjoint_left]
  intro z on1 on2
  obtain ⟨x,y,r,ends,f,pos⟩ := positive_side T ab marked ij
  obtain ⟨u,v,s,ends',g,pos'⟩ := positive_side T ab marked kl
  have old1 : z ∈ openSegment ℝ (p x) (p y) := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact on1
    · rwa [openSegment_symm]
  have old2 : z ∈ openSegment ℝ (p u) (p v) := by
    rcases ends' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact on2
    · rwa [openSegment_symm]
  have dis : x≠u ∧ x≠v ∧ y≠u ∧ y≠v := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ends' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  obtain ⟨w,h1,h2⟩ := overlap_near_crossing old1 old2 pos pos'
    (gp _ _ _ (T.side f).ne dis.1 dis.2.2.1) (gp _ _ _ (T.side g).ne dis.1.symm dis.2.1.symm)
  obtain ⟨q,hq,gen⟩ := exists_generic_near inj
    (((inside_open (p x) (p y) (p r)).inter (inside_open (p u) (p v) (p s))).mem_nhds ⟨h1,h2⟩)
  apply T.no_overlap_at ab marked gen (t:=(x,y,r)) (u:=(u,v,s)) f g _ hq.1 hq.2
  rintro (eq|eq|eq)
  · exact dis.1 (congrArg Prod.fst eq).symm
  · exact dis.2.2.1 (congrArg Prod.fst eq).symm
  · exact dis.2.1 (congrArg (fun t => t.2.1) eq).symm

/-- Dibujo rectilíneo de cualquier triangulación esférica conexa con
enlaces conexos. Se elige de antemano el lado orientado de apoyo. -/
theorem exists_drawing (T : TriangleFaces G) (links : T.ConnectedLinks) (sphere : T.Spherical)
    (conn : G.Preconnected) {a b : V} (ab : G.Adj a b) :
    ∃ p : V → Plane, Drawing G p ∧ GeneralPosition p ∧ T.Oriented a b p ∧ SupportingEdge p a b := by
  obtain ⟨p,gp,ori,support⟩ := T.exists_oriented_placement links sphere conn ab
  exact ⟨p,T.drawing_of_oriented ab gp ori,gp,ori,support⟩

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
