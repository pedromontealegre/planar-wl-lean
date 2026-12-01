import PlanarWL.FaryWoodDisk
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Primer paso de Wood en el dibujo de entrada. Se extiende el grafo
hasta la maximalidad con posiciones fijas. En posición general, cada
lado ausente cruza una arista con cuatro extremos distintos. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

def MaximalDrawing (G : SimpleGraph V) (p : V → Plane) : Prop :=
  Drawing G p ∧ ∀ H : SimpleGraph V, G≤H → Drawing H p → H=G

/-- Toda extensión se hace sobre los vértices y segmentos de entrada. -/
theorem exists_maximal_drawing [Finite V] (draw : Drawing G p) :
    ∃ H : SimpleGraph V, G≤H ∧ MaximalDrawing H p := by
  classical
  let S := {H : SimpleGraph V | G≤H ∧ Drawing H p}
  obtain ⟨H,⟨sub,full⟩,maximal⟩ := S.toFinite.exists_maximal_wrt id S ⟨G,le_rfl,draw⟩
  exact ⟨H,sub,full,fun J h d => (maximal J ⟨sub.trans h,d⟩ h).symm⟩

/-- La obstrucción a añadir un segmento en un dibujo maximal en
posición general es un cruce propio con una arista del dibujo. -/
theorem missing_edge_crosses (maximal : MaximalDrawing G p) (gp : GeneralPosition p)
    {a b : V} (ab : a≠b) (no : ¬G.Adj a b) :
    ∃ u v, G.Adj u v ∧ a≠u ∧ a≠v ∧ b≠u ∧ b≠v ∧
      ∃ z, z ∈ openSegment ℝ (p a) (p b) ∧ z ∈ openSegment ℝ (p u) (p v) := by
  classical
  by_contra miss
  have clear {u v : V} (edge : G.Adj u v) (au : a≠u) (av : a≠v) (bu : b≠u) (bv : b≠v) :
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p u) (p v)) :=
    disjoint_left.mpr (fun z h k => miss ⟨u,v,edge,au,av,bu,bv,z,h,k⟩)
  let J := G ⊔ SimpleGraph.edge a b
  have full : Drawing J p := by
    apply drawing_of_separated maximal.1.1 gp
    intro i j k l ij kl ik il jk jl
    rcases ij with old|new <;> rcases kl with old'|new'
    · exact maximal.1.2.2 i j k l old old' (fun h => ik h.1) (fun h => il h.1)
    · rcases (SimpleGraph.edge_adj ..).mp new' |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (clear old ik.symm jk.symm il.symm jl.symm).symm
      · rw [openSegment_symm ℝ (p k) (p l)]
        exact (clear old il.symm jl.symm ik.symm jk.symm).symm
    · rcases (SimpleGraph.edge_adj ..).mp new |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact clear old' ik il jk jl
      · rw [openSegment_symm ℝ (p i) (p j)]
        exact clear old' jk jl ik il
    · rcases (SimpleGraph.edge_adj ..).mp new |>.1 with ⟨h,g⟩|⟨h,g⟩ <;>
        rcases (SimpleGraph.edge_adj ..).mp new' |>.1 with ⟨h',g'⟩|⟨h',g'⟩ <;>
        first | exact False.elim (ik (h.trans h'.symm)) | exact False.elim (il (h.trans g'.symm))
  have e : J.Adj a b := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ab⟩)
  exact no (maximal.2 J le_sup_left full ▸ e)

/-- La región prescrita en el dibujo original ya es una de las dos
componentes que determina el ciclo solo. Esto permite clasificar las
caras auxiliares a cada lado de su borde. -/
theorem chosen_region_of_cycle [Finite V] {n : ℕ} [NeZero n] {c : ZMod n ↪ V}
    (rim : ∀ i, G.Adj (c i) (c (i+1))) {z : Plane} (off : z∉drawingTrace G p)
    (border : frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c) :
    let R := connectedComponentIn (boundaryTrace p c)ᶜ z
    connectedComponentIn (drawingTrace G p)ᶜ z=R ∧ R⊆(drawingTrace G p)ᶜ := by
  have sub : boundaryTrace p c ⊆ drawingTrace G p := by
    rintro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨_,_,rim i,h⟩
  have eq := component_of_frontier (trace_closed G p).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr sub))
    border.subset (mem_connectedComponentIn (show z∈(drawingTrace G p)ᶜ from off))
  exact ⟨eq.symm,eq ▸ connectedComponentIn_subset _ _⟩

private def height (x : Plane) : ℝ := x.1+x.2

private theorem upper_convex (h : ℝ) : Convex ℝ {x : Plane | height x < h} :=
  convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ)+(LinearMap.snd ℝ ℝ ℝ)).isLinear h

private theorem low_end {u v z : Plane} (on : z ∈ openSegment ℝ u v) : height u ≤ height z ∨ height v ≤ height z := by
  obtain ⟨l,r,hl,hr,sum,eq⟩ := on
  have avg : height z=l*height u+r*height v := by rw [←eq]; unfold height; dsimp; ring
  by_contra! high
  nlinarith only [mul_pos hl (sub_pos.mpr high.1),mul_pos hr (sub_pos.mpr high.2),
    congrArg (fun t : ℝ => t*height z) sum,avg]

private theorem no_vertex_closed (draw : Drawing G p) {u v i : V} (uv : G.Adj u v) (iu : i≠u) (iv : i≠v) :
    p i ∉ segment ℝ (p u) (p v) := fun h => draw.2.1 u v i uv iu iv
      (mem_openSegment_of_ne_left_right (draw.1.ne iu.symm) (draw.1.ne iv.symm) h)

private theorem no_side_contact (draw : Drawing G p) {s a u v : V} (sa : G.Adj s a) (uv : G.Adj u v)
    (su : s≠u) (sv : s≠v) {z : Plane} (on : z∈segment ℝ (p u) (p v))
    (hit : z∈segment ℝ (p s) (p a)) : z=p a := by
  by_contra no
  have zs : p s≠z := fun eq => no_vertex_closed draw uv su sv (eq.symm ▸ on)
  have side := mem_openSegment_of_ne_left_right zs (Ne.symm no) hit
  have miss {x : V} (sx : s≠x) : p x≠z := by
    intro eq
    by_cases ax : a=x
    · exact no (eq ▸ congrArg p ax.symm)
    exact draw.2.1 s a x sa sx.symm (Ne.symm ax) (eq ▸ side)
  exact disjoint_left.mp (draw.2.2 _ _ _ _ sa uv (fun eq => su eq.1) (fun eq => sv eq.1))
    side (mem_openSegment_of_ne_left_right (miss su) (miss sv) on)

private theorem stays_inside {s a b u v : V} (draw : Drawing G p) (sa : G.Adj s a) (sb : G.Adj s b)
    (os : p s=0) (oa : p a=(1,0)) (ob : p b=(0,1)) (uv : G.Adj u v) (su : s≠u) (sv : s≠v)
    {z x : Plane} (on : z ∈ segment ℝ (p u) (p v)) (target : x ∈ segment ℝ (p u) (p v))
    (start : z ∈ standardTriangle) (low : height x<1) : x∈standardTriangle := by
  have along := (convex_segment (p u) (p v)).segment_subset on target
  have short := (upper_convex 1).segment_subset (show height z<1 from start.2.2) low
  have all : segment ℝ z x ⊆ standardTriangle := by
    apply (convex_segment z x).isPreconnected.subset_of_closure_inter_subset triangle_open ⟨z,left_mem_segment ..,start⟩
    rintro y ⟨cl,seg⟩
    by_contra no
    have border := triangle_border (show y∈frontier standardTriangle from ⟨cl,fun h => no (interior_subset h)⟩)
    have lt : height y<1 := short seg
    rcases border with (one|two)|base
    · have eq := no_side_contact draw sa uv su sv (along seg) (os ▸ oa ▸ one)
      rw [eq,oa] at lt; norm_num [height] at lt
    · have eq := no_side_contact draw sb uv su sv (along seg) (os ▸ ob ▸ two)
      rw [eq,ob] at lt; norm_num [height] at lt
    · obtain ⟨l,r,_,_,sum,rfl⟩ := base
      change l*1+r*0+(l*0+r*1)<1 at lt; linarith
  exact all (right_mem_segment ..)

theorem convex_wedge [Finite V] {s a b : V} (maximal : MaximalDrawing G p) (gp : GeneralPosition p)
    (sa : G.Adj s a) (sb : G.Adj s b) (os : p s=0) (oa : p a=(1,0)) (ob : p b=(0,1))
    (gap : ∀ i, G.Adj s i → ¬(0<(p i).1 ∧ 0<(p i).2)) :
    (∀ i, p i ∉ standardTriangle) ∧ G.Adj a b := by
  classical
  have noVertex (i : V) : p i ∉ standardTriangle := by
    intro hi
    let K := {i : V | p i∈standardTriangle}
    obtain ⟨w,inside,least⟩ := K.toFinite.exists_minimal_wrt (height ∘ p) K ⟨i,hi⟩
    change p w∈standardTriangle at inside
    have sw : s≠w := by rintro rfl; rw [os] at inside; exact (lt_irrefl (0:ℝ)) inside.1
    obtain ⟨u,v,uv,su,sv,_,_,z,rad,block⟩ := missing_edge_crosses maximal gp sw
      (fun e => gap w e ⟨inside.1,inside.2.1⟩)
    have ray : z∈standardTriangle ∧ height z<height (p w) := by
      obtain ⟨l,r,hl,hr,sum,rfl⟩ := rad
      rw [os,smul_zero,zero_add]
      have small : r<1 := by linarith
      have pos : 0<height (p w) := add_pos inside.1 inside.2.1
      have down : height (r • p w)<height (p w) := by
        change r*(p w).1+r*(p w).2<(p w).1+(p w).2
        rw [←mul_add]; exact mul_lt_of_lt_one_left pos small
      exact ⟨⟨mul_pos hr inside.1,mul_pos hr inside.2.1,down.trans inside.2.2⟩,down⟩
    obtain ⟨j,member,low⟩ : ∃ j, p j∈segment ℝ (p u) (p v) ∧ height (p j)≤height z := by
      rcases low_end block with h|h
      · exact ⟨u,left_mem_segment ..,h⟩
      · exact ⟨v,right_mem_segment ..,h⟩
    have less := low.trans_lt ray.2
    have inner := stays_inside maximal.1 sa sb os oa ob uv su sv (openSegment_subset_segment ℝ _ _ block)
      member ray.1 (less.trans inside.2.2)
    exact less.ne (least j inner less.le).symm
  refine ⟨noVertex,?_⟩
  apply Classical.byContradiction
  intro no
  have ab : a≠b := by rintro rfl; rw [oa] at ob; norm_num at ob
  obtain ⟨u,v,uv,au,av,bu,bv,z,base,block⟩ := missing_edge_crosses maximal gp ab no
  have coords : 0<z.1 ∧ 0<z.2 ∧ height z=1 := by
    obtain ⟨l,r,hl,hr,sum,rfl⟩ := base
    simp [oa,ob,height,hl,hr,sum]
  have not_center {i j : V} (edge : G.Adj i j) (seg : z∈openSegment ℝ (p i) (p j)) : s≠i := by
    rintro rfl
    obtain ⟨l,r,_,hr,_,rfl⟩ := seg
    rw [os,smul_zero,zero_add] at coords
    exact gap j edge ⟨(mul_pos_iff_of_pos_left hr).mp coords.1,(mul_pos_iff_of_pos_left hr).mp coords.2.1⟩
  have su := not_center uv block
  have sv := not_center uv.symm (openSegment_symm ℝ (p u) (p v) ▸ block)
  have non {j : V} (aj : a≠j) (bj : b≠j) : height (p j)≠1 := by
    have g := gp a b j ab aj bj
    rw [oa,ob] at g
    intro eq; apply g; dsimp [height] at eq; dsimp [orient]; linarith
  obtain ⟨j,member,low⟩ : ∃ j, p j∈segment ℝ (p u) (p v) ∧ height (p j)<1 := by
    rcases low_end block with h|h
    · exact ⟨u,left_mem_segment ..,(coords.2.2 ▸ h).lt_of_ne (non au bu)⟩
    · exact ⟨v,right_mem_segment ..,(coords.2.2 ▸ h).lt_of_ne (non av bv)⟩
  let f (t : ℝ) := (1-t) • z+t • p j
  have ct : Continuous f := by dsimp [f]; fun_prop
  have zero : f 0=z := by simp [f]
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<(f t).1 ∧ 0<(f t).2 := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (ct.tendsto 0) (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds (zero ▸ ⟨coords.1,coords.2.1⟩))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨t,tpos,tlt,xy⟩ := (ht.and (small.and near)).exists
  have hlt : height (f t)<1 := by
    have eq : height (f t)=(1-t)*height z+t*height (p j) := by unfold height f; dsimp; ring
    rw [eq,coords.2.2]; nlinarith only [mul_pos tpos (sub_pos.mpr low)]
  have seg := (convex_segment (p u) (p v)) (openSegment_subset_segment ℝ _ _ block) member
    (sub_nonneg.mpr (le_of_lt tlt)) (le_of_lt tpos) (show 1-t+t=1 by ring)
  exact noVertex j (stays_inside maximal.1 sa sb os oa ob uv su sv seg member ⟨xy.1,xy.2,hlt⟩ low)

/-- En el dibujo maximal, dos radios consecutivos con un sector convexo
vacío de radios determinan también el tercer lado del triángulo. -/
theorem edge_of_empty_sector [Finite V] (maximal : MaximalDrawing G p) (gp : GeneralPosition p)
    {s a b : V} (sa : G.Adj s a) (sb : G.Adj s b) (ab : a≠b)
    (gap : ∀ i, G.Adj s i → ¬InOpenSector (p s) (p a) (p b) (p i)) : G.Adj a b := by
  obtain ⟨e,os,oa,ob,coord⟩ := sector_chart (gp s a b sa.ne sb.ne ab)
  have max' : MaximalDrawing G (e ∘ p) := by
    refine ⟨draw_affine maximal.1 e,fun H sub d => maximal.2 H sub ?_⟩
    simpa [Function.comp_def] using draw_affine d e.symm
  exact (convex_wedge max' (gp_affine gp e) sa sb os oa ob
    (fun i edge h => gap i edge ((coord _).2 h))).2

end
end PlanarWL.Tutte.Fary.Wood
