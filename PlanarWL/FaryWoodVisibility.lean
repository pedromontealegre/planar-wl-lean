import PlanarWL.FaryWoodPlaneFaces

/-! Visibilidad en un dibujo maximal. Se sigue un segmento desde un vértice
hasta su primer encuentro con el dibujo restante. Si el encuentro es
interior a una arista, el radio extremo en el triángulo visible alcanza
un vecino. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

/-- Dos aristas que se encuentran en el interior de la primera coinciden,
incluso cuando para la segunda se considera el segmento cerrado. -/
theorem edges_equal_of_contact (draw : Drawing G p) {a b i j : V}
    (ab : G.Adj a b) (ij : G.Adj i j) {x : Plane}
    (h : x∈openSegment ℝ (p a) (p b)) (k : x∈segment ℝ (p i) (p j)) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
  by_contra! diff
  have off (v : V) : p v≠x := fun e => no_vertex_in_edge draw ab v (e.symm ▸ h)
  exact disjoint_left.mp (draw.2.2 _ _ _ _ ab ij (fun e => diff.1 e.1 e.2) (fun e => diff.2 e.1 e.2))
    h (mem_openSegment_of_ne_left_right (off i) (off j) k)

private abbrev tip : Plane := (1,0)
private abbrev topPoint : Plane := (0,1)
private def height (x : Plane) : ℝ := x.1+x.2

private theorem height_mix (x y : Plane) (a b : ℝ) :
    height (a • x+b • y)=a*height x+b*height y := by unfold height; dsimp; ring

private theorem above_mix (L : Plane →ₗ[ℝ] ℝ) {a b x s : Plane} (on : x∈openSegment ℝ a b)
    (up : L s<L x) : L s<L a ∨ L s<L b := by
  obtain ⟨l,r,hl,hr,sum,rfl⟩ := on
  simp only [map_add,map_smul,smul_eq_mul] at up
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h.1 hl.le,mul_le_mul_of_nonneg_left h.2 hr.le,
    congrArg (fun t : ℝ => t*L s) sum]

private theorem first_contact [Finite V] (draw : Drawing G p) (s : V)
    (L : Plane →ₗ[ℝ] ℝ) {a : V} (higher : L (p s)<L (p a)) :
    ∃ z, L (p s)<L z ∧
      ((∃ i, z=p i) ∨ ∃ u v, G.Adj u v ∧ s≠u ∧ s≠v ∧ z∈openSegment ℝ (p u) (p v)) ∧
      ∀ i j, G.Adj i j → s≠i → s≠j → Disjoint (openSegment ℝ (p s) z) (segment ℝ (p i) (p j)) := by
  let B := {i : V | i≠s}
  let K := drawingTrace (G.induce B) (fun i => p i.val)
  have sa : s≠a := fun e => higher.ne (congrArg (L ∘ p) e)
  have atEnd : p a∈K := Or.inl ⟨⟨a,sa.symm⟩,rfl⟩
  have atStart : p s∉K := by
    rintro (⟨i,eq⟩|⟨i,j,edge,on⟩)
    · exact i.property (draw.1 eq)
    · exact no_vertex_in_edge draw (show G.Adj i.val j.val from edge) s
        (mem_openSegment_of_ne_left_right (draw.1.ne i.property) (draw.1.ne j.property) on)
  let path (t : ℝ) := (1-t) • p s+t • p a
  have continuousPath : Continuous path := by unfold path; fun_prop
  let S := Icc (0:ℝ) 1 ∩ path ⁻¹' K
  have compactS : IsCompact S := isCompact_Icc.inter_right ((trace_closed _ _).preimage continuousPath)
  have one : (1:ℝ)∈S := ⟨⟨zero_le_one,le_rfl⟩,by simpa [path] using atEnd⟩
  obtain ⟨t,ht,least⟩ := compactS.exists_isLeast ⟨1,one⟩
  have htpos : 0<t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact atStart (by simpa [path] using ht.2))
  refine ⟨path t,?_,?_,?_⟩
  · simp only [path,map_add,map_smul,smul_eq_mul]
    nlinarith only [mul_pos htpos (sub_pos.mpr higher)]
  · by_cases vertex : ∃ i, path t=p i
    · exact Or.inl vertex
    · rcases ht.2 with ⟨i,eq⟩|⟨u,v,uv,on⟩
      · exact False.elim (vertex ⟨i,eq.symm⟩)
      · exact Or.inr ⟨u,v,uv,u.property.symm,v.property.symm,mem_openSegment_of_ne_left_right
          (fun e => vertex ⟨u,e.symm⟩) (fun e => vertex ⟨v,e.symm⟩) on⟩
  · intro i j ij si sj
    apply disjoint_left.mpr
    rintro x ⟨l,r,hl,hr,sum,rfl⟩ on
    have eq : l • p s+r • path t=path (r*t) := by
      have c : l=1-r := by linarith
      rw [c]; unfold path; module
    have kt : path (r*t)∈K := Or.inr ⟨⟨i,si.symm⟩,⟨j,sj.symm⟩,ij,eq ▸ on⟩
    have less := mul_lt_of_lt_one_left htpos (show r<1 by linarith)
    exact not_le_of_gt less (least ⟨⟨mul_nonneg hr.le htpos.le,less.le.trans ht.1.2⟩,kt⟩)

private theorem visible_in_chart [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    {s u v : V} (os : p s=0) (ov : p v=topPoint) (uv : G.Adj u v)
    (hit : tip∈openSegment ℝ (p u) (p v))
    (clear : ∀ i j, G.Adj i j → s≠i → s≠j → Disjoint (openSegment ℝ 0 tip) (segment ℝ (p i) (p j))) :
    ∃ w, G.Adj s w ∧ 0≤(p w).1 ∧ 0<(p w).2 := by
  classical
  have hitClosed := openSegment_subset_segment ℝ _ _ hit
  obtain ⟨l,r,hl,hr,sum,eq⟩ := hit
  rw [ov] at eq
  have uy := congrArg Prod.snd eq
  have ux := congrArg Prod.fst eq
  change l*(p u).2+r*1=0 at uy
  change l*(p u).1+r*0=1 at ux
  have neg : (p u).2<0 := by
    by_contra! bad
    linarith [mul_nonneg hl.le bad]
  have hu : height (p u)=1 := by
    apply mul_left_cancel₀ hl.ne' (a:=l)
    dsimp [height]; linarith [mul_add l (p u).1 (p u).2]
  have flat {x : Plane} (h : x∈segment ℝ (p u) (p v)) : height x=1 := by
    obtain ⟨a,b,_,_,h,rfl⟩ := h
    rw [height_mix,hu,ov]; change a*1+b*(0+1)=1; linarith
  have roof {x : Plane} (hx : 0<x.1) (hy : 0≤x.2) (hh : height x=1) : x∈openSegment ℝ (p u) (p v) := by
    have on : x∈segment ℝ tip topPoint :=
      ⟨x.1,x.2,hx.le,hy,hh,Prod.ext (by simp) (by simp)⟩
    have all := (convex_segment (p u) (p v)).segment_subset hitClosed (right_mem_segment ..)
    apply mem_openSegment_of_ne_left_right _ _ (all (by simpa only [ov] using on))
    · intro e; rw [e] at neg; linarith
    · intro e; rw [←e,ov] at hx; exact (lt_irrefl (0:ℝ)) hx
  let K := {i : V | 0≤(p i).1 ∧ 0<(p i).2 ∧ height (p i)≤1}
  let slope (i : V) := (p i).1/(p i).2
  obtain ⟨w,hw,greatest⟩ := K.toFinite.exists_maximal_wrt slope K
    ⟨v,by change 0≤(p v).1 ∧ 0<(p v).2 ∧ height (p v)≤1; rw [ov]; norm_num [height]⟩
  change 0≤(p w).1 ∧ 0<(p w).2 ∧ height (p w)≤1 at hw
  refine ⟨w,?_,hw.1,hw.2.1⟩
  apply Classical.byContradiction
  intro absent
  have sw : s≠w := by rintro rfl; rw [os] at hw; exact (lt_irrefl (0:ℝ)) hw.2.1
  obtain ⟨i,j,ij,si,sj,wi,wj,z,ray,block⟩ := missing_edge_crosses full gp sw absent
  let D (x : Plane) := (p w).2*x.1-(p w).1*x.2
  have linearD (x y : Plane) (a b : ℝ) : D (a • x+b • y)=a*D x+b*D y := by dsimp [D]; ring
  have start : 0<z.2 ∧ height z<1 ∧ D z=0 := by
    obtain ⟨a,b,ha,hb,one,rfl⟩ := ray
    rw [os,smul_zero,zero_add]
    have small : b<1 := by linarith
    have h : height (b • p w)=b*height (p w) := by dsimp [height]; ring
    refine ⟨mul_pos hb hw.2.1,h ▸ ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left hw.2.2 hb.le).trans_lt (by linarith)
    · dsimp [D]; ring
  have di : D (p i)≠0 := by
    have notFlat := gp s w i sw si wi
    rw [os] at notFlat
    intro h; apply notFlat; dsimp [orient,D] at *; linarith
  have endpoint : ∃ k, p k∈segment ℝ (p i) (p j) ∧ 0<D (p k) := by
    by_cases h : 0<D (p i)
    · exact ⟨i,left_mem_segment ..,h⟩
    refine ⟨j,right_mem_segment ..,?_⟩
    obtain ⟨a,b,ha,hb,_,eq⟩ := block
    have zero := start.2.2
    rw [←eq,linearD] at zero
    by_contra! bad
    linarith [mul_neg_of_pos_of_neg ha (lt_of_le_of_ne (le_of_not_gt h) di),mul_nonpos_of_nonneg_of_nonpos hb.le bad]
  obtain ⟨k,hk,high⟩ := endpoint
  have insideBlock := openSegment_subset_segment ℝ _ _ block
  have along := (convex_segment (p i) (p j)).segment_subset insideBlock hk
  have separate {x : Plane} (on : x∈segment ℝ (p i) (p j))
      (touch : x∈openSegment ℝ (p u) (p v)) : False := by
    rcases edges_equal_of_contact full.1 uv ij touch on with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact start.2.1.ne (flat insideBlock)
    · exact start.2.1.ne (flat (by rw [segment_symm]; exact insideBlock))
  let O := {x : Plane | 0<x.2 ∧ height x<1}
  have op : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
  have cl : closure O ⊆ {x : Plane | 0≤x.2 ∧ height x≤1} := closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have inStrip : segment ℝ z (p k) ⊆ O := by
    apply (convex_segment z (p k)).isPreconnected.subset_of_closure_inter_subset op
      ⟨z,left_mem_segment ..,start.1,start.2.1⟩
    rintro x ⟨hc,on⟩
    apply Classical.byContradiction
    intro outside
    obtain ⟨hy,hh⟩ := cl hc
    have strict : 0<D x := by
      obtain ⟨a,b,_,hb,sum,eq⟩ := on
      have nb : b≠0 := by
        rintro rfl
        simp only [add_zero] at sum
        rw [sum,one_smul,zero_smul,add_zero] at eq
        exact outside (eq ▸ ⟨start.1,start.2.1⟩)
      rw [←eq,linearD,start.2.2,mul_zero,zero_add]
      exact mul_pos (lt_of_le_of_ne hb nb.symm) high
    have hx : 0<x.1 := by
      dsimp [D] at strict
      apply lt_of_not_ge
      intro bad
      linarith [mul_nonpos_of_nonneg_of_nonpos hw.2.1.le bad,mul_nonneg hw.1 hy]
    by_cases top : height x=1
    · exact separate (along on) (roof hx hy top)
    have base : x.2=0 := by
      apply le_antisymm _ hy
      exact le_of_not_gt (fun pos => outside ⟨pos,hh.lt_of_ne top⟩)
    have small : x.1<1 := by have h := hh.lt_of_ne top; dsimp [height] at h; linarith
    have bottom : x∈openSegment ℝ (0:Plane) tip := ⟨1-x.1,x.1,by linarith,hx,by ring,Prod.ext (by simp) (by simp [base])⟩
    exact disjoint_left.mp (clear i j ij si sj) bottom (along on)
  have good := inStrip (right_mem_segment ..)
  have xk : 0<(p k).1 := by
    dsimp [D] at high
    apply lt_of_not_ge
    intro bad
    linarith [mul_nonpos_of_nonneg_of_nonpos hw.2.1.le bad,mul_nonneg hw.1 good.1.le]
  have greater : slope w<slope k := (div_lt_div_iff₀ hw.2.1 good.1).mpr (by dsimp [D] at high; linarith)
  exact greater.ne (greatest k ⟨xk.le,good.1,good.2.le⟩ greater.le)

private theorem visible_on_edge [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (L : Plane →ₗ[ℝ] ℝ) {s u v : V} {z : Plane} (uv : G.Adj u v) (su : s≠u) (sv : s≠v)
    (on : z∈openSegment ℝ (p u) (p v)) (higher : L (p s)<L z) (up : L (p s)<L (p v))
    (clear : ∀ i j, G.Adj i j → s≠i → s≠j → Disjoint (openSegment ℝ (p s) z) (segment ℝ (p i) (p j))) :
    ∃ i, G.Adj s i ∧ L (p s)<L (p i) := by
  have det : orient (p s) z (p v) ≠ 0 := by
    obtain ⟨a,b,ha,_,sum,rfl⟩ := on
    rw [orient_cycle,orient_cycle,orient_mix _ _ _ _ sum,show orient (p v) (p s) (p v)=0 by simp [orient],
      mul_zero,add_zero,orient_cycle]
    exact mul_ne_zero ha.ne' (gp _ _ _ su sv uv.ne)
  obtain ⟨e,es,ez,ev,sector⟩ := sector_chart det
  let q := e ∘ p
  have maximal : MaximalDrawing G q := by
    refine ⟨draw_affine full.1 e,fun H sub d => full.2 H sub ?_⟩
    simpa [q,Function.comp_def] using draw_affine d e.symm
  have imgOpen (x y : Plane) : e '' openSegment ℝ x y=openSegment ℝ (e x) (e y) := image_openSegment ℝ e.toAffineMap x y
  have imgClosed (x y : Plane) : e '' segment ℝ x y=segment ℝ (e x) (e y) := image_segment ℝ e.toAffineMap x y
  have hit : tip∈openSegment ℝ (q u) (q v) := by
    change tip∈openSegment ℝ (e (p u)) (e (p v))
    rw [←imgOpen (p u) (p v)]
    exact ⟨z,on,ez⟩
  have safe (i j) (ij : G.Adj i j) (si : s≠i) (sj : s≠j) :
      Disjoint (openSegment ℝ (0:Plane) tip) (segment ℝ (q i) (q j)) := by
    change Disjoint (openSegment ℝ (0:Plane) tip) (segment ℝ (e (p i)) (e (p j)))
    change Disjoint (openSegment ℝ (0:Plane) (1,0)) _
    rw [←es,←ez,←imgOpen (p s) z,←imgClosed (p i) (p j)]
    exact (clear i j ij si sj).image e.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨w,sw,wx,wy⟩ := visible_in_chart maximal (gp_affine gp e) es ev uv hit safe
  refine ⟨w,sw,?_⟩
  by_cases wv : w=v
  · exact wv ▸ up
  have nonzero : (q w).1≠0 := by
    have g := gp_affine gp e s w v sw.ne sv wv
    change orient (e (p s)) (q w) (e (p v))≠0 at g
    rw [es,ev] at g; simpa [orient] using g
  obtain ⟨a,b,ha,hb,eq⟩ := (sector (p w)).mpr ⟨wx.lt_of_ne nonzero.symm,wy⟩
  have result := congrArg L eq
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at result
  linarith [mul_pos ha (sub_pos.mpr higher),mul_pos hb (sub_pos.mpr up)]

/-- Si un semiplano abierto con borde por un vértice contiene un vértice,
contiene también un vecino del primero. -/
theorem neighbor_in_halfplane [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (s : V) (L : Plane →ₗ[ℝ] ℝ) (nonempty : ∃ a, L (p s)<L (p a)) :
    ∃ i, G.Adj s i ∧ L (p s)<L (p i) := by
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨z,higher,whereHit,clear⟩ := first_contact full.1 s L ha
  rcases whereHit with ⟨w,rfl⟩|⟨u,v,uv,su,sv,hit⟩
  · refine ⟨w,?_,higher⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨i,j,ij,si,sj,_,_,x,ray,block⟩ := missing_edge_crosses full gp
      (show s≠w from fun e => higher.ne (congrArg (L ∘ p) e)) no
    exact disjoint_left.mp (clear _ _ ij si sj) ray (openSegment_subset_segment ℝ _ _ block)
  · rcases above_mix L hit higher with hu|hv
    · exact visible_on_edge full gp L uv.symm sv su (openSegment_symm ℝ (p u) (p v) ▸ hit) higher hu clear
    · exact visible_on_edge full gp L uv su sv hit higher hv clear

/-- Existe una única cara triangular a la izquierda de una arista
si hay cualquier vértice del dibujo en ese lado. -/
theorem face_of_left_vertex [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    {s a : V} (sa : G.Adj s a) (left : ∃ b, 0<orient (p s) (p a) (p b)) :
    ∃! b, EmptyFace G p s a b := by
  let L := ((p a).1-(p s).1) • LinearMap.snd ℝ ℝ ℝ - ((p a).2-(p s).2) • LinearMap.fst ℝ ℝ ℝ
  have area (i : V) : orient (p s) (p a) (p i)=L (p i)-L (p s) := by dsimp [orient,L]; ring
  obtain ⟨b,hb⟩ := left
  obtain ⟨j,sj,hj⟩ := neighbor_in_halfplane full gp s L ⟨b,sub_pos.mp ((area b) ▸ hb)⟩
  exact incident_empty_face full gp sa ⟨j,sj,(area j) ▸ sub_pos.mpr hj⟩

theorem separating_projection [Finite V] (inj : Function.Injective p) :
    ∃ L : Plane →ₗ[ℝ] ℝ, Function.Injective (L ∘ p) := by
  let bad (t : V×V) := ((p t.2).2-(p t.1).2)/((p t.1).1-(p t.2).1)
  obtain ⟨k,avoid⟩ := (finite_range bad).exists_not_mem
  refine ⟨LinearMap.snd ℝ ℝ ℝ+k • LinearMap.fst ℝ ℝ ℝ,?_⟩
  intro i j eq
  change (p i).2+k*(p i).1=(p j).2+k*(p j).1 at eq
  by_cases h : (p i).1=(p j).1
  · exact inj (Prod.ext h (by rw [h] at eq; linarith))
  · exact False.elim (avoid ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)

/-- Desde cualquier vértice se alcanza el máximo de una proyección
inyectiva aumentando estrictamente a lo largo de las aristas. -/
theorem maximal_preconnected [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p) :
    G.Preconnected := by
  intro i j
  obtain ⟨L,inj⟩ := separating_projection full.1.1
  let h := L ∘ p
  obtain ⟨m,_,top⟩ := (finite_univ : (univ : Set V).Finite).exists_maximal_wrt h univ ⟨i,mem_univ i⟩
  have reach (a : V) : G.Reachable a m := by
    let K := {v | G.Reachable a v}
    obtain ⟨v,hv,maxV⟩ := K.toFinite.exists_maximal_wrt h K ⟨a,SimpleGraph.Reachable.refl _⟩
    by_cases vm : v=m
    · exact vm ▸ hv
    have less : h v<h m := lt_of_not_ge (fun ge => vm (inj ((top v (mem_univ _) ge).symm)))
    obtain ⟨w,vw,more⟩ := neighbor_in_halfplane full gp v L ⟨m,less⟩
    exact False.elim (more.ne (maxV w (hv.trans vw.reachable) more.le))
  exact (reach i).trans (reach j).symm

end
end PlanarWL.Tutte.Fary.Wood
