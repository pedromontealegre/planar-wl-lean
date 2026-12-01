import PlanarWL.FaryWoodAugmentation

/-! Reducción de la ampliación a posición general. Tras separar las
abscisas, se añade una pequeña cantidad proporcional a su cuadrado a
cada ordenada. Los índices del ciclo en los vértices y en puntos de las
aristas permiten seguir la cara elegida durante la perturbación. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter PolygonSeparation
open scoped Topology
noncomputable section

private def perturb {V : Type*} (p : V → Plane) (t : ℝ) (i : V) : Plane :=
  ((p i).1,(p i).2+t*(p i).1^2)

private theorem perturb_zero {V : Type*} (p : V → Plane) (i : V) : perturb p 0 i=p i := by simp [perturb]
private theorem perturb_cont {V : Type*} (p : V → Plane) (i : V) : Continuous (fun t => perturb p t i) := by
  unfold perturb; fun_prop

private theorem perturb_drawing {V : Type*} [Finite V] {G : SimpleGraph V} {p : V → Plane}
    (draw : Drawing G p) (xs : Function.Injective (fun i => (p i).1)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), GeneralPosition (perturb p t) ∧ Drawing G (perturb p t) := by
  have turns (i j k : V) : ∀ᶠ t in 𝓝[>] (0:ℝ), i≠j → i≠k → j≠k →
      orient (perturb p t i) (perturb p t j) (perturb p t k)≠0 := by
    by_cases h : i≠j ∧ i≠k ∧ j≠k
    · let D := ((p j).1-(p i).1)*((p k).1-(p i).1)*((p k).1-(p j).1)
      have nz : D≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (xs.ne h.1.symm))
        (sub_ne_zero.mpr (xs.ne h.2.1.symm))) (sub_ne_zero.mpr (xs.ne h.2.2.symm))
      have eq (t : ℝ) : orient (perturb p t i) (perturb p t j) (perturb p t k) =
          orient (p i) (p j) (p k)+t*D := by unfold perturb orient D; dsimp; ring
      by_cases flat : orient (p i) (p j) (p k)=0
      · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht _ _ _
        rw [eq,flat,zero_add]; exact mul_ne_zero (ne_of_gt ht) nz
      · have ct : Continuous (fun t : ℝ => orient (p i) (p j) (p k)+t*D) := by fun_prop
        have away := (ct.tendsto 0) (isOpen_ne.mem_nhds (show orient (p i) (p j) (p k)+0*D≠0 by simpa using flat))
        filter_upwards [mem_nhdsWithin_of_mem_nhds away] with t ht _ _ _
        exact eq t ▸ ht
    · exact .of_forall (fun _ ij ik jk => False.elim (h ⟨ij,ik,jk⟩))
  have sep (i j k l : V) : ∀ᶠ t in 𝓝[>] (0:ℝ), G.Adj i j → G.Adj k l → i≠k → i≠l → j≠k → j≠l →
      Disjoint (openSegment ℝ (perturb p t i) (perturb p t j)) (openSegment ℝ (perturb p t k) (perturb p t l)) := by
    by_cases h : G.Adj i j ∧ G.Adj k l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l
    · obtain ⟨ij,kl,ik,il,jk,jl⟩ := h
      have old := closed_edges_disjoint draw ij kl ik il jk jl
      have near := eventually_disjoint (perturb_cont p i) (perturb_cont p j) (perturb_cont p k) (perturb_cont p l)
        (t₀:=0) (by simpa only [perturb_zero] using old)
      filter_upwards [mem_nhdsWithin_of_mem_nhds near] with t ht _ _ _ _ _ _
      exact ht.mono (openSegment_subset_segment ..) (openSegment_subset_segment ..)
    · exact .of_forall (fun _ a b c d e f => False.elim (h ⟨a,b,c,d,e,f⟩))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr (turns i j))),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr (fun k => eventually_all.mpr (sep i j k))))] with t gp good
  exact ⟨gp,drawing_of_separated (fun _ _ eq => xs (show (perturb p t _).1=(perturb p t _).1 from congrArg Prod.fst eq)) gp good⟩

variable {n : ℕ} [NeZero n]

private theorem index_on_component {u : ZMod n → Plane} (reg : ∀ i, (u i).1≠(u (i+1)).1) {a b : Plane}
    (off : a∉boundaryTrace u id) (mem : b∈connectedComponentIn (boundaryTrace u id)ᶜ a) :
    crossingIndex u b=crossingIndex u a := by
  apply (isPreconnected_connectedComponentIn (F:=(boundaryTrace u id)ᶜ) (x:=a)).induction₂
    (fun i j => crossingIndex u i=crossingIndex u j) _ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) mem (mem_connectedComponentIn off)
  intro x hx
  exact mem_nhdsWithin_of_mem_nhds ((index_locally_constant reg (connectedComponentIn_subset _ _ hx)).mono (fun _ h => h.symm))

theorem polygon_indices {u : ZMod n → Plane} (size : 3≤n) (draw : Drawing (polygonGraph n) u)
    (reg : ∀ i, (u i).1≠(u (i+1)).1) {a b : Plane} (ha : a∉boundaryTrace u id) (hb : b∉boundaryTrace u id) :
    b∈connectedComponentIn (boundaryTrace u id)ᶜ a ↔ crossingIndex u b=crossingIndex u a := by
  let F := boundaryTrace u id
  obtain ⟨l,lo,r,ro,_,_,_,cover⟩ := polygonJordan_two_components size u draw
  have casesOf {x : Plane} (off : x∉F) :
      x∈connectedComponentIn Fᶜ l ∨ x∈connectedComponentIn Fᶜ r := by
    change x∈connectedComponentIn Fᶜ l ∪ connectedComponentIn Fᶜ r; rw [show _=Fᶜ from cover]; exact off
  have value {x : Plane} (off : x∉F) : crossingIndex u x=crossingIndex u l ∨ crossingIndex u x=crossingIndex u r :=
    (casesOf off).imp (index_on_component reg lo) (index_on_component reg ro)
  have diff : crossingIndex u l≠crossingIndex u r := by
    obtain ⟨v,hv,w,hw,ne⟩ := index_jump size draw reg
    intro eq
    exact ne (((value hv).elim id (fun e => e.trans eq.symm)).trans ((value hw).elim id (fun e => e.trans eq.symm)).symm)
  refine ⟨index_on_component reg ha,fun same => ?_⟩
  rcases casesOf ha with aL|aR <;> rcases casesOf hb with bL|bR
  · exact connectedComponentIn_eq aL ▸ bL
  · exact False.elim (diff ((index_on_component reg lo aL).symm.trans (same.symm.trans (index_on_component reg ro bR))))
  · exact False.elim (diff ((index_on_component reg lo bL).symm.trans (same.trans (index_on_component reg ro aR))))
  · exact connectedComponentIn_eq aR ▸ bR

/-- Con abscisas fijas, el índice de un punto que evita los segmentos
se conserva en un entorno del dibujo, incluso en la prolongación de un lado. -/
private theorem stable_index (u : ZMod n → Plane) (reg : ∀ i, (u i).1≠(u (i+1)).1)
    {q : ℝ → ZMod n → Plane} (start : ∀ i, q 0 i=u i) (fixed : ∀ t i, (q t i).1=(u i).1)
    (cont : ∀ i, Continuous (fun t => q t i)) (w : ℝ → Plane) (cw : Continuous w)
    (wx : ∀ t, (w t).1=(w 0).1) (clear : w 0∉boundaryTrace u id) :
    ∀ᶠ t in 𝓝 (0:ℝ), w t∉boundaryTrace (q t) id ∧ crossingIndex (q t) (w t)=crossingIndex u (w 0) := by
  have each (i : ZMod n) : ∀ᶠ t in 𝓝 (0:ℝ), w t∉edgeSegment (q t) i ∧
      sideIndex (q t i) (q t (i+1)) (w t)=sideIndex (u i) (u (i+1)) (w 0) := by
    have notSeg := fun h => clear (mem_trace.mpr ⟨i,h⟩)
    have nr (t) : (q t i).1≠(q t (i+1)).1 := by simp only [fixed,reg,ne_eq,not_false_eq_true]
    by_cases within : (w 0).1∈uIcc (u i).1 (u (i+1)).1
    · have ne : (w 0).2≠lineHeight (u i) (u (i+1)) (w 0).1 := fun e => notSeg ((segment_iff_height (reg i)).mpr ⟨within,e⟩)
      let h (t : ℝ) := lineHeight (q t i) (q t (i+1)) (w t).1
      have hc : Continuous h := by
        dsimp [h,lineHeight]; simp only [fixed,wx]; fun_prop
      have at0 : h 0=lineHeight (u i) (u (i+1)) (w 0).1 := by simp only [h,start]
      rcases lt_or_gt_of_ne ne with below|above
      · have strict := (continuous_snd.comp cw).continuousAt.eventually_lt hc.continuousAt (at0 ▸ below)
        filter_upwards [strict] with t ht
        exact ⟨fun on => ht.ne ((segment_iff_height (nr t)).mp on).2,
          by simp only [sideIndex,wx,fixed,if_pos below]; rw [if_pos (show (w t).2<_ from (wx t) ▸ ht)]⟩
      · have strict := hc.continuousAt.eventually_lt (continuous_snd.comp cw).continuousAt (at0 ▸ above)
        filter_upwards [strict] with t ht
        exact ⟨fun on => ht.ne ((segment_iff_height (nr t)).mp on).2.symm,
          by simp only [sideIndex,wx,fixed,if_neg (not_lt_of_gt above)]; rw [if_neg (not_lt_of_gt (show _<(w t).2 from (wx t) ▸ ht))]⟩
    · apply Filter.Eventually.of_forall
      intro t
      refine ⟨fun on => within (by simpa only [fixed,wx] using ((segment_iff_height (nr t)).mp on).1),?_⟩
      by_cases al : (u i).1 ≤ (w 0).1
      · have bl : (u (i+1)).1 ≤ (w 0).1 := le_of_not_gt (fun bh => within (mem_uIcc_of_le al bh.le))
        simp [sideIndex,fixed,wx,al,bl]
      · have br : ¬(u (i+1)).1 ≤ (w 0).1 := fun bl => within (mem_uIcc_of_ge bl (le_of_not_ge al))
        simp [sideIndex,fixed,wx,al,br]
  filter_upwards [eventually_all.mpr each] with t good
  exact ⟨fun h => by obtain ⟨i,mem⟩ := mem_trace.mp h; exact (good i).1 mem,
    by simp only [crossingIndex_eq_sum]; exact Finset.sum_congr rfl (fun i _ => (good i).2)⟩

def rimPair {V : Type*} (c : ZMod n ↪ V) (u v : V) : Prop :=
  ∃ i, (u=c i ∧ v=c (i+1)) ∨ (v=c i ∧ u=c (i+1))

omit [NeZero n] in
theorem avoid_rim {V : Type*} {G : SimpleGraph V} {p : V → Plane} (draw : Drawing G p)
    {c : ZMod n ↪ V} (rim : ∀ i, G.Adj (c i) (c (i+1))) {u v : V} (edge : G.Adj u v)
    (off : ¬rimPair c u v) : openSegment ℝ (p u) (p v) ⊆ (boundaryTrace p c)ᶜ := by
  intro z member hit
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  have ne (j) : p (c j)≠z := fun eq => no_vertex_in_edge draw edge (c j) (eq ▸ member)
  exact disjoint_left.mp (draw.2.2 _ _ _ _ edge (rim i) (fun e => off ⟨i,Or.inl e⟩)
    (fun e => off ⟨i,Or.inr ⟨e.2,e.1⟩⟩)) member (mem_openSegment_of_ne_left_right (ne _) (ne _) hi)

private theorem perturb_face {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → Plane}
    (draw : Drawing G p) (xs : Function.Injective (fun i => (p i).1)) (size : 3≤n)
    {c : ZMod n ↪ V} (rim : ∀ i, G.Adj (c i) (c (i+1))) {z : Plane} (off : z∉drawingTrace G p)
    (face : frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c) :
    ∃ q : V → Plane, GeneralPosition q ∧ Drawing G q ∧ z∉drawingTrace G q ∧
      frontier (connectedComponentIn (drawingTrace G q)ᶜ z)=boundaryTrace q c := by
  classical
  let u := p ∘ c
  let q := perturb p
  let U (t : ℝ) := q t ∘ c
  let F := boundaryTrace u id
  have reg (i) : (u i).1≠(u (i+1)).1 := xs.ne (rim i).ne
  have reg' (t : ℝ) (i) : (U t i).1≠(U t (i+1)).1 := reg i
  have drawingPoly {v : V → Plane} (d : Drawing G v) : Drawing (polygonGraph n) (v ∘ c) := by
    apply restrict_drawing c _ d
    rintro i j ⟨_,h|h⟩
    · exact h ▸ rim i
    · exact h ▸ (rim j).symm
  have R := (chosen_region_of_cycle rim off face).2
  have clearZ : z∉F := fun h => by
    obtain ⟨i,inside⟩ := mem_trace.mp h
    exact off (Or.inr ⟨_,_,rim i,inside⟩)
  have stable (w : ℝ → Plane) (cw : Continuous w) (fixed : ∀ t, (w t).1=(w 0).1)
      (clear : w 0∉F) := stable_index u reg (q:=U) (fun i => perturb_zero p (c i))
        (fun _ _ => rfl) (fun i => perturb_cont p (c i)) w cw fixed clear
  have zStable := stable (fun _ => z) continuous_const (fun _ => rfl) clearZ
  have outside (w : ℝ → Plane) (cw : Continuous w) (fixed : ∀ t, (w t).1=(w 0).1)
      (clear : w 0∉F) (on : w 0∈drawingTrace G p) :
      ∀ᶠ t in 𝓝 (0:ℝ), w t∉connectedComponentIn (boundaryTrace (U t) id)ᶜ z := by
    have unequal : crossingIndex u (w 0) ≠ crossingIndex u z :=
      fun h => R ((polygon_indices size (drawingPoly draw) reg clearZ clear).mpr h) on
    filter_upwards [stable w cw fixed clear,zStable] with t h k
    exact fun m => unequal (h.2.symm.trans ((index_on_component (reg' t) k.1 m).trans k.2))
  let R' (t : ℝ) := connectedComponentIn (boundaryTrace (U t) id)ᶜ z
  have verts (i : V) : ∀ᶠ t in 𝓝 (0:ℝ), i∉range c → q t i∉R' t := by
    by_cases h : i∉range c
    · have good := outside (fun t => q t i) (perturb_cont p i) (fun _ => rfl)
        (by change perturb p 0 i ∉ boundaryTrace p c; rw [perturb_zero]; exact vertex_off_trace draw rim h)
        (by change perturb p 0 i ∈ drawingTrace G p; rw [perturb_zero]; exact Or.inl ⟨_,rfl⟩)
      exact good.mono (fun _ a _ => a)
    · exact .of_forall (fun _ a => False.elim (h a))
  let mid (i j : V) (t : ℝ) := (1/2:ℝ) • q t i + (1/2:ℝ) • q t j
  have member (i j : V) (t : ℝ) : mid i j t∈openSegment ℝ (q t i) (q t j) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have mids (i j : V) : ∀ᶠ t in 𝓝 (0:ℝ), G.Adj i j → ¬rimPair c i j → mid i j t∉R' t := by
    by_cases h : G.Adj i j ∧ ¬rimPair c i j
    · have old : mid i j 0∈openSegment ℝ (p i) (p j) := by simpa only [q,perturb_zero] using member i j 0
      have go := outside (mid i j) (by dsimp [mid,q,perturb]; fun_prop) (fun _ => rfl)
        (avoid_rim draw rim h.1 h.2 old) (Or.inr ⟨_,_,h.1,openSegment_subset_segment ℝ _ _ old⟩)
      exact go.mono (fun _ a _ _ => a)
    · exact .of_forall (fun _ e f => False.elim (h ⟨e,f⟩))
  obtain ⟨t,⟨gp,d⟩,⟨zClear,_⟩,vs,es⟩ := ((perturb_drawing draw xs).and (mem_nhdsWithin_of_mem_nhds
    (zStable.and ((eventually_all.mpr verts).and (eventually_all.mpr (fun i => eventually_all.mpr (mids i))))))).exists
  have safe (i : V) : q t i∉R' t := by
    by_cases h : i∈range c
    · obtain ⟨j,rfl⟩ := h
      exact fun mem => connectedComponentIn_subset _ _ mem (mem_trace.mpr ⟨j,left_mem_segment ..⟩)
    · exact vs i h
  have dis : R' t ⊆ (drawingTrace G (q t))ᶜ := by
    rintro x m (⟨i,rfl⟩|⟨i,j,e,seg⟩)
    · exact safe i m
    · by_cases h : rimPair c i j
      · rcases h with ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
        · exact connectedComponentIn_subset _ _ m (mem_trace.mpr ⟨k,seg⟩)
        · exact connectedComponentIn_subset _ _ m (mem_trace.mpr ⟨k,by change x∈segment ℝ _ _; rw [segment_symm]; exact seg⟩)
      have qi : q t i≠x := fun eq => safe i (eq ▸ m)
      have qj : q t j≠x := fun eq => safe j (eq ▸ m)
      have path := (convex_openSegment (q t i) (q t j)).isPreconnected.subset_connectedComponentIn
        (mem_openSegment_of_ne_left_right qi qj seg) (avoid_rim d rim e h)
      apply es i j e h
      change mid i j t∈connectedComponentIn (boundaryTrace (U t) id)ᶜ z
      rw [connectedComponentIn_eq m]; exact path (member i j t)
  obtain ⟨a,_,b,_,_,fa,fb,cover⟩ := polygonJordan_two_components size (U t) (drawingPoly d)
  have frontierR : frontier (R' t)=boundaryTrace (U t) id := by
    have v : z∈connectedComponentIn (boundaryTrace (U t) id)ᶜ a ∪ connectedComponentIn (boundaryTrace (U t) id)ᶜ b := by
      rw [cover]; exact zClear
    rcases v with h|h
    · exact (congrArg frontier (connectedComponentIn_eq h)).symm.trans fa
    · exact (congrArg frontier (connectedComponentIn_eq h)).symm.trans fb
  have here : z∈R' t := mem_connectedComponentIn zClear
  have eq := component_of_frontier (PolygonSeparation.trace_closed (U t)).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn dis (show frontier (R' t) ⊆ drawingTrace G (q t) by
      rw [frontierR]; intro x m; obtain ⟨i,h⟩ := mem_trace.mp m; exact Or.inr ⟨_,_,rim i,h⟩) here
  exact ⟨q t,gp,d,dis here,(congrArg frontier eq).trans frontierR⟩

omit [NeZero n] in
/-- Un cambio lineal de coordenadas transporta la región marcada y
toda su frontera en el dibujo original. -/
theorem chosen_face_coordinates {V : Type*} {G : SimpleGraph V} {p : V → Plane} {c : ZMod n ↪ V}
    (e : Plane ≃L[ℝ] Plane) {z : Plane} (off : z∉drawingTrace G p)
    (face : frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c) :
    e z∉drawingTrace G (e ∘ p) ∧
      frontier (connectedComponentIn (drawingTrace G (e ∘ p))ᶜ (e z))=boundaryTrace (e ∘ p) c := by
  have image := image_drawingTrace (J:=G) (p:=p) (f:=e) (fun i j _ => image_segment ℝ e.toLinearMap.toAffineMap _ _)
  have compl : e '' (drawingTrace G p)ᶜ=(drawingTrace G (e ∘ p))ᶜ := (e.toEquiv.image_compl _).trans (congrArg compl image)
  have outside : e z∉drawingTrace G (e ∘ p) := by
    change e z∈(drawingTrace G (e ∘ p))ᶜ; rw [←compl]; exact mem_image_of_mem _ off
  have cc := e.toHomeomorph.image_connectedComponentIn (show z∈(drawingTrace G p)ᶜ from off)
  change e '' _ = connectedComponentIn (e '' (drawingTrace G p)ᶜ) (e z) at cc
  rw [compl] at cc
  have border : frontier (connectedComponentIn (drawingTrace G (e ∘ p))ᶜ (e z))=boundaryTrace (e ∘ p) c := by
    rw [←cc,←show e '' frontier _=frontier (e '' connectedComponentIn (drawingTrace G p)ᶜ z) from e.toHomeomorph.image_frontier _,face]
    simp only [boundaryTrace,image_iUnion,Function.comp_apply]
    apply congrArg (fun sets : ZMod n → Set Plane => ⋃ i, sets i)
    funext i; exact image_segment ℝ e.toLinearMap.toAffineMap _ _
  exact ⟨outside,border⟩

/-- Una perturbación del dibujo con abscisas distintas da posición general. -/
theorem exists_general_position_of_abscissas {V : Type*} [Finite V] {G : SimpleGraph V} {p : V → Plane}
    (draw : Drawing G p) (xs : Function.Injective (fun i => (p i).1)) :
    ∃ q, GeneralPosition q ∧ Drawing G q := by
  obtain ⟨t,h⟩ := (perturb_drawing draw xs).exists
  exact ⟨perturb p t,h⟩

/-- Todo dato de entrada del resultado 2 se puede llevar a posición
general conservando el ciclo como frontera de una cara. -/
theorem general_position_with_chosen_face {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → Plane}
    (draw : Drawing G p) (size : 3≤n) {c : ZMod n ↪ V} (rim : ∀ i, G.Adj (c i) (c (i+1)))
    {z : Plane} (off : z∉drawingTrace G p) (face : frontier (connectedComponentIn (drawingTrace G p)ᶜ z)=boundaryTrace p c) :
    ∃ q : V → Plane, ∃ y ∉ drawingTrace G q, GeneralPosition q ∧ Drawing G q ∧
      frontier (connectedComponentIn (drawingTrace G q)ᶜ y)=boundaryTrace q c := by
  classical
  let bad (t : V×V) := ((p t.2).2-(p t.1).2)/((p t.1).1-(p t.2).1)
  obtain ⟨k,avoid⟩ := (finite_range bad).exists_not_mem
  let shear := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ) (k • ContinuousLinearMap.id ℝ ℝ)
  let e := shear.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have xs : Function.Injective (fun i => (e (p i)).1) := by
    intro i j eq
    change (p i).2+k*(p i).1=(p j).2+k*(p j).1 at eq
    by_cases h : (p i).1=(p j).1
    · exact draw.1 (Prod.ext h (by rw [h] at eq; linarith))
    · exact False.elim (avoid ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)
  obtain ⟨outside,border⟩ := chosen_face_coordinates e off face
  obtain ⟨q,gp,d,h,f⟩ := perturb_face (draw_affine draw e.toLinearEquiv.toAffineEquiv) xs size rim outside border
  exact ⟨q,_,h,gp,d,f⟩

end
end PlanarWL.Tutte.Fary.Wood
