import PlanarWL.TutteDisks
import Mathlib.Analysis.Convex.Topology

/-! Geometría del corte por el ciclo elegido en el dibujo original.
Las componentes de G−F están en regiones del complemento de la línea
poligonal. Sus contactos con F están en la frontera de esas regiones. -/

namespace PlanarWL.Tutte

variable {V : Type*} {G : SimpleGraph V} {p : V → ℝ × ℝ} {n : ℕ} {c : ZMod n → V}

theorem no_vertex_in_edge (draw : Drawing G p) {x y : V} (e : G.Adj x y) (u : V) :
    p u ∉ openSegment ℝ (p x) (p y) := by
  by_cases hx : u = x
  · subst u; exact fun h => e.ne (draw.1 (left_mem_openSegment_iff.mp h))
  by_cases hy : u = y
  · subst u; exact fun h => e.ne (draw.1 (right_mem_openSegment_iff.mp h))
  exact draw.2.1 x y u e hx hy

theorem vertex_off_trace (draw : Drawing G p) (rim : ∀ i, G.Adj (c i) (c (i+1))) {x : V}
    (off : x ∉ Set.range c) : p x ∉ boundaryTrace p c := by
  intro h
  obtain ⟨i,inside⟩ := Set.mem_iUnion.mp h
  have ne (j) : p (c j) ≠ p x := fun eq => off ⟨j,draw.1 eq⟩
  exact no_vertex_in_edge draw (rim i) x (mem_openSegment_of_ne_left_right (ne i) (ne (i+1)) inside)

private theorem edge_off_trace (draw : Drawing G p) {x y : V} (xy : G.Adj x y) (off : x ∉ Set.range c)
    (rim : ∀ i, G.Adj (c i) (c (i+1))) : openSegment ℝ (p x) (p y) ⊆ (boundaryTrace p c)ᶜ := by
  intro z inEdge onRim
  obtain ⟨i,inside⟩ := Set.mem_iUnion.mp onRim
  have ne (j) : p (c j) ≠ z := fun eq => no_vertex_in_edge draw xy (c j) (eq ▸ inEdge)
  have crossings := draw.2.2 x y (c i) (c (i+1)) xy (rim i) (fun h => off ⟨i,h.1.symm⟩)
    (fun h => off ⟨i+1,h.1.symm⟩)
  exact Set.disjoint_left.mp crossings inEdge (mem_openSegment_of_ne_left_right (ne _) (ne _) inside)

/-- El interior de una arista que parte de un vértice ajeno al ciclo
queda en la misma componente del complemento del ciclo que ese vértice. -/
theorem openEdge_in_region (draw : Drawing G p) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    {x y : V} (edge : G.Adj x y) (off : x ∉ Set.range c) :
    openSegment ℝ (p x) (p y) ⊆ connectedComponentIn (boundaryTrace p c)ᶜ (p x) := by
  let E := openSegment ℝ (p x) (p y)
  have touch : p x ∈ closure E := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  have pre : IsPreconnected (insert (p x) E) := (convex_openSegment (𝕜 := ℝ) (p x) (p y)).isPreconnected.subset_closure
    (Set.subset_insert _ _) (Set.insert_subset touch subset_closure)
  exact (Set.subset_insert _ _).trans (pre.subset_connectedComponentIn (Set.mem_insert _ _)
    (Set.insert_subset (vertex_off_trace draw rim off) (edge_off_trace draw edge off rim)))

/-- Un camino del grafo que evita los clavos se dibuja en el complemento
de la traza cerrada. Por tanto sus extremos pertenecen a una misma región. -/
theorem patch_in_region (draw : Drawing G p) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    {x y : {v // v ∉ Set.range c}} (reach : (G.induce (Set.range c)ᶜ).Reachable x y) :
    p y ∈ connectedComponentIn (boundaryTrace p c)ᶜ (p x) := by
  obtain ⟨walk⟩ := reach
  have joined {u v : {t // t ∉ Set.range c}} (w : (G.induce (Set.range c)ᶜ).Walk u v) :
      JoinedIn (boundaryTrace p c)ᶜ (p u) (p v) := by
    induction w with
    | @nil a => exact JoinedIn.refl (vertex_off_trace draw rim a.property)
    | @cons a b v edge rest ih =>
      have line : segment ℝ (p a) (p b) ⊆ (boundaryTrace p c)ᶜ :=
        (openSegment_subset_iff_segment_subset (vertex_off_trace draw rim a.property)
          (vertex_off_trace draw rim b.property)).mp (edge_off_trace draw edge a.property rim)
      exact (JoinedIn.of_segment_subset line).trans ih
  obtain ⟨path,avoids⟩ := joined walk
  have whole : Set.range path ⊆ (boundaryTrace p c)ᶜ := fun _ ⟨t,eq⟩ => eq ▸ avoids t
  exact (isConnected_range path.continuous).isPreconnected.subset_connectedComponentIn
    ⟨0,path.source⟩ whole ⟨1,path.target⟩

/-- Si un vértice de la componente toca un clavo, ese clavo pertenece
a la frontera de la región plana donde vive la componente. -/
theorem contact_on_region_frontier (draw : Drawing G p) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    {x y : {v // v ∉ Set.range c}} (reach : (G.induce (Set.range c)ᶜ).Reachable x y)
    (j : ZMod n) (edge : G.Adj y (c j)) :
    p (c j) ∈ frontier (connectedComponentIn (boundaryTrace p c)ᶜ (p x)) := by
  let R := connectedComponentIn (boundaryTrace p c)ᶜ (p y)
  let E := openSegment ℝ (p y) (p (c j))
  have region : E ⊆ R := openEdge_in_region draw rim edge y.property
  have closureR : p (c j) ∈ closure R := closure_mono region
    (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))
  have on : p (c j) ∈ boundaryTrace p c := Set.mem_iUnion.mpr ⟨j,left_mem_segment ℝ _ _⟩
  have outside : p (c j) ∉ R := fun h => connectedComponentIn_subset _ _ h on
  rw [connectedComponentIn_eq (patch_in_region draw rim reach)]
  exact ⟨closureR,fun h => outside (interior_subset h)⟩

structure CutRegions (G : SimpleGraph V) (p : V → ℝ × ℝ) (c : ZMod n → V) : Prop where
  inside : ∀ x y : {v // v ∉ Set.range c}, (G.induce (Set.range c)ᶜ).Reachable x y →
    p y ∈ connectedComponentIn (boundaryTrace p c)ᶜ (p x)
  contacts : ∀ x y : {v // v ∉ Set.range c}, (G.induce (Set.range c)ᶜ).Reachable x y →
    ∀ j, G.Adj y (c j) → p (c j) ∈ frontier (connectedComponentIn (boundaryTrace p c)ᶜ (p x))

theorem cutRegions (draw : Drawing G p) (rim : ∀ i, G.Adj (c i) (c (i+1))) : CutRegions G p c :=
  ⟨fun _ _ h => patch_in_region draw rim h,fun _ _ h => contact_on_region_frontier draw rim h⟩

section FacialDisk

variable [Fintype V] [NeZero n]

/-- Restricción a un conjunto de vértices con los lados del ciclo como
únicas aristas entre dos puntos del borde. -/
def sideGraph (G : SimpleGraph V) (c : ZMod n ↪ V) (S : Set V) : SimpleGraph S where
  Adj x y := G.Adj x.val y.val ∧ (x.val ∉ Set.range c ∨ y.val ∉ Set.range c ∨
    ∃ i, (x.val = c i ∧ y.val = c (i+1)) ∨ (y.val = c i ∧ x.val = c (i+1)))
  symm := by
    rintro x y ⟨edge, hx | hy | ⟨i,a | b⟩⟩
    · exact ⟨edge.symm,Or.inr (Or.inl hx)⟩
    · exact ⟨edge.symm,Or.inl hy⟩
    · exact ⟨edge.symm,Or.inr (Or.inr ⟨i,Or.inr a⟩)⟩
    · exact ⟨edge.symm,Or.inr (Or.inr ⟨i,Or.inl b⟩)⟩
  loopless := fun x h => G.loopless x.val h.1

def cutGraph (G : SimpleGraph V) (c : ZMod n ↪ V) (k : ℕ) : SimpleGraph (diskVertices G c k) :=
  sideGraph G c (diskVertices G c k)

def polygonGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ (j = i+1 ∨ i = j+1)
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1 rfl

variable {pin : ZMod n ↪ V} {k : ℕ}

omit [NeZero n] in
theorem cutGraph_step (edges : ∀ i, G.Adj (pin i) (pin (i+1))) (i : ZMod n) :
    (cutGraph G pin k).Adj (diskPin G pin k i) (diskPin G pin k (i+1)) :=
  ⟨edges i,Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩

def facialDiskOfOuter (edges : ∀ i, G.Adj (pin i) (pin (i+1)))
    (outside : OuterCycle (cutGraph G pin k) (diskPin G pin k)) : FacialDisk G pin k where
  graph := cutGraph G pin k
  rim := polygonGraph n
  steps i := ⟨fun eq => (edges i).ne (congrArg pin eq),Or.inl rfl⟩
  consecutive _ _ h := h.2
  edges i j edge := by
    rcases edge.2 with rfl | rfl
    · exact cutGraph_step edges i
    · exact (cutGraph_step edges j).symm
  localAdj x y off := ⟨fun h => h.1,fun h => ⟨h,Or.inl fun ⟨i,eq⟩ => off ⟨i,Subtype.ext eq⟩⟩⟩
  outer := outside

omit [Fintype V] [NeZero n] in
/-- Todo lado del polígono libre de vértices interiores subsiste como
componente del complemento del grafo recortado, aunque sea acotado. -/
theorem region_after_side (draw : Drawing G p) (edges : ∀ i, G.Adj (pin i) (pin (i+1)))
    (S : Set V) (rim : ∀ i, pin i ∈ S)
    (a : ℝ × ℝ) (ha : a ∉ boundaryTrace p pin)
    (avoids : ∀ x : S, x.val ∉ Set.range pin →
      p x ∉ connectedComponentIn (boundaryTrace p pin)ᶜ a) :
    let trace := drawingTrace (sideGraph G pin S) (fun x => p x.val)
    a ∉ trace ∧ connectedComponentIn traceᶜ a = connectedComponentIn (boundaryTrace p pin)ᶜ a := by
  let J := sideGraph G pin S
  let q (x : S) := p x
  let F := boundaryTrace p pin
  let R := connectedComponentIn Fᶜ a
  have onRim (i : ZMod n) : p (pin i) ∈ F := Set.mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩
  have offVertex (x : S) : q x ∉ R := by
    by_cases h : x.val ∈ Set.range pin
    · obtain ⟨i,eq⟩ := h
      have mem : q x ∈ F := by change p x.val ∈ F; rw [← eq]; exact onRim i
      exact fun hr => connectedComponentIn_subset _ _ hr mem
    · exact avoids x h
  have offEdge (x y : S) (adj : G.Adj x.val y.val) (off : x.val ∉ Set.range pin)
      {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (q x) (q y)) : z ∉ R := by
    have inside := openEdge_in_region draw edges adj off hz
    intro inR
    apply offVertex x
    change q x ∈ connectedComponentIn Fᶜ a
    rw [connectedComponentIn_eq inR,← connectedComponentIn_eq inside]
    exact mem_connectedComponentIn (vertex_off_trace draw edges off)
  have avoidsTrace : R ⊆ (drawingTrace J q)ᶜ := by
    intro z inR onTrace
    rcases onTrace with ⟨x,rfl⟩ | ⟨x,y,adj,hz⟩
    · exact offVertex x inR
    have nx : q x ≠ z := fun eq => offVertex x (eq ▸ inR)
    have ny : q y ≠ z := fun eq => offVertex y (eq ▸ inR)
    have interior := mem_openSegment_of_ne_left_right nx ny hz
    change (sideGraph G pin S).Adj x y at adj
    rcases adj.2 with off | off | ⟨i,h | h⟩
    · exact offEdge x y adj.1 off interior inR
    · exact offEdge y x adj.1.symm off (by rwa [openSegment_symm ℝ (q y) (q x)]) inR
    · exact connectedComponentIn_subset _ _ inR (Set.mem_iUnion.mpr ⟨i,by simpa only [q,h.1,h.2] using hz⟩)
    · exact connectedComponentIn_subset _ _ inR (Set.mem_iUnion.mpr ⟨i,by simpa only [q,h.1,h.2,segment_symm ℝ (p (pin (i+1))) _] using hz⟩)
  have includes : F ⊆ drawingTrace J q := by
    intro z on
    obtain ⟨i,inside⟩ := Set.mem_iUnion.mp on
    exact Or.inr ⟨⟨pin i,rim i⟩,⟨pin (i+1),rim _⟩,⟨edges i,Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩,inside⟩
  have same : connectedComponentIn (drawingTrace J q)ᶜ a = R :=
    (connectedComponentIn_mono a (Set.compl_subset_compl.mpr includes)).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ha) avoidsTrace)
  exact ⟨avoidsTrace (mem_connectedComponentIn ha),same⟩

omit [NeZero n] in
theorem region_after_cut (draw : Drawing G p) (edges : ∀ i, G.Adj (pin i) (pin (i+1)))
    (a : ℝ × ℝ) (ha : a ∉ boundaryTrace p pin)
    (avoids : ∀ x : diskVertices G pin k, x.val ∉ Set.range pin →
      p x ∉ connectedComponentIn (boundaryTrace p pin)ᶜ a) :
    let trace := drawingTrace (cutGraph G pin k) (fun x => p x.val)
    a ∉ trace ∧ connectedComponentIn traceᶜ a = connectedComponentIn (boundaryTrace p pin)ᶜ a :=
  region_after_side draw edges (diskVertices G pin k) (fun i => Or.inl ⟨i,rfl⟩) a ha avoids

omit [NeZero n] in
theorem cut_drawing (draw : Drawing G p) :
    Drawing (cutGraph G pin k) (fun x => p x.val) :=
  restrict_drawing (G := cutGraph G pin k) ⟨Subtype.val,Subtype.val_injective⟩ (fun h => h.1) draw

omit [NeZero n] in
/-- Si el lado libre ya es no acotado, el dibujo original tiene el borde exterior pedido. -/
theorem outer_of_unbounded_region (draw : Drawing G p) (edges : ∀ i, G.Adj (pin i) (pin (i+1)))
    (a : ℝ × ℝ) (ha : a ∉ boundaryTrace p pin)
    (unbounded : ¬ Bornology.IsBounded (connectedComponentIn (boundaryTrace p pin)ᶜ a))
    (front : frontier (connectedComponentIn (boundaryTrace p pin)ᶜ a) = boundaryTrace p pin)
    (avoids : ∀ x : diskVertices G pin k, x.val ∉ Set.range pin →
      p x ∉ connectedComponentIn (boundaryTrace p pin)ᶜ a) :
    OuterCycle (cutGraph G pin k) (diskPin G pin k) := by
  obtain ⟨off,same⟩ := region_after_cut draw edges a ha avoids
  exact ⟨_,a,cut_drawing draw,off,same ▸ unbounded,same ▸ front⟩

/-- El lado exterior ya está vacío en el dibujo original para esta componente. -/
def HasExteriorRegion (G : SimpleGraph V) (pin : ZMod n ↪ V) (k : ℕ) (p : V → ℝ × ℝ) : Prop :=
  ∃ a ∉ boundaryTrace p pin,
    let R := connectedComponentIn (boundaryTrace p pin)ᶜ a
    ¬ Bornology.IsBounded R ∧ frontier R = boundaryTrace p pin ∧
      ∀ x : diskVertices G pin k, x.val ∉ Set.range pin → p x ∉ R

omit [NeZero n] in
theorem outer_of_exterior_region (draw : Drawing G p) (edges : ∀ i, G.Adj (pin i) (pin (i+1)))
    (region : HasExteriorRegion G pin k p) : OuterCycle (cutGraph G pin k) (diskPin G pin k) := by
  obtain ⟨a,ha,unbounded,front,avoids⟩ := region
  exact outer_of_unbounded_region draw edges a ha unbounded front avoids

end FacialDisk

end PlanarWL.Tutte
