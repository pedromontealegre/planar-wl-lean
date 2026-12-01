import PlanarWL.DiskPathIndex
import PlanarWL.FacialPaths
import PlanarWL.FaryWoodDisk

/-! Separación de dos pares alternados en un lado de un contorno poligonal.
Se cierra el primer paseo con cada uno de los dos arcos del borde. Los índices
de las dos cadenas cerradas suman el índice de Jordan del contorno. El otro
paseo transporta uno de los índices incluso cuando un vértice toca el borde. -/

namespace PlanarWL.Tutte.DiskPaths

open Set Filter PolygonSeparation
open scoped Topology Classical
noncomputable section

private theorem value_on {S : Set Plane} (conn : IsPreconnected S) {f : Plane → ℤ}
    (fixed : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = f x) {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  apply conn.induction₂ (fun a b => f a = f b) _ (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) hx hy
  intro a ha
  exact mem_nhdsWithin_of_mem_nhds ((fixed a ha).mono (fun _ h => h.symm))

private theorem value_at_closure {S : Set Plane} {x : Plane} {f : Plane → ℤ} {v : ℤ}
    (atBoundary : x ∈ closure S) (fixed : ∀ᶠ y in 𝓝 x, f y = f x) (value : ∀ y ∈ S, f y = v) :
    f x = v := by
  obtain ⟨y,hy,member⟩ := mem_closure_iff_nhds.mp atBoundary {y | f y = f x} fixed
  exact hy.symm.trans (value y member)

private theorem index_on_side {n : ℕ} [NeZero n] {u : ZMod n → Plane}
    (reg : ∀ h, (u h).1 ≠ (u (h+1)).1) {s x : Plane} (hs : s ∉ boundaryTrace u id)
    (hx : x ∈ connectedComponentIn (boundaryTrace u id)ᶜ s) : crossingIndex u x = crossingIndex u s :=
  value_on isPreconnected_connectedComponentIn
    (fun _ h => index_locally_constant reg (connectedComponentIn_subset _ _ h)) hx (mem_connectedComponentIn hs)

/-- El otro valor del índice se alcanza en una componente cuya frontera es el contorno. -/
private theorem opposite_side {n : ℕ} [NeZero n] {u : ZMod n → Plane} (size : 3 ≤ n)
    (rim : Drawing (polygonGraph n) u) (reg : ∀ h, (u h).1 ≠ (u (h+1)).1) {z : Plane}
    (outside : z ∉ boundaryTrace u id) :
    let F := boundaryTrace u id
    ∃ o ∉ F, crossingIndex u z ≠ crossingIndex u o ∧ F ⊆ closure (connectedComponentIn Fᶜ o) ∧
      closure (connectedComponentIn Fᶜ z) ⊆ (connectedComponentIn Fᶜ o)ᶜ := by
  obtain ⟨s,hs,t,ht,jump⟩ := index_jump size rim reg
  obtain ⟨o,ho,diff⟩ : ∃ o ∉ boundaryTrace u id, crossingIndex u z ≠ crossingIndex u o := by
    by_cases same : crossingIndex u z = crossingIndex u s
    · exact ⟨t,ht,fun eq => jump (same.symm.trans eq)⟩
    · exact ⟨s,hs,same⟩
  have border := frontier_component (trace_connected u).nonempty (trace_closed u)
    (trace_connected u).isPreconnected (polygon_flat size u rim) ho
  refine ⟨o,ho,diff,border.symm.subset.trans frontier_subset_closure,?_⟩
  exact closure_minimal (fun _ hr hO => diff ((index_on_side reg outside hr).symm.trans (index_on_side reg ho hO)))
    (trace_closed u).isOpen_compl.connectedComponentIn.isClosed_compl

/-- En el segundo paseo se lee el primer índice donde está definido, y se
deduce del segundo índice en los vértices que tocan el primer arco. -/
private def pathValue (U : Set Plane) (L M : Plane → ℤ) (r : ℤ) (x : Plane) : ℤ :=
  if x ∈ U then r - M x else L x

private theorem pathValue_at_end {U E : Set Plane} {L M : Plane → ℤ} {r : ℤ} {x t : Plane}
    (hx : x ∈ closure E) (ht : t ∈ E) (conn : IsPreconnected E)
    (sum : L t + M t = r)
    (alongL : ∀ y ∈ E, ∀ᶠ w in 𝓝 y, L w = L y) (alongM : ∀ y ∈ E, ∀ᶠ w in 𝓝 y, M w = M y)
    (left : x ∉ U → ∀ᶠ w in 𝓝 x, L w = L x) (right : x ∈ U → ∀ᶠ w in 𝓝 x, M w = M x) :
    pathValue U L M r x = L t := by
  by_cases on : x ∈ U
  · have h := value_at_closure hx (right on) (fun _ hy => value_on conn alongM hy ht)
    simp only [pathValue,if_pos on]
    omega
  · exact (if_neg on).trans (value_at_closure hx (left on) (fun _ hy => value_on conn alongL hy ht))

/-- Cada arista del paseo tiene su interior en la región marcada. -/
def WalkInRegion {X : Type} {J : SimpleGraph X} {a b : X} (p : X → Plane)
    (walk : J.Walk a b) (R : Set Plane) : Prop :=
  ∀ h, h < walk.length → openSegment ℝ (p (walk.getVert h)) (p (walk.getVert (h+1))) ⊆ R

theorem alternating_of_regular {X : Type} {n : ℕ} [NeZero n] (size : 3 ≤ n)
    {u : ZMod n → Plane} (rim : Drawing (polygonGraph n) u) (regU : ∀ h, (u h).1 ≠ (u (h+1)).1)
    {z : Plane} (outside : z ∉ boundaryTrace u id) {J : SimpleGraph X} {p : X → Plane} (draw : Drawing J p)
    (regJ : ∀ x y, J.Adj x y → (p x).1 ≠ (p y).1)
    {i j k l : ZMod n} (ij : i.val < j.val) (jk : j.val < k.val) (kl : k.val < l.val)
    {a b c d : X} (pa : p a = u i) (pb : p b = u j) (pc : p c = u k) (pd : p d = u l)
    (walk : J.Walk a c) (other : J.Walk b d)
    (firstIn : WalkInRegion p walk (connectedComponentIn (boundaryTrace u id)ᶜ z))
    (secondIn : WalkInRegion p other (connectedComponentIn (boundaryTrace u id)ᶜ z)) :
    ∃ x ∈ walk.support, x ∈ other.support := by
  by_contra apart
  let F := boundaryTrace u id
  let R := connectedComponentIn Fᶜ z
  let v (h : ℕ) := p (walk.getVert h)
  let A := partTrace v 0 walk.length
  let U := partTrace (rimPoints u) i.val k.val
  let V := otherTrace u i k
  -- Se recorre el primer paseo en sentidos opuestos al cerrar los dos arcos.
  let L (x : Plane) := partIndex (rimPoints u) i.val k.val x - partIndex v 0 walk.length x
  let M (x : Plane) := otherIndex u i k x + partIndex v 0 walk.length x
  have ik := (ij.trans jk).le
  have total (x : Plane) : L x + M x = crossingIndex u x := by
    dsimp only [L,M]
    linarith only [part_plus_other u ik x]
  have walkChange {x : Plane} (off : x ∉ A) : ∀ᶠ w in 𝓝 x,
      partIndex v 0 walk.length w - partIndex v 0 walk.length x =
        endpointChange (u i) x w - endpointChange (u k) x w := by
    have reg (h : ℕ) (_ : 0 ≤ h) (hh : h < walk.length) := regJ _ _ (walk.adj_getVert_succ hh)
    simpa only [v,SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length,pa,pc] using
      partIndex_change v (Nat.zero_le _) reg off
  have fixedL {x : Plane} (hu : x ∉ U) (ha : x ∉ A) : ∀ᶠ w in 𝓝 x, L w = L x := by
    have reg (h : ℕ) : (rimPoints u h).1 ≠ (rimPoints u (h+1)).1 := by simpa [rimPoints] using regU h
    filter_upwards [partIndex_change (rimPoints u) ik (fun h _ _ => reg h) hu,walkChange ha] with w first second
    simp only [rimPoints,ZMod.natCast_zmod_val] at first
    dsimp only [L]
    omega
  have fixedM {x : Plane} (hv : x ∉ V) (ha : x ∉ A) : ∀ᶠ w in 𝓝 x, M w = M x := by
    filter_upwards [otherIndex_change regU i k hv,walkChange ha] with w first second
    dsimp only [M]
    omega
  obtain ⟨o,ho,diff,front,disjointSides⟩ := opposite_side size rim regU outside
  let O := connectedComponentIn Fᶜ o
  have walkIn : A ⊆ closure R := by
    rintro x ⟨h,_,hh,on⟩
    exact closure_mono (firstIn h hh) (segment_subset_closure_openSegment on)
  have rimU : U ⊆ F := rimPart_subset_trace ..
  have rimV : V ⊆ F := other_subset_trace ..
  have oL {x : Plane} (hx : x ∈ O) : L x = L o :=
    value_on isPreconnected_connectedComponentIn (fun _ h => fixedL
      (fun on => connectedComponentIn_subset Fᶜ o h (rimU on)) (fun on => disjointSides (walkIn on) h))
      hx (mem_connectedComponentIn ho)
  have oM {x : Plane} (hx : x ∈ O) : M x = M o :=
    value_on isPreconnected_connectedComponentIn (fun _ h => fixedM
      (fun on => connectedComponentIn_subset Fᶜ o h (rimV on)) (fun on => disjointSides (walkIn on) h))
      hx (mem_connectedComponentIn ho)
  have separate {x y : X} (ax : x ∈ walk.support) (ySecond : y ∈ other.support) : x ≠ y :=
    fun eq => apart ⟨x,ax,eq ▸ ySecond⟩
  have fromA (h : ℕ) := walk.getVert_mem_support h
  have vertexClear {y : X} (ySecond : y ∈ other.support) : p y ∉ A := by
    rintro ⟨h,_,hh,on⟩
    exact no_vertex_in_edge draw (walk.adj_getVert_succ hh) y
      (mem_openSegment_of_ne_left_right (draw.1.ne (separate (fromA h) ySecond))
        (draw.1.ne (separate (fromA (h+1)) ySecond)) on)
  have otherClear {y : X} (ySecond : y ∈ other.support) (on : p y ∈ U) : p y ∉ V := by
    intro both
    rcases arcs_meet_at_ends size rim on both with eq|eq
    · exact separate walk.start_mem_support ySecond (draw.1 (pa.trans eq.symm))
    · exact separate walk.end_mem_support ySecond (draw.1 (pc.trans eq.symm))
  -- En un contacto con el borde basta la constancia local de uno de los índices.
  let label (y : X) := pathValue U L M (crossingIndex u z) (p y)
  have edgeValue {x y : X} (bx : x ∈ other.support) (ySecond : y ∈ other.support) (xy : J.Adj x y)
      (within : openSegment ℝ (p x) (p y) ⊆ R) : label x = label y := by
    let E := openSegment ℝ (p x) (p y)
    have clear {w : Plane} (hw : w ∈ E) : w ∉ A := by
      rintro ⟨h,_,hh,on⟩
      exact disjoint_left.mp (Fary.Wood.closed_edges_disjoint draw (walk.adj_getVert_succ hh) xy
        (separate (fromA h) bx) (separate (fromA h) ySecond) (separate (fromA (h+1)) bx)
        (separate (fromA (h+1)) ySecond)) on (openSegment_subset_segment _ _ _ hw)
    have off {w : Plane} (hw : w ∈ E) : w ∉ F := connectedComponentIn_subset _ _ (within hw)
    have alongL (w : Plane) (hw : w ∈ E) := fixedL (fun h => off hw (rimU h)) (clear hw)
    have alongM (w : Plane) (hw : w ∈ E) := fixedM (fun h => off hw (rimV h)) (clear hw)
    obtain ⟨t,ht⟩ : E.Nonempty :=
      ⟨_,(1/2 : ℝ),(1/2 : ℝ),by norm_num,by norm_num,by norm_num,rfl⟩
    have endValue {q : X} (bq : q ∈ other.support) (hq : p q ∈ segment ℝ (p x) (p y)) : label q = L t :=
      pathValue_at_end (segment_subset_closure_openSegment hq) ht (convex_openSegment _ _).isPreconnected
        ((total t).trans (index_on_side regU outside (within ht))) alongL alongM
        (fun hu => fixedL hu (vertexClear bq)) (fun hu => fixedM (otherClear bq hu) (vertexClear bq))
    exact (endValue bx (left_mem_segment ℝ _ _)).trans (endValue ySecond (right_mem_segment ℝ _ _)).symm
  have transport (h : ℕ) (hh : h ≤ other.length) : label b = label (other.getVert h) := by
    induction h with
    | zero => simp
    | succ h ih =>
      have lt : h < other.length := by omega
      exact (ih lt.le).trans (edgeValue (other.getVert_mem_support h) (other.getVert_mem_support (h+1))
        (other.adj_getVert_succ lt) (secondIn h lt))
  have equalLabels : label b = label d := by simpa only [SimpleGraph.Walk.getVert_length] using transport other.length le_rfl
  -- En los dos extremos se puede leer la etiqueta desde la componente opuesta.
  obtain ⟨bj,bj',dl⟩ := alternating_arc_membership size rim ij jk kl
  have vertexOn (h : ZMod n) : u h ∈ F := mem_trace.mpr ⟨h,left_mem_segment ℝ _ _⟩
  have mb := value_at_closure (front (pb ▸ vertexOn j)) (fixedM (pb ▸ bj') (vertexClear other.start_mem_support))
    (fun _ hx => oM hx)
  have ld := value_at_closure (front (pd ▸ vertexOn l)) (fixedL (pd ▸ dl) (vertexClear other.end_mem_support))
    (fun _ hx => oL hx)
  simp only [label,pathValue,if_pos (show p b ∈ U from pb ▸ bj),if_neg (show p d ∉ U from pd ▸ dl)] at equalLabels
  exact diff (by linarith only [equalLabels,mb,ld,total o])

end
end PlanarWL.Tutte.DiskPaths

namespace PlanarWL.Tutte

open Set PolygonSeparation

/-- Dos paseos cuyos extremos alternan y cuyas aristas están en un mismo lado
del contorno tienen un vértice común. Las aristas ajenas a los paseos pueden
estar en cualquier región y los vértices intermedios pueden tocar el contorno. -/
theorem alternating_walks_meet {X : Type} [Fintype X] {n : ℕ} [NeZero n] (size : 3 ≤ n)
    {u : ZMod n → Plane} (rim : Drawing (polygonGraph n) u) {z : Plane} (off : z ∉ boundaryTrace u id)
    {J : SimpleGraph X} {p : X → Plane} (draw : Drawing J p)
    {i j k l : ZMod n} (ij : i.val < j.val) (jk : j.val < k.val) (kl : k.val < l.val)
    {a b c d : X} (pa : p a = u i) (pb : p b = u j) (pc : p c = u k) (pd : p d = u l)
    (first : J.Walk a c) (second : J.Walk b d)
    (firstIn : DiskPaths.WalkInRegion p first (connectedComponentIn (boundaryTrace u id)ᶜ z))
    (secondIn : DiskPaths.WalkInRegion p second (connectedComponentIn (boundaryTrace u id)ᶜ z)) :
    ∃ x ∈ first.support, x ∈ second.support := by
  classical
  let S := range u ∪ range p
  have finiteS : S.Finite := (finite_range u).union (finite_range p)
  letI : Finite S := finiteS.to_subtype
  obtain ⟨shear,_,inj⟩ := Fary.Wood.TriangleFaces.regular_shear (p := fun v : S => v.val) Subtype.val_injective
  let e := shear.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have proj {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : (e x).1 ≠ (e y).1 :=
    fun eq => ne (congrArg Subtype.val (inj (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) eq))
  have regU (h : ZMod n) := proj (Or.inl (mem_range_self h)) (Or.inl (mem_range_self (h+1)))
    (rim.1.ne (step_adj size h).1)
  have regJ (x y : X) (xy : J.Adj x y) := proj (Or.inr (mem_range_self x)) (Or.inr (mem_range_self y))
    (draw.1.ne xy.ne)
  have im : e '' (boundaryTrace u id)ᶜ = (boundaryTrace (e ∘ u) id)ᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [e.injective.mem_set_image,mem_compl_iff,trace_coordinates]
  have sides := e.toHomeomorph.image_connectedComponentIn (show z ∈ (boundaryTrace u id)ᶜ from off)
  change e '' _ = connectedComponentIn (e '' (boundaryTrace u id)ᶜ) (e z) at sides
  rw [im] at sides
  have transport {x y : X} (w : J.Walk x y)
      (within : DiskPaths.WalkInRegion p w (connectedComponentIn (boundaryTrace u id)ᶜ z)) :
      DiskPaths.WalkInRegion (e ∘ p) w (connectedComponentIn (boundaryTrace (e ∘ u) id)ᶜ (e z)) := by
    intro h hh
    let s := p (w.getVert h)
    let t := p (w.getVert (h+1))
    have edgeImage : e '' openSegment ℝ s t = openSegment ℝ (e s) (e t) :=
      image_openSegment ℝ e.toLinearMap.toAffineMap _ _
    change openSegment ℝ (e s) (e t) ⊆ _
    rw [← sides,← edgeImage]
    exact image_mono (within h hh)
  exact DiskPaths.alternating_of_regular size (drawing_coordinates e rim) regU
    (mt (trace_coordinates e z).mp off) (Fary.Wood.draw_affine draw e.toLinearEquiv.toAffineEquiv) regJ
    ij jk kl (congrArg e pa) (congrArg e pb) (congrArg e pc) (congrArg e pd) first second
    (transport first firstIn) (transport second secondIn)

/-- Consecuencia de alcanzabilidad usada para los contactos en las caras del anillo. -/
theorem alternatingDiskPaths : AlternatingDiskPaths := by
  classical
  rintro X _ n _ size u rim z off J p draw within i j k l ij jk kl a b c d pa pb pc pd ⟨first⟩ ⟨second⟩
  obtain ⟨x,hx,hy⟩ := alternating_walks_meet size rim off draw ij jk kl pa pb pc pd first second
    (fun _ hh => within _ _ (first.adj_getVert_succ hh)) (fun _ hh => within _ _ (second.adj_getVert_succ hh))
  exact (first.takeUntil x hx).reachable.trans (second.takeUntil x hy).reachable.symm

end PlanarWL.Tutte
