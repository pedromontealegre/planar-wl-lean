import PlanarWL.FaryWoodSelectedFaces
import PlanarWL.FaryWoodTileIndex
import PlanarWL.FaryWoodPosition

/-! Selección de las caras en el encaje de entrada. El potencial del
borde toma los dos valores del índice de Jordan. En los vértices y en
el interior de las aristas del subgrafo original se elige el lado
opuesto a la región prescrita, incluidas las componentes aisladas. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set Filter PolygonSeparation
open scoped Topology Classical
noncomputable section
variable {X V : Type*} [Fintype V] {H : SimpleGraph V} {J : SimpleGraph X} {p : V → Plane}
variable {n : ℕ} [NeZero n]

private theorem two_indices {u : ZMod n → Plane} (size : 3≤n) (draw : Drawing (polygonGraph n) u)
    (reg : ∀ i, (u i).1≠(u (i+1)).1) {y : Plane} (hy : y∉boundaryTrace u id) :
    ∃ v : ℤ, (∀ z, z∉boundaryTrace u id → crossingIndex u z=crossingIndex u y ∨ crossingIndex u z=v) ∧
      (0=crossingIndex u y ∨ 0=v) := by
  let F := boundaryTrace u id
  obtain ⟨a,ha,b,hb,_,_,_,cover⟩ := polygonJordan_two_components size u draw
  have whereAt (x : Plane) (off : x∉F) : crossingIndex u x=crossingIndex u a ∨ crossingIndex u x=crossingIndex u b := by
    have mem : x∈connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by rw [show _=Fᶜ from cover]; exact off
    exact mem.imp ((polygon_indices size draw reg ha off).mp) ((polygon_indices size draw reg hb off).mp)
  have values : ∃ v : ℤ, ∀ x, x∉F → crossingIndex u x=crossingIndex u y ∨ crossingIndex u x=v := by
    rcases whereAt y hy with ey|ey
    · exact ⟨_,fun x hx => (whereAt x hx).imp (fun e => e.trans ey.symm) id⟩
    · exact ⟨_,fun x hx => (whereAt x hx).symm.imp (fun e => e.trans ey.symm) id⟩
  obtain ⟨v,all⟩ := values
  obtain ⟨l,off,_,_,zero⟩ := polygon_exterior size draw reg
  exact ⟨v,all,zero l (mem_connectedComponentIn off) ▸ all l off⟩

omit [NeZero n] in
private theorem off_rim_at_vertex {old : X → Plane} (d : Drawing J old)
    (c : ZMod n ↪ X) (rim : ∀ i, J.Adj (c i) (c (i+1))) {x : X} (outside : ∀ i, c i≠x) :
    old x∉boundaryTrace old c := by
  intro h
  obtain ⟨i,seg⟩ := mem_iUnion.mp h
  exact no_vertex_in_edge d (rim i) x (mem_openSegment_of_ne_left_right (d.1.ne (outside i))
    (d.1.ne (outside _)) seg)

/-- En un mapa rectilíneo orientado, el ciclo que delimita una región
del subgrafo original determina un disco que cubre ese subgrafo. Los
vértices del marco están fuera del conjunto de vértices originales. -/
theorem extract_plane_disk [Finite X] (T : TriangleFaces H) (sphere : T.Spherical) (conn : H.Preconnected)
    (draw : Drawing H p) (ys : Function.Injective (fun v => (p v).2))
    {a b d : V} (outer : T.Face b a d) (mark : T.Oriented a b p)
    (inc : X ↪ V) (aux : ∀ x, inc x≠a ∧ inc x≠b ∧ inc x≠d)
    (sub : ∀ i j, J.Adj i j → H.Adj (inc i) (inc j))
    (c : ZMod n ↪ X) (size : 3≤n) (rim : ∀ i, J.Adj (c i) (c (i+1)))
    (y : Plane) (yOff : y∉drawingTrace J (flip ∘ p ∘ inc))
    (border : frontier (connectedComponentIn (drawingTrace J (flip ∘ p ∘ inc))ᶜ y)=boundaryTrace (flip ∘ p ∘ inc) c) :
    ∃ r s, H.Adj r s ∧ Nonempty (DiskFaces T J inc c r s) := by
  let old := flip ∘ p ∘ inc
  let cycle := c.trans inc
  let u := old ∘ c
  let F := boundaryTrace old c
  have graph : Drawing J old := restrict_drawing inc (sub _ _) (draw_affine draw (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv)
  have polygon : Drawing (polygonGraph n) u := by
    apply restrict_drawing c _ graph
    rintro i j ⟨_,eq|eq⟩
    · exact eq ▸ rim i
    · exact eq ▸ (rim j).symm
  have regular (i : ZMod n) : (u i).1≠(u (i+1)).1 := ys.ne (inc.injective.ne (rim i).ne)
  have side (i : ZMod n) : H.Adj (cycle i) (cycle (i+1)) := sub _ _ (rim i)
  let P := rimPotential T sphere cycle side
  have hy : y∉F := by
    intro on
    obtain ⟨i,seg⟩ := mem_iUnion.mp on
    exact yOff (Or.inr ⟨_,_,rim i,seg⟩)
  have clear := (chosen_region_of_cycle (p:=old) rim yOff border).2
  obtain ⟨v,all,zero⟩ := two_indices size polygon regular hy
  let ext := P.w b a
  let hole := ext+crossingIndex u y
  let other := ext+v
  have index {i j k : V} (f : T.Face i j k) {z : Plane} (gen : Generic p z) (hi : Inside (p i) (p j) (p k) z) :
      crossingIndex u (flip z)=P.w i j-ext := index_in_tile T outer mark P regular f gen hi
  have notOn (z : Plane) (gen : Generic p z) : flip z∉F := by
    intro hit
    obtain ⟨i,on⟩ := mem_iUnion.mp hit
    have line := flat_segment on
    have nonzero := gen.2 _ _ (side i).ne
    apply nonzero
    change orient (flip (p (cycle i))) (flip (p (cycle (i+1)))) (flip z)=0 at line
    dsimp [flip,orient] at line ⊢; linarith
  have values (i j : V) (e : H.Adj i j) : P.w i j=hole ∨ P.w i j=other := by
    obtain ⟨k,f,_⟩ := T.incident e
    by_cases outside : OuterDart a b i j k
    · have same : P.w i j=ext := by
        have rotation := (T.outer_orbit outer (t:=(i,j,k)) f).mp outside
        have eq : ∀ t : Triple V, cycled (b,a,d) t → P.w t.1 t.2.1=ext := by
          rintro t (rfl|rfl|rfl)
          · rfl
          · exact (P.cycle _ _ _ outer).symm
          · exact ((P.cycle _ _ _ outer).trans (P.cycle _ _ _ (T.cycle outer))).symm
        exact eq _ rotation
      dsimp only [hole,other]; rcases zero with h|h <;> omega
    · have pos := (mark _ _ _ f).2 outside
      obtain ⟨z,_,hi,gen⟩ := generic_in_tile_near draw.1 pos (corners_inside pos).1 isOpen_univ (mem_univ _)
      have val := index f gen hi
      rcases all (flip z) (notOn z gen) with h|h <;> dsimp only [hole,other] <;> omega
  have positive {x : X} {j k : V} (f : T.Face (inc x) j k) : 0<orient (p (inc x)) (p j) (p k) := by
    apply (mark _ _ _ f).2
    intro out
    have orb := (T.outer_orbit outer (t:=(inc x,j,k)) f).mp out
    rcases orb with eq|eq|eq
    · exact (aux x).2.1 (congrArg Prod.fst eq)
    · exact (aux x).1 (congrArg Prod.fst eq)
    · exact (aux x).2.2 (congrArg Prod.fst eq)
  have selected {x : X} {j k : V} (face : T.Face (inc x) j k) {z : Plane}
      (on : z∈closedTile (p (inc x)) (p j) (p k)) (onOld : flip z∈drawingTrace J old) (off : flip z∉F) :
      P.w (inc x) j≠hole := by
    have distinct : crossingIndex u (flip z)≠crossingIndex u y := fun h =>
      clear ((polygon_indices size polygon regular hy off).mpr h) onOld
    have near := index_locally_constant (u:=u) regular off
    have near' : ∀ᶠ t in 𝓝 z, crossingIndex u (flip t)=crossingIndex u (flip z) :=
      ((continuous_snd.prodMk continuous_fst).tendsto z).eventually near
    obtain ⟨U,subU,op,mem⟩ := mem_nhds_iff.mp near'
    obtain ⟨t,ht,inside,gen⟩ := generic_in_tile_near draw.1 (positive face) on op mem
    have atTile := index face gen inside
    have same : crossingIndex u (flip t)=crossingIndex u (flip z) := subU ht
    dsimp only [hole]; omega
  apply disk_of_two_values T inc c P size side hole other values
  · intro x
    by_cases boundary : ∃ i, c i=x
    · obtain ⟨i,rfl⟩ := boundary
      obtain ⟨t,ft,ht,xt,_⟩ := selected_rim_face T P size side hole i
      exact ⟨t,ft,ht,xt⟩
    have off := off_rim_at_vertex graph c rim (not_exists.mp boundary)
    obtain ⟨j,edge⟩ : ∃ j, H.Adj (inc x) j := by
      obtain ⟨walk⟩ := conn (inc x) a
      cases walk with
      | nil => exact False.elim ((aux x).1 rfl)
      | cons e _ => exact ⟨_,e⟩
    obtain ⟨k,f,_⟩ := T.incident edge
    exact ⟨(inc x,j,k),f,selected f (corners_inside (positive f)).1 (Or.inl ⟨x,rfl⟩) off,Or.inl rfl⟩
  · intro x z xz
    by_cases boundary : rimPair c x z
    · obtain ⟨i,h|h⟩ := boundary
      · obtain ⟨rfl,rfl⟩ := h
        exact selected_rim_face T P size side hole i
      · obtain ⟨rfl,rfl⟩ := h
        obtain ⟨t,ft,ht,hz,hx⟩ := selected_rim_face T P size side hole i
        exact ⟨t,ft,ht,hx,hz⟩
    obtain ⟨k,f,_⟩ := T.incident (sub _ _ xz)
    let m := (1/2:ℝ) • p (inc x)+(1/2:ℝ) • p (inc z)
    have orig : flip m∈openSegment ℝ (old x) (old z) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have pos := positive f
    have mid : m∈closedTile (p (inc x)) (p (inc z)) (p k) := tile_convex _ _ _ (corners_inside pos).1
      (corners_inside pos).2.1 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    have on : flip m∈drawingTrace J old := Or.inr ⟨_,_,xz,openSegment_subset_segment ℝ _ _ orig⟩
    exact ⟨(inc x,inc z,k),f,selected f mid on (avoid_rim graph rim xz boundary orig),Or.inl rfl,Or.inr (Or.inl rfl)⟩

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
