import PlanarWL.FaryWoodEmbedding

/-! Transporte de una cara al deshacer una contracción fuera de su borde.
Las coordenadas del ciclo y la componente abierta que delimita se conservan. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)

variable {X : Type*} [Finite X] {G : SimpleGraph (X ⊕ Bool)} {n : ℕ}

omit [Finite X] in
private theorem contract_ordinary {i j : X} (edge : G.Adj (.inl i) (.inl j)) :
    (contractGraph G).Adj (some i) (some j) :=
  ⟨fun eq => edge.ne (congrArg Sum.inl (Option.some.inj eq)),_,_,edge,rfl,rfl⟩

/-- Se reconstruye la estrella dentro de cualquier entorno del centro.
Si el ciclo facial consta de vértices distintos del centro, la componente
de su complemento conserva incluso sus puntos, tanto si es acotada como
si es exterior. -/
theorem expand_away_from_face (p : Option X → Plane) (old : Drawing (contractGraph G) p)
    (gp : GeneralPosition p) {u v : X} (uv : u ≠ v) (order : RotationBlocks G p u v)
    (c : ZMod n → X) (rim : ∀ i, G.Adj (.inl (c i)) (.inl (c (i+1))))
    {z : Plane} (outside : z ∉ drawingTrace (contractGraph G) p)
    (face : frontier (connectedComponentIn (drawingTrace (contractGraph G) p)ᶜ z) =
      boundaryTrace p (some ∘ c)) {U : Set Plane} (near : U ∈ 𝓝 (p none)) :
    ∃ q : X ⊕ Bool → Plane, Drawing G q ∧ GeneralPosition q ∧
      (∀ i, q (.inl i) = p (some i)) ∧ q (.inr false) ∈ U ∧ q (.inr true) ∈ U ∧
      ExpandedRotation G p q u v ∧ z ∉ drawingTrace G q ∧ connectedComponentIn (drawingTrace G q)ᶜ z =
        connectedComponentIn (drawingTrace (contractGraph G) p)ᶜ z := by
  letI := Fintype.ofFinite X
  let R := connectedComponentIn (drawingTrace (contractGraph G) p)ᶜ z
  let F := boundaryTrace p (some ∘ c)
  have op : IsOpen R := (trace_closed (contractGraph G) p).isOpen_compl.connectedComponentIn
  have clear : R ⊆ (drawingTrace (contractGraph G) p)ᶜ := connectedComponentIn_subset _ _
  have base : z ∈ R := mem_connectedComponentIn outside
  have ringOff : R ⊆ Fᶜ := by
    rintro w hw onRim
    obtain ⟨i,side⟩ := mem_iUnion.mp onRim
    exact clear hw (Or.inr ⟨_,_,contract_ordinary (rim i),side⟩)
  have sideRegion : connectedComponentIn Fᶜ z = R :=
    component_of_frontier op isPreconnected_connectedComponentIn ringOff (le_of_eq face) base
  have centerOff : p none ∉ closure R := by
    intro hc
    have notIn : p none ∉ R := fun h => clear h (Or.inl ⟨_,rfl⟩)
    have hf : p none ∈ frontier R := ⟨hc,fun hi => notIn (interior_subset hi)⟩
    exact vertex_off_trace old (c := some ∘ c) (fun i => contract_ordinary (rim i))
      (fun ⟨i,eq⟩ => Option.some_ne_none _ eq) (face ▸ hf)
  obtain ⟨q,draw,gen,fixed,left,right,rotation⟩ := expand_embedding G p old gp uv order
    (inter_mem near (isClosed_closure.isOpen_compl.mem_nhds centerOff))
  let c' (i : ZMod n) : X ⊕ Bool := .inl (c i)
  have ringEq : boundaryTrace q c' = F := by simp only [boundaryTrace,F,c',Function.comp_apply,fixed]
  have avoids (x : X ⊕ Bool) : q x ∉ R := by
    rcases x with i|(_|_)
    · rw [fixed]; exact fun h => clear h (Or.inl ⟨_,rfl⟩)
    · exact fun h => left.2 (subset_closure h)
    · exact fun h => right.2 (subset_closure h)
  have fromCenter (s : Bool) (x : X ⊕ Bool) (edge : G.Adj (.inr s) x)
      {w : Plane} (hw : w ∈ openSegment ℝ (q (.inr s)) (q x)) : w ∉ R := by
    have off : (Sum.inr s : X ⊕ Bool) ∉ range c' := by rintro ⟨i,h⟩; cases h
    have same := openEdge_in_region draw (c := c') rim edge off hw
    rw [ringEq] at same
    intro wr
    have wz : w ∈ connectedComponentIn Fᶜ z := sideRegion.symm ▸ wr
    apply avoids (.inr s)
    rw [←sideRegion,connectedComponentIn_eq wz,←connectedComponentIn_eq same]
    exact mem_connectedComponentIn (ringEq ▸ vertex_off_trace draw rim off)
  have emptyFace : R ⊆ (drawingTrace G q)ᶜ := by
    rintro w wr (⟨x,rfl⟩|⟨x,y,edge,h⟩)
    · exact avoids x wr
    have nx : q x ≠ w := by rintro rfl; exact avoids x wr
    have ny : q y ≠ w := by rintro rfl; exact avoids y wr
    have interior := mem_openSegment_of_ne_left_right nx ny h
    rcases x with i|s
    · rcases y with j|s
      · rw [fixed,fixed] at h
        exact clear wr (Or.inr ⟨_,_,contract_ordinary edge,h⟩)
      · exact fromCenter s _ edge.symm (by rw [openSegment_symm ℝ (q (.inr s)) (q (.inl i))]; exact interior) wr
    · exact fromCenter s _ edge interior wr
  have border : frontier R ⊆ drawingTrace G q := by
    rw [face,←show F = boundaryTrace p (some ∘ c) from rfl,←ringEq]
    rintro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr ⟨_,_,rim i,hi⟩
  exact ⟨q,draw,gen,fixed,left.1,right.1,rotation,emptyFace base,
    component_of_frontier op isPreconnected_connectedComponentIn emptyFace border base⟩

/-- Si la cara conservada es exterior, la expansión da el predicado
`OuterCycle` del artículo para el grafo expandido. -/
theorem outerCycle_of_expansion (p : Option X → Plane) (old : Drawing (contractGraph G) p)
    (gp : GeneralPosition p) {u v : X} (uv : u ≠ v) (order : RotationBlocks G p u v)
    (c : ZMod n → X) (rim : ∀ i, G.Adj (.inl (c i)) (.inl (c (i+1))))
    {z : Plane} (outside : z ∉ drawingTrace (contractGraph G) p)
    (unbounded : ¬ Bornology.IsBounded (connectedComponentIn (drawingTrace (contractGraph G) p)ᶜ z))
    (face : frontier (connectedComponentIn (drawingTrace (contractGraph G) p)ᶜ z) =
      boundaryTrace p (some ∘ c)) : OuterCycle G (Sum.inl ∘ c) := by
  obtain ⟨q,draw,_,fixed,_,_,_,off,same⟩ := expand_away_from_face p old gp uv order c rim outside face univ_mem
  refine ⟨q,z,draw,off,same ▸ unbounded,?_⟩
  rw [same,face]
  simp only [boundaryTrace,Function.comp_apply,fixed]

end PlanarWL.Tutte.Fary.Wood
