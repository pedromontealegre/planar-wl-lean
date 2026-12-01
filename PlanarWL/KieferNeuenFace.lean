import PlanarWL.FarySubdivision
import PlanarWL.SingleSubdivisionMap
import PlanarWL.TwoTrees

/-! Una cara con un ciclo de vértices originales en un dibujo 3-conexo.
Se subdivide cada arista por su punto medio para aplicar el resultado 10. -/

namespace PlanarWL.Article

open Tutte Tutte.Fary Set
open scoped Classical

noncomputable section
variable {V : Type} [Fintype V] {J : SimpleGraph V} {p : V → ℝ × ℝ}

private def meshEdgeEquiv (J : SimpleGraph V) : Mesh.Edge J ≃ J.edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(e.val.1,e.val.2),e.property.1⟩) (by
    constructor
    · intro e f same
      rcases Sym2.eq_iff.mp (congrArg Subtype.val same) with ends | ends
      · exact Subtype.ext (Prod.ext ends.1 ends.2)
      · have lt := e.property.2
        rw [ends.1,ends.2] at lt
        exact (lt_asymm lt f.property.2).elim
    · intro w
      obtain ⟨u,v,ends⟩ : ∃ u v, w.val = s(u,v) := Sym2.inductionOn w.val fun u v => ⟨u,v,rfl⟩
      have uv : J.Adj u v := (show s(u,v) ∈ J.edgeSet from ends ▸ w.property)
      obtain ⟨e,pair|pair⟩ := Mesh.oriented_edge J uv
      · exact ⟨e,Subtype.ext (by change s(e.val.1,e.val.2) = w.val; rw [pair.1,pair.2,ends])⟩
      · exact ⟨e,Subtype.ext (by change s(e.val.1,e.val.2) = w.val; rw [pair.1,pair.2,ends,Sym2.eq_swap])⟩)

private def halfCuts (J : SimpleGraph V) (p : V → ℝ × ℝ) : Mesh.Cuts J p (f := id) :=
  fun _ => {
    cuts := {0,1/2,1}
    zero := by simp
    one := by simp
    unit := by simp only [Finset.mem_insert,Finset.mem_singleton]; rintro _ (rfl|rfl|rfl) <;> norm_num
    straight := fun _ _ _ => image_id _ }

/-- Insertar un punto medio en cada arista conserva la traza completa del dibujo. -/
theorem midpoint_subdivision (draw : Drawing J p) :
    ∃ q, Drawing (subdivision J 1) q ∧ (∀ x, q (.inl x) = p x) ∧
      drawingTrace (subdivision J 1) q = drawingTrace J p := by
  let half : ℝ := 1/2
  have param : half ∈ Ioo (0:ℝ) 1 := by norm_num [half]
  let D := halfCuts J p
  let mesh := Mesh.mesh J p D draw
  let edges := meshEdgeEquiv J
  let middle (w : J.edgeSet × Fin 1) := Mesh.along J p (edges.symm w.1) half
  let q := Sum.elim p middle
  have inEdge (w) := Mesh.interior_param J p (edges.symm w) param
  have inject : Function.Injective q := by
    rintro (x|u) (y|v) eq
    · exact congrArg Sum.inl (draw.1 eq)
    · change p x = Mesh.along J p (edges.symm v.1) half at eq
      exact (no_vertex_in_edge draw (edges.symm v.1).property.1 x (eq.symm ▸ inEdge v.1)).elim
    · change Mesh.along J p (edges.symm u.1) half = p y at eq
      exact (no_vertex_in_edge draw (edges.symm u.1).property.1 y (eq ▸ inEdge u.1)).elim
    · change Mesh.along J p (edges.symm u.1) half = Mesh.along J p (edges.symm v.1) half at eq
      have h := Mesh.edge_unique J p draw (inEdge u.1) (eq.symm ▸ inEdge v.1)
      exact congrArg Sum.inr (Prod.ext (edges.symm.injective h) (Subsingleton.elim _ _))
  have node (v) : q v ∈ Mesh.nodes J p D := by
    obtain v | w := v
    · exact Or.inl ⟨v,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨edges.symm w.1,half,by simp [D,halfCuts,half],rfl⟩)
  let inc : V ⊕ (J.edgeSet × Fin 1) ↪ Mesh.nodes J p D :=
    ⟨fun v => ⟨q v,node v⟩,fun _ _ eq => inject (congrArg Subtype.val eq)⟩
  have halves (e : Mesh.Edge J) : Consecutive (D e).cuts 0 half ∧ Consecutive (D e).cuts half 1 := by
    constructor <;> refine ⟨by simp [D,halfCuts,half],by simp [D,halfCuts,half],by norm_num [half],?_⟩ <;>
      simp only [D,halfCuts,Finset.mem_insert,Finset.mem_singleton] <;>
      rintro _ (rfl|rfl|rfl) <;> norm_num [half]
  have incident {x : V} {w : J.edgeSet × Fin 1} (mem : x ∈ w.1.val) :
      mesh.Adj (inc (.inl x)) (inc (.inr w)) := by
    let e := edges.symm w.1
    have ends : s(e.val.1,e.val.2) = w.1.val := congrArg Subtype.val (edges.apply_symm_apply w.1)
    rcases Sym2.mem_iff.mp (ends.symm ▸ mem) with rfl | rfl
    · exact Or.inl ⟨e,0,half,(halves e).1,(AffineMap.lineMap_apply_zero ..).symm,rfl⟩
    · exact Or.inr ⟨e,half,1,(halves e).2,rfl,(AffineMap.lineMap_apply_one ..).symm⟩
  have maps {u v} (h : (subdivision J 1).Adj u v) : mesh.Adj (inc u) (inc v) := by
    obtain u|u := u <;> obtain v|v := v
    · exact (Nat.one_ne_zero h.1).elim
    · exact incident h
    · exact (incident h).symm
    · exact h.elim
  refine ⟨q,restrict_drawing inc maps (Mesh.mesh_drawing J p D draw),fun _ => rfl,?_⟩
  apply Subset.antisymm
  · rw [← Mesh.mesh_trace J p D draw]
    rintro z (⟨u,rfl⟩ | ⟨u,v,uv,h⟩)
    · exact Or.inl ⟨inc u,rfl⟩
    · exact Or.inr ⟨inc u,inc v,maps uv,h⟩
  · rintro z (⟨x,rfl⟩ | ⟨x,y,xy,h⟩)
    · exact Or.inl ⟨.inl x,rfl⟩
    have covered (e : Mesh.Edge J) {z} (hz : z ∈ segment ℝ (p e.val.1) (p e.val.2)) :
        z ∈ drawingTrace (subdivision J 1) q := by
      let w : J.edgeSet × Fin 1 := (edges e,0)
      have mid : q (.inr w) = Mesh.along J p e half := by
        change Mesh.along J p (edges.symm (edges e)) half = _
        rw [edges.symm_apply_apply]
      obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ (p e.val.1) (p e.val.2)) ▸ hz
      rcases le_total t half with le | le
      · refine Or.inr ⟨.inl e.val.1,.inr w,Sym2.mem_mk_left ..,?_⟩
        rw [mid]
        change _ ∈ segment ℝ (p e.val.1) _
        have part := Mesh.closed_param J p e param.1.le
        simp only [Mesh.along,AffineMap.lineMap_apply_zero] at part
        rw [part]
        exact ⟨t,⟨ht.1,le⟩,rfl⟩
      · refine Or.inr ⟨.inr w,.inl e.val.2,Sym2.mem_mk_right ..,?_⟩
        rw [mid]
        change _ ∈ segment ℝ _ (p e.val.2)
        have part := Mesh.closed_param J p e param.2.le
        simp only [Mesh.along,AffineMap.lineMap_apply_one] at part
        rw [part]
        exact ⟨t,⟨le,ht.2⟩,rfl⟩
    obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := Mesh.oriented_edge J xy
    · exact covered e h
    · exact covered e (segment_symm ℝ (p e.val.2) (p e.val.1) ▸ h)

/-- El mapa facial del resultado 10 en el dibujo por puntos medios de un
grafo simple 2-conexo. Los números de vértices y aristas de la fórmula
de Euler corresponden al grafo original. -/
theorem midpoint_face_map (faces : PlaneSubdivisionFaces) (draw : Drawing J p)
    (size : 3 ≤ Fintype.card V) (del : ∀ a : V, (J.induce {v | v ≠ a}).Preconnected)
    (two : ∀ a, ∃ b c, b ≠ c ∧ J.Adj a b ∧ J.Adj a c) :
    ∃ q m, (∀ x, q (.inl x) = p x) ∧ drawingTrace (subdivision J 1) q = drawingTrace J p ∧
      m + Fintype.card V = Fintype.card J.edgeSet + 2 ∧ Nonempty (SubdivisionFaceMap (subdivision J 1) q m) := by
  classical
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let K := subdivision J 1
  obtain ⟨q,sub,orig,trace⟩ := midpoint_subdivision draw
  have mid (w : J.edgeSet × Fin 1) : ∃ a b : V, a ≠ b ∧ ∀ x, K.Adj (.inr w) (.inl x) ↔ x = a ∨ x = b := by
    obtain ⟨a,b,ends⟩ : ∃ a b, w.1.val = s(a,b) := Sym2.inductionOn w.1.val fun a b => ⟨a,b,rfl⟩
    have ab : J.Adj a b := (show s(a,b) ∈ J.edgeSet from ends ▸ w.1.property)
    exact ⟨a,b,ab.ne,fun x => by change x ∈ w.1.val ↔ _; rw [ends,Sym2.mem_iff]⟩
  obtain ⟨m,euler,map⟩ := faces K q sub (fun _ _ h => Nat.one_ne_zero h.1) (fun _ _ => id) mid
    (by rw [Fintype.card_sum]; omega) (single_delete_one_of_neighbors J del two)
  exact ⟨q,m,orig,trace,by simpa using euler,map⟩

/-- El resultado 10 proporciona un ciclo de al menos tres vértices distintos
en la frontera de una misma componente del complemento del dibujo original. -/
theorem exists_facial_cycle (faces : PlaneSubdivisionFaces) (three : ThreeConnected J) (draw : Drawing J p) :
    ∃ (n : ℕ) (c : ZMod n ↪ V) (z : ℝ × ℝ), 3 ≤ n ∧ z ∉ drawingTrace J p ∧
      (∀ i, J.Adj (c i) (c (i+1))) ∧ ∀ i, p (c i) ∈ frontier (connectedComponentIn (drawingTrace J p)ᶜ z) := by
  classical
  have size := three.1
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have del (a : V) : (J.induce {v | v ≠ a}).Preconnected := by
    have h := three.2 {a} (by simp)
    rwa [show {v : V | v ∉ ({a} : Finset V)} = {v | v ≠ a} by ext v; simp] at h
  have all := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = univ by ext v; simp] at all
  have two := two_distinct_neighbors (K := J) (by omega) (J.induceUnivIso.preconnected_iff.mp all)
    (fun a => not_not.mpr (del a))
  obtain ⟨q,m,orig,trace,_,⟨map⟩⟩ := midpoint_face_map faces draw (by omega) del two
  let a := Classical.choice ‹Nonempty V›
  obtain ⟨b,_,_,ab,_⟩ := two a
  let w : J.edgeSet × Fin 1 := (⟨s(a,b),ab⟩,0)
  obtain ⟨j,_⟩ := Finset.card_pos.mp (by rw [map.twice w]; decide)
  let f := map.face j
  have long := single_subdivision_face_long f
  obtain ⟨z,out,region,_⟩ := map.side j (by have := f.two; omega : 3 ≤ f.length*2) f.rim f.rim_step f.rim_range
  rw [trace] at out region
  refine ⟨f.length,f.corner,z,long,out,fun i => ?_,fun i => ?_⟩
  · exact (show s(f.corner i,f.corner (i+1)) ∈ J.edgeSet from boundary_edge_of_subdivision f i ▸ (f.middle i).1.property)
  · rw [← region,← orig]
    exact (map.boundary j _).mpr ⟨i,rfl⟩

end
end PlanarWL.Article
