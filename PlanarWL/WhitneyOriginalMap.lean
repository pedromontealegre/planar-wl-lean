import PlanarWL.KieferNeuenFace
import PlanarWL.PlaneFacialCycles
import PlanarWL.WhitneyIntersections

/-! Caras del núcleo en el dibujo plano original. Euler enumera las regiones
y el teorema del borde de una cara da sus ciclos. Insertar los puntos medios
conserva la traza, así que la correspondencia con las facetas y el teorema
de intersección se aplican a las mismas regiones. -/

namespace PlanarWL.Article

open Set Matrix Tutte Polytope PolygonSeparation
open scoped Classical
noncomputable section

variable {B : Type} [Fintype B] {J : SimpleGraph B} {X : B → Vec}

/-- Hay al menos tres vértices y el borrado de cualquiera deja el esqueleto
conexo. El complemento del vértice expuesto es un corte estricto por altura. -/
private theorem skeleton_two_connected (P : Skeleton J X)
    (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) :
    3 ≤ Fintype.card B ∧ ∀ a : B, (J.induce {v | v ≠ a}).Preconnected := by
  constructor
  · obtain ⟨d,nd⟩ := exists_ne (0 : Vec)
    obtain ⟨t,high⟩ := positive_height origin nd
    obtain ⟨a,low⟩ := positive_height origin (neg_ne_zero.mpr nd)
    have below : X a ⬝ᵥ d < 0 := by simpa only [dotProduct_neg,neg_pos] using low
    obtain ⟨b,ab,_⟩ := P.improving_neighbor d (below.trans high)
    obtain ⟨_,_,_,_,_,_,⟨k,_,ka,kb⟩,_,_⟩ := P.incident_supports origin ab
    exact Fintype.two_lt_card_iff.mpr ⟨a,b,k,ab.ne,ka.symm,kb.symm⟩
  · intro a
    obtain ⟨n,peak⟩ := P.vertex a
    have cut : {v : B | v ≠ a} = {v | -(X a ⬝ᵥ n) < X v ⬝ᵥ (-n)} := by
      ext v
      simp only [mem_setOf_eq,dotProduct_neg,neg_lt_neg_iff]
      exact ⟨peak v,fun lt eq => lt.ne (eq ▸ rfl)⟩
    rw [cut]
    exact P.superlevel _ _

/-- Mapa facial del dibujo original del esqueleto. El número de caras es
el de la fórmula de Euler y los índices distinguen las regiones. -/
theorem Polytope.Skeleton.original_face_map (P : Skeleton J X)
    (origin : (0 : Vec) ∈ interior (convexHull ℝ (range X))) {q : B → Plane} (draw : Drawing J q) :
    ∃ m, m + Fintype.card B = Fintype.card J.edgeSet + 2 ∧
      ∃ M : OriginalFaceMap J X q m, Function.Injective M.region := by
  classical
  obtain ⟨size,del⟩ := skeleton_two_connected P origin
  have inhabited := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  have facial := planeFacialCycleTheorem J q draw size P.preconnected del
  obtain ⟨m,count,⟨num⟩⟩ := planeEulerFormula J q draw (J.connected_iff.mpr ⟨P.preconnected,inhabited⟩)
  let region (i : Fin m) := (num i).val
  have distinct : Function.Injective region := Subtype.val_injective.comp num.injective
  choose z off atZ using fun i : Fin m => (num i).property
  choose f border using fun i => facial (z i) (off i)
  have complete (x) (hx : x ∉ drawingTrace J q) : ∃ i, connectedComponentIn (drawingTrace J q)ᶜ x = region i := by
    let R : DrawingFace J q := ⟨_,x,hx,rfl⟩
    exact ⟨num.symm R,(congrArg Subtype.val (num.apply_symm_apply R)).symm⟩
  have boundary (i) (v : B) : q v ∈ frontier (region i) ↔ v ∈ range (f i).corner := by
    rw [show region i = _ from atZ i,border]
    refine ⟨fun h => by_contra fun absent => vertex_off_trace draw (f i).step absent h,?_⟩
    rintro ⟨j,rfl⟩
    exact mem_iUnion.mpr ⟨j,left_mem_segment ℝ _ _⟩
  have incident (v : B) : ∃ u ∉ drawingTrace J q, ∃ w ∉ drawingTrace J q,
      connectedComponentIn (drawingTrace J q)ᶜ u ≠ connectedComponentIn (drawingTrace J q)ᶜ w ∧
      q v ∈ frontier (connectedComponentIn (drawingTrace J q)ᶜ u) := by
    obtain ⟨b,_,_,vb,_⟩ := two_distinct_neighbors size P.preconnected (fun a => not_not.mpr (del a)) v
    have inside := PlaneEuler.center_inside (q v) (q b)
    obtain ⟨u,hu,w,hw,ne,sides⟩ := two_faces_at_edge draw vb inside facial
    exact ⟨u,hu,w,hw,ne,PlaneEuler.entire_border_edge draw vb inside ((sides u).mpr (Or.inl rfl))
      (left_mem_segment ℝ _ _)⟩
  obtain ⟨p,subdraw,original,trace⟩ := midpoint_subdivision draw
  let T := drawingTrace (subdivision J 1) p
  have sameTrace : T = drawingTrace J q := trace
  have subOff (i) : z i ∉ T := sameTrace ▸ off i
  have subRegion (i) : connectedComponentIn Tᶜ (z i) = region i := by rw [sameTrace]; exact (atZ i).symm
  obtain ⟨u,hu,w,hw,uw,_⟩ := incident (Classical.choice inhabited)
  have other (i) : ∃ y ∉ T, connectedComponentIn Tᶜ (z i) ≠ connectedComponentIn Tᶜ y := by
    rw [sameTrace]
    by_cases eq : connectedComponentIn (drawingTrace J q)ᶜ (z i) = connectedComponentIn (drawingTrace J q)ᶜ u
    · exact ⟨w,hw,fun same => uw (eq.symm.trans same)⟩
    · exact ⟨u,hu,eq⟩
  refine ⟨m,count,⟨f,region,?_,complete,boundary,?_,?_,?_⟩,distinct⟩
  · intro v
    obtain ⟨x,hx,_,_,_,on⟩ := incident v
    obtain ⟨i,eq⟩ := complete x hx
    exact ⟨i,(boundary i v).mp (eq ▸ on)⟩
  · intro i
    exact ⟨z i,off i,atZ i,(atZ i).trans ((Fary.Wood.chosen_region_of_cycle (f i).step (off i) (border i)).1)⟩
  · intro i
    obtain ⟨y,hy,ne⟩ := other i
    obtain ⟨F,large,eq⟩ := P.region_support origin subdraw (subOff i) hy ne
    have corners : range (f i).corner = F.corners := by
      ext v
      rw [←boundary i v,←original v,←subRegion i,eq]
      exact F.corner_on_drawingRegion P large subdraw v
    exact corners ▸ F.exposed
  · intro i j ij a b ab C ha hb v hv
    have ne : connectedComponentIn Tᶜ (z i) ≠ connectedComponentIn Tᶜ (z j) :=
      fun eq => ij (distinct ((subRegion i).symm.trans (eq.trans (subRegion j))))
    have common {k : B} (h : k ∈ C) :
        p (.inl k) ∈ frontier (connectedComponentIn Tᶜ (z i)) ∩ frontier (connectedComponentIn Tᶜ (z j)) := by
      rw [original,subRegion,subRegion]
      exact ⟨(boundary i k).mpr h.1,(boundary j k).mpr h.2⟩
    exact whitneyFaceIntersections J X origin P.vertex P.edge p subdraw (z i) (subOff i) (z j) (subOff j)
      ne a b ab (common ha) (common hb) v (common hv)

/-- Resultado 15. Los ciclos, las incidencias y las facetas del núcleo sin
subdividir se realizan en el dibujo plano dado. -/
theorem whitneyOriginalFaces : WhitneyOriginalFaces := by
  intro B _ J X origin vertices edges q draw
  let P : Skeleton J X := ⟨vertices,edges⟩
  obtain ⟨m,_,M,_⟩ := P.original_face_map origin draw
  exact ⟨m,⟨M⟩⟩

end
end PlanarWL.Article
