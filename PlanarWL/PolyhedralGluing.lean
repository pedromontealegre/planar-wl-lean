import PlanarWL.PolyhedralSupport

/-! Pegado global de la subdivisión doble de la sección 6.2. En una
coincidencia inicial, o ambos vértices están en una cara grande o todos
sus pesos se concentran en los clavos de una arista original. -/

namespace PlanarWL.Article

open Core Tutte Filter PolyhedralPins
open scoped Classical Topology
variable {V : Type} [Fintype V] {G : Graph V} {s : Solid}
local notation "K" => subdivision s.graph 2

private theorem through_middle {B E : Type} {J : SimpleGraph (B ⊕ E)} {q : B ⊕ E → ℝ × ℝ}
    {m : ℕ} (map : SubdivisionFaceMap J q m) (w : E) {i a b : Fin m} (apart : a≠b)
    (ha : (map.face a).OnRim (.inr w)) (hb : (map.face b).OnRim (.inr w)) (atI : (map.face i).OnRim (.inr w)) :
    i=a ∨ i=b := by
  let F := Finset.univ.filter fun j => (map.face j).OnRim (.inr w)
  have mem (j) : j ∈ F ↔ (map.face j).OnRim (.inr w) := by simp [F]
  have two : {a,b} ⊆ F := Finset.insert_subset_iff.mpr ⟨(mem a).mpr ha,Finset.singleton_subset_iff.mpr ((mem b).mpr hb)⟩
  have list : F={a,b} := Eq.symm (Finset.eq_of_subset_of_card_le two (by rw [Finset.card_pair apart]; exact (map.twice w).le))
  have hit := (mem i).mpr atI
  simpa only [list,Finset.mem_insert,Finset.mem_singleton] using hit

private theorem edge_pair (o : Occurrence G K) (three : ThreeConnected G.graph) (e : s.graph.edgeSet)
    {x y : V} (same : s.cloud G o.corners o.marks true 0 x=s.cloud G o.corners o.marks true 0 y)
    (source : o.SupportedOver {v | v ∈ e.val} x) : o.CommonEdgeSupport x y := by
  obtain ⟨h⟩ := edge_cornerSupport e
  have target := o.equal_support_face three true h same source
  refine ⟨e,fun u pos => ?_⟩
  have inside := pos.elim (source u) (target u)
  exact pinsOver_inter o _ _ e (fun _ v _ => v) ⟨inside,inside⟩

theorem double_gluing_cases (o : Occurrence G K) (faces : PlaneSubdivisionFaces) (jordan : PolygonJordan)
    (dual : PlaneDualDeletion) (whitney : WhitneyPolyhedralFaces) (intersections : WhitneyFaceIntersections)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) {x y : V}
    (same : s.cloud G o.corners o.marks true 0 x=s.cloud G o.corners o.marks true 0 y) :
    o.CommonLargePatch x y ∨ o.CommonEdgeSupport x y := by
  obtain ⟨p,draw⟩ := planar
  have sub : Drawing K (p ∘ o.vertex) := restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  obtain ⟨m,map,data⟩ := double_contact_faces o faces jordan draw three
  have ends (e : s.graph.edgeSet) : ∃ a b, e.val=s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  choose a b ab using ends
  choose lens side sides using fun (e : s.graph.edgeSet) => data e (a e) (b e) (ab e)
  have inc e l := (sides e).2.1 l
  have rim e w l := ((sides e).1 (.inr (w,l))).trans (lens_middle e (ab e) w l)
  have classify (i : Fin m) : (∃ e, i=lens e) ∨ ∃ e l, i=side e l := by
    let w := (map.face i).middle 0
    have atI : (map.face i).OnRim (.inr w) := ⟨0,rfl⟩
    obtain one|two := through_middle map w (inc w.1 w.2).1.symm ((rim w.1 w.1 w.2).mpr rfl) (inc w.1 w.2).2 atI
    · exact Or.inl ⟨w.1,one⟩
    · exact Or.inr ⟨w.1,w.2,two⟩
  let C (i : Fin m) := Set.range (map.face i).corner
  have onLens (e) : C (lens e)={v | v ∈ e.val} := Set.ext (fun v => ((sides e).1 (.inl v)).trans (lens_corner e (ab e)))
  have long (e l) : 3≤(map.face (side e l)).length := by
    have size : 3≤Fintype.card (Fin s.order) := by cases s <;> decide
    have sum := o.outsideBundle_positive (polyhedral_marks s 2 o) size three (e,l)
    obtain ⟨z,hz⟩ : ∃ z, 0<outsideBundle G o.marks (o.midVertex (e,l)) z := by
      by_contra! none
      exact (not_le_of_gt sum) (Finset.sum_nonpos (fun z _ => none z))
    obtain ⟨v,_,on,off⟩ := (sides e).2.2 l z hz
    exact long_of_outside o _ e (ab e) (inc e l).2 on off
  obtain ⟨u,hx,hitX⟩ := covers_by_faces o (by decide) draw map x
  obtain ⟨v,hy,hitY⟩ := covers_by_faces o (by decide) draw map y
  change o.SupportedOver (C u) x at hitX
  change o.SupportedOver (C v) y at hitY
  rcases classify u with ⟨e,rfl⟩|⟨e,j,rfl⟩
  · rw [onLens] at hitX
    exact Or.inr (edge_pair o three e same hitX)
  rcases classify v with ⟨w,rfl⟩|⟨w,l,rfl⟩
  · rw [onLens] at hitY
    obtain ⟨edge,both⟩ := edge_pair o three w same.symm hitY
    exact Or.inr ⟨edge,fun u h => both u h.symm⟩
  by_cases identical : side e j=side w l
  · exact Or.inl ⟨p,draw,m,map,side e j,long e j,hx,identical ▸ hy⟩
  have one := double_face_exposed whitney sub map (side e j) (long e j)
  have two := double_face_exposed whitney sub map (side w l) (long w l)
  obtain ⟨F⟩ := facet_cornerSupport one
  obtain ⟨H⟩ := facet_cornerSupport two
  have few := double_distinct_face_corners sub map dual intersections lens side rim inc e j w l identical
  obtain ⟨edge,common⟩ := edge_of_intersection s F H few
  have otherX := o.equal_support_face three true H same.symm hitY
  have otherY := o.equal_support_face three true F same hitX
  refine Or.inr ⟨edge,?_⟩
  intro u pos
  apply pinsOver_inter o _ _ edge common
  exact pos.elim (fun h => ⟨hitX u h,otherX u h⟩) (fun h => ⟨otherY u h,hitY u h⟩)

/-- El dibujo de toda aparición doble admisible es inyectivo para un mismo
parámetro positivo pequeño, con las hipótesis ordinarias de la literatura. -/
theorem double_cloud_injective (o : Occurrence G K) (allowed : admissible s 2) (faces : PlaneSubdivisionFaces)
    (jordan : PolygonJordan) (fary : FaryWithChosenFace) (tutte : BarycentricEmbedding) (convex : ConvexBarycentricEmbedding)
    (dual : PlaneDualDeletion) (whitney : WhitneyPolyhedralFaces) (intersections : WhitneyFaceIntersections)
    (planar : Planar G.graph) (three : ThreeConnected G.graph) (excluded : ¬ HasK33ContactModel G.graph) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (s.cloud G o.corners o.marks true t) := by
  apply (s.cloud_injective_near G o.corners o.marks true).mp
  intro x y ne
  by_cases initial : s.cloud G o.corners o.marks true 0 x=s.cloud G o.corners o.marks true 0 y
  swap
  · exact ⟨0,initial⟩
  rcases double_gluing_cases o faces jordan dual whitney intersections planar three initial with common|edge
  · exact (separates_in_large_patch o allowed (by decide) three jordan fary convex whitney ne common).exists
  have rows := double_harmonic_rows o faces jordan fary (regularDiskTutte_of_barycentric tutte) planar three excluded
  exact ((double_lens_independent o faces jordan dual whitney intersections planar three).mono
    (fun _ indep => double_separates_on_edge o rows three ne edge indep)).exists

end PlanarWL.Article
