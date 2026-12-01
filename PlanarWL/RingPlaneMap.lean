import PlanarWL.RingNoncrossing
import PlanarWL.RingConnectivity
import PlanarWL.PlaneFaceCycles

/-! Aplicación de los teoremas faciales bibliográficos al anillo de una
aparición arbitraria. -/

namespace PlanarWL.Article

open scoped Classical
variable {n : ℕ} [NeZero n]
local notation "K" => subdivision (SimpleGraph.cycleGraph n) 2

private noncomputable def ringBoundaryOfCycle (size : 3 ≤ n) (h : Tutte.SubdivisionBoundary K) : RingBoundary n where
  length := h.length
  two := h.two
  corners := h.corner.trans (ZMod.finEquiv n).toEmbedding
  lanes := h.middle.trans (ringLane size).symm.toEmbedding
  step j := by
    let w := (ringLane size).symm (h.middle j)
    let c (j) := ZMod.finEquiv n (h.corner j)
    change (w.1=c j ∧ c (j+1)=c j+1) ∨ (w.1=c (j+1) ∧ c j=c (j+1)+1)
    have ends : (h.middle j).1.val = s((ZMod.finEquiv n).symm w.1,(ZMod.finEquiv n).symm (w.1+1)) := by
      simpa only [w,Equiv.apply_symm_apply] using ringLane_ends size w
    have atEnd (v : Fin n) (edge : (K).Adj (.inr (h.middle j)) (.inl v)) : ZMod.finEquiv n v=w.1 ∨ ZMod.finEquiv n v=w.1+1 := by
      change v ∈ (h.middle j).1.val at edge
      rw [ends,Sym2.mem_iff] at edge
      rcases edge with e|e
      · exact Or.inl ((congrArg (ZMod.finEquiv n) e).trans ((ZMod.finEquiv n).apply_symm_apply _))
      · exact Or.inr ((congrArg (ZMod.finEquiv n) e).trans ((ZMod.finEquiv n).apply_symm_apply _))
    have ne : c j ≠ c (j+1) := by
      intro same
      have eq := h.corner.injective ((ZMod.finEquiv n).injective same)
      letI : Fact (1<h.length) := ⟨h.two⟩
      exact (one_ne_zero : (1 : ZMod h.length)≠0) (add_eq_left.mp eq.symm)
    obtain one | one := atEnd _ (h.incidences j).1
    · exact Or.inl ⟨one.symm,(atEnd _ (h.incidences j).2).resolve_left (fun e => ne (one.trans e.symm)) |>.trans (congrArg (·+1) one.symm)⟩
    · have two := (atEnd _ (h.incidences j).2).resolve_right (fun e => ne (one.trans e.symm))
      exact Or.inr ⟨two.symm,one.trans (congrArg (·+1) two.symm)⟩

private theorem ringBoundary_middle (size : 3 ≤ n) (f : Tutte.SubdivisionBoundary K) (a : ZMod n × Bool) :
    (ringBoundaryOfCycle size f).Uses a ↔ f.OnRim (.inr (ringLane size a)) := by
  exact ⟨fun ⟨j,h⟩ => ⟨j,(ringLane size).symm_apply_eq.mp h⟩,
    fun ⟨j,h⟩ => ⟨j,(ringLane size).symm_apply_eq.mpr h⟩⟩

private theorem ringBoundary_corner (size : 3 ≤ n) (f : Tutte.SubdivisionBoundary K) (i : ZMod n) :
    i ∈ Set.range (ringBoundaryOfCycle size f).corners ↔ f.OnRim (.inl ((ZMod.finEquiv n).symm i)) := by
  exact ⟨fun ⟨j,h⟩ => ⟨j,(ZMod.finEquiv n).toEquiv.apply_eq_iff_eq_symm_apply.mp h⟩,
    fun ⟨j,h⟩ => ⟨j,(ZMod.finEquiv n).toEquiv.apply_eq_iff_eq_symm_apply.mpr h⟩⟩

variable {V : Type} [Fintype V] {G : Graph V} {o : Occurrence G K}

/-- Del dibujo planar y la 2-conexión del esqueleto se obtienen sus
contornos, sus dos lados y la no alternación de los contactos de cada lado. -/
theorem ring_face_incidence_of_plane (maps : Tutte.PlaneSubdivisionFaces) (crossing : Tutte.AlternatingDiskPaths)
    (size : 3 ≤ n) (planar : Planar G.graph) (o : Occurrence G K) :
    ∃ r : RingFaceIncidence o size, ∀ f (long : 3 ≤ (r.map.face f).length), r.toRingRegions.IsFacialSide long := by
  obtain ⟨p,draw⟩ := planar
  let q := p ∘ o.vertex
  have sub : Drawing K q := Tutte.restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  have mid (u : (SimpleGraph.cycleGraph n).edgeSet × Fin 2) : ∃ a b : Fin n, a≠b ∧ ∀ v, (K).Adj (.inr u) (.inl v) ↔ v=a ∨ v=b := by
    obtain ⟨i,j,pair⟩ : ∃ i j, u.1.val=s(i,j) := Sym2.inductionOn u.1.val fun i j => ⟨i,j,rfl⟩
    have edge : (SimpleGraph.cycleGraph n).Adj i j := (show s(i,j) ∈ (SimpleGraph.cycleGraph n).edgeSet from pair ▸ u.1.property)
    exact ⟨i,j,edge.ne,fun v => by change v ∈ u.1.val ↔ _; rw [pair,Sym2.mem_iff]⟩
  have ecard : Fintype.card ((SimpleGraph.cycleGraph n).edgeSet × Fin 2) = n*2 := by
    simpa only [Fintype.card_prod,ZMod.card,Fintype.card_bool] using (Fintype.card_congr (ringLane size)).symm
  have total : 3 ≤ Fintype.card (Fin n ⊕ ((SimpleGraph.cycleGraph n).edgeSet × Fin 2)) := by
    rw [Fintype.card_sum,Fintype.card_fin,ecard]; omega
  obtain ⟨m,h,⟨map⟩⟩ := maps K q sub (fun _ _ h => (by omega : 2≠0) h.1) (fun _ _ => id) mid total (ring_delete_one size)
  have count : m=n+2 := by rw [Fintype.card_fin,ecard] at h; omega
  subst m
  let faces : RingBoundaryMap n := {
    face := fun f => ringBoundaryOfCycle size (map.face f)
    twice := fun a => by simpa only [ringBoundary_middle] using map.twice (ringLane size a) }
  let r : RingRegions o size := {
    map := faces, p := p, draw := draw, region := map.region, complete := map.complete
    atMiddle := fun f a => (map.boundary f (.inr (ringLane size a))).trans (ringBoundary_middle size _ _).symm
    atCorner := fun f i => (map.boundary f (.inl ((ZMod.finEquiv n).symm i))).trans (ringBoundary_corner size _ _).symm }
  have side (f) (long : 3 ≤ (r.map.face f).length) : r.IsFacialSide long := by
    have outline (x) : x ∈ Set.range (r.rimNode long) ↔ (map.face f).OnRim x := by
      obtain b|e := x
      · have covers := (r.map.face f).global long
        have bij : Function.Bijective (r.map.face f).corners := (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨(r.map.face f).corners.injective,by simp only [ZMod.card,covers.1]⟩
        have within := (ringBoundary_corner size (map.face f) (ZMod.finEquiv n b)).mp (bij.2 _)
        exact iff_of_true (r.rimNode_corner long b) (by simpa only [RingEquiv.symm_apply_apply] using within)
      · obtain ⟨w,rfl⟩ := (ringLane size).surjective e
        exact (r.rimNode_middle long w).trans (ringBoundary_middle size _ w)
    obtain ⟨z,off,full,curve⟩ := map.side f (by omega : 3 ≤ n*2) (r.rimNode long) (r.rim_index_edge long) outline
    refine ⟨z,off,full,?_⟩
    have eq : Tutte.boundaryTrace q (r.rimNode long)=Tutte.boundaryTrace r.p (r.rim long) := by
      simp only [Tutte.boundaryTrace,q,Function.comp_apply,r.fromNode]
      rfl
    exact curve.trans (congrArg (fun T : Set (ℝ × ℝ) => connectedComponentIn Tᶜ z) eq)
  exact ⟨r.incidence_of_disk_paths crossing side,side⟩

end PlanarWL.Article
