import PlanarWL.PolyhedralFaceMap
import PlanarWL.Article
import PlanarWL.PatchCycle

/-! Los contactos seleccionados de cada gemelo están en su cara grande.
Los gemelos del mismo haz tienen caras grandes distintas. -/

namespace PlanarWL.Article

open Core PolyhedralPins
open scoped Classical
variable {s : Solid}
local notation "K" => subdivision s.graph 2
local notation "Node" => Fin s.order ⊕ (s.graph.edgeSet × Fin 2)

theorem boundary_edge_of_subdivision {B : Type} {J : SimpleGraph B} {l : ℕ}
    (f : Tutte.SubdivisionBoundary (subdivision J l)) (k : ZMod f.length) :
    (f.middle k).1.val = s(f.corner k,f.corner (k+1)) := by
  letI : NeZero f.length := ⟨by have := f.two; omega⟩
  letI : Fact (1<f.length) := ⟨f.two⟩
  have distinct (k : ZMod f.length) : f.corner k≠f.corner (k+1) :=
    fun h => (one_ne_zero : (1:ZMod f.length)≠0) (add_eq_left.mp (f.corner.injective h).symm)
  obtain ⟨u,v,uv⟩ : ∃ u v, (f.middle k).1.val=s(u,v) := Sym2.inductionOn (f.middle k).1.val fun u v => ⟨u,v,rfl⟩
  obtain ⟨one,two⟩ := f.incidences k
  change f.corner k ∈ (f.middle k).1.val at one
  change f.corner (k+1) ∈ (f.middle k).1.val at two
  rw [uv,Sym2.mem_iff] at one two
  rw [uv,Sym2.eq_iff]
  rcases one with h|h <;> rcases two with g|g
  · exact (distinct k (h.trans g.symm)).elim
  · exact Or.inl ⟨h.symm,g.symm⟩
  · exact Or.inr ⟨g.symm,h.symm⟩
  · exact (distinct k (h.trans g.symm)).elim

theorem subdivision_boundary_ends {l : ℕ} (f : Tutte.SubdivisionBoundary (subdivision s.graph l)) (k : ZMod f.length) :
    (f.middle k).1.val = s(f.corner k,f.corner (k+1)) := boundary_edge_of_subdivision f k

theorem double_boundary_ends (f : Tutte.SubdivisionBoundary K) (k : ZMod f.length) :
    (f.middle k).1.val = s(f.corner k,f.corner (k+1)) := subdivision_boundary_ends f k

private theorem only_lens (f : Tutte.SubdivisionBoundary K) (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b))
    (left : f.OnRim (.inr (e,0))) (right : f.OnRim (.inr (e,1))) :
    ∀ z, f.OnRim z → z ∈ Set.range (lensRim e ends) := by
  letI : NeZero f.length := ⟨by have := f.two; omega⟩
  letI : Fact (1<f.length) := ⟨f.two⟩
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  have diff : i≠j := fun eq => (zero_ne_one : (0:Fin 2)≠1) (congrArg Prod.snd (hi.symm.trans ((congrArg f.middle eq).trans hj)))
  have pair := double_boundary_ends f
  have same : s(f.corner i,f.corner (i+1))=s(f.corner j,f.corner (j+1)) := by
    rw [← pair,← pair,hi,hj]
  obtain ij | ⟨advance,back⟩ := Sym2.eq_iff.mp same
  · exact (diff (f.corner.injective ij.1)).elim
  have stepI := f.corner.injective back
  have stepJ := (f.corner.injective advance).symm
  have all (k : ZMod f.length) : k=i ∨ k=j := by
    have next (t : ℕ) : i+(t : ZMod f.length)=i ∨ i+(t : ZMod f.length)=j := by
      induction t with
      | zero => exact Or.inl (by simp)
      | succ t ih =>
        rw [Nat.cast_succ,←add_assoc]
        exact ih.elim (fun h => Or.inr ((congrArg (·+1) h).trans stepI)) (fun h => Or.inl ((congrArg (·+1) h).trans stepJ))
    simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using next (k-i).val
  rintro (c|⟨u,v⟩) ⟨k,atK⟩
  · apply (lens_corner e ends).mpr
    rw [←atK]
    have within (k) : f.corner k ∈ (f.middle k).1.val := (f.incidences k).1
    rcases all k with rfl|rfl
    · simpa only [hi] using within k
    · simpa only [hj] using within k
  · apply (lens_middle e ends u v).mpr
    rcases all k with rfl|rfl
    · exact congrArg Prod.fst (atK.symm.trans hi)
    · exact congrArg Prod.fst (atK.symm.trans hj)

private theorem outside_lens {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G K)
    (e : s.graph.edgeSet) {a b : Fin s.order} (ends : e.val=s(a,b)) (k : Fin 2) {x : V}
    (pos : 0 < outsideBundle G o.marks (o.midVertex (e,k)) x) :
    ∃ z : Node, o.vertex z=x ∧ z ∉ Set.range (lensRim e ends) ∧
      SkeletonContact G.graph (Set.range o.vertex) (o.midVertex (e,k)) (o.vertex z) := by
  let m := polyhedral_marks s 2 o
  unfold outsideBundle indicator at pos
  split_ifs at pos with selected
  · obtain ⟨_,hit,no,other⟩ := selected
    rw [o.subdivision_support m] at hit
    obtain ⟨z,rfl⟩ := hit.2.1
    refine ⟨z,rfl,?_,hit⟩
    intro on
    obtain c|⟨u,l⟩ := z
    · have endpoint := (lens_corner e ends).mp on
      rw [ends,Sym2.mem_iff] at endpoint
      rw [o.incidence_ends m _ ends] at no
      rcases endpoint with rfl|rfl <;> simp [indicator] at no
      · exact no.1 rfl
      · exact no.2 rfl
    · exact other ((o.same_bundle_iff m _ _).mpr ((lens_middle e ends u l).mp on).symm)
  · exact False.elim (lt_irrefl _ pos)

theorem double_contact_faces {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G K)
    (published : Tutte.PlaneSubdivisionFaces) (jordan : Tutte.PolygonJordan) {p : V → ℝ × ℝ} (draw : Drawing G.graph p)
    (three : ThreeConnected G.graph) :
    ∃ (m : ℕ) (map : Tutte.SubdivisionFaceMap K (p ∘ o.vertex) m), ∀ (e : s.graph.edgeSet) (a b : Fin s.order) (ends : e.val=s(a,b)),
      ∃ (lens : Fin m) (side : Fin 2 ↪ Fin m), (∀ z, (map.face lens).OnRim z ↔ z ∈ Set.range (lensRim e ends)) ∧
        (∀ k, side k≠lens ∧ (map.face (side k)).OnRim (.inr (e,k))) ∧
        ∀ k x, 0 < outsideBundle G o.marks (o.midVertex (e,k)) x →
          ∃ z, o.vertex z=x ∧ (map.face (side k)).OnRim z ∧ z ∉ Set.range (lensRim e ends) := by
  obtain ⟨m,⟨map⟩⟩ := double_face_map o published draw
  refine ⟨m,map,?_⟩
  intro e a b ends
  let q := p ∘ o.vertex
  let c := lensRim e ends
  have sub : Tutte.DrawnSkeleton G.graph K p o.vertex := ⟨draw,fun h => (o.iso.map_rel_iff.mpr h).1⟩
  have drawn : Drawing K q := Tutte.restrict_drawing o.vertex (fun h => (o.iso.map_rel_iff.mpr h).1) draw
  obtain ⟨w,off,_,front⟩ := polyhedral_lens_face e ends o jordan draw
  obtain ⟨lens,whereLens⟩ := map.complete w off
  have rim (z : Node) : (map.face lens).OnRim z ↔ z ∈ Set.range c := by
    rw [← map.boundary,← whereLens,front]
    refine ⟨fun h => Classical.byContradiction (fun away => Tutte.vertex_off_trace drawn (lensRim_step e ends) away h),?_⟩
    rintro ⟨i,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩
  let on (k : Fin 2) := Finset.univ.filter (fun f => (map.face f).OnRim (.inr (e,k)))
  have two (k) : (on k).card=2 := map.twice (e,k)
  have inSet (k f) : f ∈ on k ↔ (map.face f).OnRim (.inr (e,k)) := by simp [on]
  have chosen (k) : ∃ f : Fin m, f≠lens ∧ f∈on k ∧ ∀ g ∈ on k, g=lens ∨ g=f := by
    have h : lens ∈ on k := (inSet k _).mpr ((rim _).mpr ((lens_middle e ends _ _).mpr rfl))
    obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp (two k)
    have list (g) : g ∈ on k ↔ g=u ∨ g=v := by rw [eq]; simp
    rcases (list _).mp h with rfl|rfl
    · exact ⟨v,ne.symm,(list _).mpr (Or.inr rfl),fun g hg => (list g).mp hg⟩
    · exact ⟨u,ne,(list _).mpr (Or.inl rfl),fun g hg => ((list g).mp hg).symm⟩
  let side (k) := (chosen k).choose
  have choice (k) := (chosen k).choose_spec
  have select (k x) (pos : 0 < outsideBundle G o.marks (o.midVertex (e,k)) x) :
      ∃ z, o.vertex z=x ∧ (map.face (side k)).OnRim z ∧ z ∉ Set.range c := by
    obtain ⟨z,hz,away,contact⟩ := outside_lens o e ends k pos
    have nonadj : ¬(K).Adj (.inr (e,k)) z := by
      obtain v|v := z
      · exact fun adj => away ((lens_corner e ends).mpr adj)
      · exact id
    obtain ⟨u,off,left,right⟩ := sub.contact_cofacial nonadj contact
    obtain ⟨g,whereG⟩ := map.complete u off
    rw [whereG] at left right
    have h := (map.boundary g z).mp right
    have atFace := (choice k).2.2 g ((inSet k g).mpr ((map.boundary g (.inr (e,k))).mp left))
    change g=lens ∨ g=side k at atFace
    rcases atFace with rfl|eq
    · exact (away ((rim _).mp h)).elim
    · exact ⟨z,hz,eq ▸ h,away⟩
  have diff : side 0 ≠ side 1 := by
    intro same
    have one : (map.face (side 0)).OnRim (.inr (e,0)) := (inSet 0 _).mp (choice 0).2.1
    have two : (map.face (side 1)).OnRim (.inr (e,1)) := (inSet 1 _).mp (choice 1).2.1
    have size : 3 ≤ Fintype.card (Fin s.order) := by cases s <;> decide
    have positive := o.outsideBundle_positive (polyhedral_marks s 2 o) size three (e,0)
    obtain ⟨x,hx⟩ : ∃ x, 0 < outsideBundle G o.marks (o.midVertex (e,0)) x := by
      by_contra noHit
      push_neg at noHit
      exact (not_le_of_gt positive) (Finset.sum_nonpos fun x _ => noHit x)
    obtain ⟨z,_,onFace,away⟩ := select 0 x hx
    rw [←same] at two
    exact away (only_lens (map.face (side 0)) e ends one two z onFace)
  have inj : Function.Injective side := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (diff h).elim | exact (diff h.symm).elim
  exact ⟨lens,⟨side,inj⟩,rim,fun k => ⟨(choice k).1,(inSet k _).mp (choice k).2.1⟩,select⟩

/-- Una componente exterior nunca toca todos los clavos: si una cara
contuviese los dos gemelos del haz y otra esquina, su frontera dejaría de
ser un ciclo simple. Tutte en la lente da la separación dentro de cada
componente que exige el lema de soportes. -/
theorem double_harmonic_rows {V : Type} [Fintype V] {G : Graph V} (o : Occurrence G K)
    (faces : Tutte.PlaneSubdivisionFaces) (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    (tutte : Tutte.RegularDiskTutte) (planar : Planar G.graph) (three : ThreeConnected G.graph)
    (excluded : ¬ HasK33ContactModel G.graph) : Function.Injective (boundaryWeights G (markedSet G o.marks.skeleton)) := by
  obtain ⟨p,draw⟩ := planar
  obtain ⟨m,⟨map⟩⟩ := double_face_map o faces draw
  let S := markedSet G o.marks.skeleton
  have support : S = Set.range o.vertex := o.subdivision_support (polyhedral_marks s 2 o)
  have member (u : Node) : o.vertex u ∈ markedSet G o.marks.skeleton := by
    change o.vertex u ∈ S
    rw [support]
    exact ⟨u,rfl⟩
  have sub : Tutte.DrawnSkeleton G.graph K p o.vertex := ⟨draw,fun h => (o.iso.map_rel_iff.mpr h).1⟩
  obtain ⟨a,b,edge⟩ : ∃ a b, s.graph.Adj a b := by
    refine ⟨0,?_⟩
    change (s.neighbors 0).Nonempty
    cases s <;> decide
  let e : s.graph.edgeSet := ⟨s(a,b),edge⟩
  have third : ∃ i : Fin s.order, i ∉ e.val := by
    by_contra! all
    have card : (Finset.univ : Finset (Fin s.order)) ⊆ {a,b} := by
      intro i _
      exact Finset.mem_insert.mpr ((Sym2.mem_iff.mp (all i)).imp_right Finset.mem_singleton.mpr)
    have count := Finset.card_le_card card
    rw [Finset.card_univ,Finset.card_pair edge.ne,Fintype.card_fin] at count
    have size : 3 ≤ s.order := by cases s <;> decide
    omega
  obtain ⟨i,other⟩ := third
  let c := lensRim e (a:=a) (b:=b) rfl
  apply boundaryWeights_injective three excluded
  · intro x
    obtain ⟨f,reg⟩ := map.complete (p x) (sub.off (by rw [←support]; exact x.property))
    by_contra! every
    have full (u : Node) : (map.face f).OnRim u := by
      apply (map.boundary f _).mp
      rw [←reg]
      exact sub.contact_of_range support x (every (o.vertex u) (member u))
    exact other ((lens_corner e (a:=a) (b:=b) rfl).mp (only_lens (map.face f) e rfl (full _) (full _) (.inl i) (full _)))
  · apply Tutte.patch_drawings_of_cycle jordan fary tutte ⟨p,draw⟩ three (c.trans o.vertex) (by decide)
    · exact fun j => sub.edges (lensRim_step e rfl j)
    · rintro _ ⟨j,rfl⟩
      exact member (c j)

end PlanarWL.Article
