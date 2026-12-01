import PlanarWL.KieferNeuenClassification
import PlanarWL.CycleSelection

/-! El paso de estabilidad de la demostración del lema 28 de Kiefer y
Neuen. En una componente cuyo complemento alberga todos los demás soportes,
la frontera exterior es unión de clases diagonales dentro de la componente
(afirmación 29). -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {a b : V}

def endMark (G : Graph V) (a b : V) (r : StableColor) : Prop :=
  r = profile G a a ∨ r = profile G b b

theorem active_marked (ab : G.graph.Adj a b) (v : V) :
    v ∈ markedSet G (endMark G a b) ↔ ∃ u, (skeleton G a b).Adj u v := by
  let K := skeleton G a b
  have step : K.Adj a b := ⟨ab,Or.inl rfl⟩
  have transfer {x y z : V} (diag : profile G x x = profile G y y) (edge : K.Adj z x) :
      ∃ w, K.Adj w y := by
    obtain ⟨σ,hσ⟩ := match_witnesses diag
    have name := (hσ z).2 ▸ edge.2
    exact ⟨σ z,names_are_edges ab name,name⟩
  constructor
  · rintro (h|h)
    · exact transfer h.symm step.symm
    · exact transfer h.symm step
  · rintro ⟨u,_,h|h⟩
    · exact Or.inr (profile_right_endpoint h)
    · exact Or.inl (profile_right_endpoint h)

omit [Fintype V] in
private theorem reaches_iff_mem {J : SimpleGraph V} (C : J.ConnectedComponent)
    {x : V} (hx : x ∈ C.supp) (z : V) : J.Reachable x z ↔ z ∈ C.supp := by
  rw [← SimpleGraph.ConnectedComponent.eq,C.mem_supp_iff,(C.mem_supp_iff x).mp hx]
  exact eq_comm

omit [Fintype V] in
private theorem patch_contact_iff_other {K : SimpleGraph V} (C : K.ConnectedComponent) (S : Set V)
    (sub : C.supp ⊆ S) (root : {v // v ∉ C.supp}) (marked : root.val ∈ S)
    (others : ∀ t : {v // v ∉ C.supp}, t.val ∈ S → (G.graph.induce C.suppᶜ).Reachable root t)
    {u : V} (hu : u ∈ C.supp) :
    u ∈ contacts G.graph (patchSet G.graph C.supp root) ↔
      ∃ z, SkeletonContact G.graph S u z ∧ ¬ K.Reachable u z := by
  let F := C.supp
  let J := G.graph
  constructor
  · rintro ⟨_,y,⟨off,path⟩,yu⟩
    let v : {w // w ∉ F} := ⟨y,off⟩
    have remote : ReachesOther J F S v := ⟨root,marked,path.symm⟩
    obtain ⟨z,away,hit⟩ := (hit_other_iff sub v).mpr remote
    have uz : u ≠ z := fun eq => away (eq ▸ hu)
    refine ⟨z,⟨sub hu,hit.target_mem,uz,?_⟩,fun reach => away ((reaches_iff_mem C hu z).mp reach)⟩
    by_cases hy : y ∈ S
    · have same : y = z := by
        cases hit with
        | finish => rfl
        | step no _ _ => exact (no hy).elim
      exact Or.inl (same ▸ yu.symm)
    · obtain ⟨_,w,walk,last⟩ := (hitWalk_iff_contact hy).mp hit
      exact Or.inr ⟨⟨y,hy⟩,w,yu.symm,walk,last⟩
  · rintro ⟨z,⟨_,hz,_,touch⟩,separate⟩
    have zoff : z ∉ F := fun inside => separate ((reaches_iff_mem C hu z).mpr inside)
    let z' : {w // w ∉ F} := ⟨z,zoff⟩
    have path := others z' hz
    refine ⟨fun inside => inside.choose hu,?_⟩
    rcases touch with edge|⟨v,w,first,walk,last⟩
    · exact ⟨z,⟨zoff,path⟩,edge.symm⟩
    · let inc := J.induceHomOfLE (show Sᶜ ⊆ Fᶜ from Set.compl_subset_compl.mpr sub)
      have finalEdge : (J.induce Fᶜ).Adj z' (inc w) := last.symm
      exact ⟨v,⟨fun h => v.property (sub h),path.trans (finalEdge.reachable.trans (walk.map inc.toHom).symm)⟩,first.symm⟩

/-- Afirmación 29. Dos vértices de una componente con el mismo color
diagonal tienen el mismo acceso a la componente exterior que contiene
todos los otros vértices activos. -/
theorem typeIII_component_contacts (ab : G.graph.Adj a b) (C : ActiveComponent (skeleton G a b))
    (root : {v // v ∉ C.val.supp}) (active : ∃ w, (skeleton G a b).Adj w root.val)
    (others : ∀ t : {v // v ∉ C.val.supp}, (∃ w,(skeleton G a b).Adj w t.val) →
      (G.graph.induce C.val.suppᶜ).Reachable root t)
    {u v : V} (hu : u ∈ C.val.supp) (hv : v ∈ C.val.supp) (colors : profile G u u = profile G v v) :
    u ∈ contacts G.graph (patchSet G.graph C.val.supp root) ↔
      v ∈ contacts G.graph (patchSet G.graph C.val.supp root) := by
  let K := skeleton G a b
  let S := markedSet G (endMark G a b)
  have sub : C.val.supp ⊆ S := by
    intro x hx
    obtain ⟨y,xy⟩ := C.exists_adj hx
    exact (active_marked ab x).mpr ⟨y,xy.symm⟩
  have contact {x : V} (hx : x ∈ C.val.supp) := patch_contact_iff_other (G:=G) C.val S sub root
    ((active_marked ab _).mpr active) (fun t ht => others t ((active_marked ab _).mp ht)) hx
  rw [contact hu,contact hv]
  have transfer {x y : V} (eq : profile G x x = profile G y y)
      (remote : ∃ z, SkeletonContact G.graph S x z ∧ ¬ K.Reachable x z) :
      ∃ z, SkeletonContact G.graph S y z ∧ ¬ K.Reachable y z := by
    obtain ⟨z,hit,apart⟩ := remote
    obtain ⟨σ,hσ⟩ := match_witnesses eq
    exact ⟨σ z,(skeletonContact_agrees G G (endMark G a b) (hσ z).1).mp hit,
      fun path => apart ((skeleton_reachable_of_profile ab (hσ z).1).mpr path)⟩
  exact ⟨transfer colors,transfer colors.symm⟩

/-- Selección de la componente utilizada antes de la afirmación 29. -/
theorem typeIII_outer_component (ab : G.graph.Adj a b) (three : ThreeConnected G.graph)
    (disconnected : ¬ (activeSkeleton G a b).Preconnected) :
    ∃ (C : ActiveComponent (skeleton G a b)) (root : {v // v ∉ C.val.supp}),
      (∃ w, (skeleton G a b).Adj w root.val) ∧
      ∀ t : {v // v ∉ C.val.supp}, (∃ w,(skeleton G a b).Adj w t.val) →
        (G.graph.induce C.val.suppᶜ).Reachable root t := by
  let K := skeleton G a b
  let S := {v | ∃ w, K.Adj w v}
  have all (v : V) : v ∈ S ↔ ∃ C : ActiveComponent K, v ∈ C.val.supp := by
    constructor
    · rintro ⟨w,edge⟩
      exact ⟨⟨K.connectedComponentMk v,v,rfl,w,edge.symm⟩,rfl⟩
    · rintro ⟨C,h⟩
      obtain ⟨w,edge⟩ := C.exists_adj h
      exact ⟨w,edge.symm⟩
  have pieces (C : ActiveComponent K) : (G.graph.induce C.val.supp).Connected := by
    apply C.val.connected_induce_supp.mono
    exact fun _ _ h => h.1
  have disjoint (C D : ActiveComponent K) (ne : C ≠ D) : Disjoint C.val.supp D.val.supp :=
    Set.disjoint_left.mpr fun v hc hd => ne (Subtype.ext (((C.val.mem_supp_iff v).mp hc).symm.trans ((D.val.mem_supp_iff v).mp hd)))
  rcases subsingleton_or_nontrivial (ActiveComponent K) with one|many
  · exfalso
    apply disconnected
    have step : K.Adj a b := ⟨ab,Or.inl rfl⟩
    let C : ActiveComponent K := ⟨K.connectedComponentMk a,a,rfl,b,step⟩
    have eq : S = C.val.supp := by
      ext v
      exact (all v).trans ⟨fun ⟨D,h⟩ => one.elim D C ▸ h,fun h => ⟨C,h⟩⟩
    change (K.induce S).Preconnected
    rw [eq]
    exact C.val.connected_induce_supp.preconnected
  · letI := many
    have pre := three.2 ∅ (by simp)
    rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
    obtain ⟨C,z,marked,rest⟩ := exists_leaf_boundary (G.graph.induceUnivIso.preconnected_iff.mp pre)
      (fun j : ActiveComponent K => j.val.supp) pieces disjoint
    exact ⟨C,z,(all _).mpr marked,fun t ht => rest t ((all _).mp ht)⟩

/-- Los dos colores diagonales de los extremos, como par no ordenado,
son los mismos en cada arista del soporte. -/
theorem skeleton_endpoint_palette {x y : V} (step : (skeleton G a b).Adj x y) :
    s(profile G x x,profile G y y) = s(profile G a a,profile G b b) := by
  rcases step.2 with h|h
  · rw [profile_right_endpoint (profile_reverse h),profile_right_endpoint h]
  · rw [profile_right_endpoint (profile_reverse h),profile_right_endpoint h,Sym2.eq_swap]

theorem skeleton_two_steps {x y z : V} (one : (skeleton G a b).Adj x y) (two : (skeleton G a b).Adj y z) :
    profile G x x = profile G z z :=
  Sym2.congr_right.mp ((skeleton_endpoint_palette one.symm).trans (skeleton_endpoint_palette two).symm)

/-- La componente y el conjunto exterior conexo seleccionados en el lema 28. -/
structure ComponentExterior (G : Graph V) (a b : V) where
  edge : G.graph.Adj a b
  comp : ActiveComponent (skeleton G a b)
  root : {v // v ∉ comp.val.supp}
  active : ∃ w, (skeleton G a b).Adj w root.val
  others : ∀ t : {v // v ∉ comp.val.supp}, (∃ w,(skeleton G a b).Adj w t.val) →
    (G.graph.induce comp.val.suppᶜ).Reachable root t

namespace ComponentExterior

variable (d : ComponentExterior G a b)
abbrev patch := patchSet G.graph d.comp.val.supp d.root
abbrev boundary := contacts G.graph d.patch

theorem transfer {x y : V} (hx : x ∈ d.comp.val.supp) (hy : y ∈ d.comp.val.supp)
    (eq : profile G x x = profile G y y) : x ∈ d.boundary ↔ y ∈ d.boundary :=
  typeIII_component_contacts d.edge d.comp d.root d.active d.others hx hy eq

theorem hits_edges (three : ThreeConnected G.graph) {x y : V} (hx : x ∈ d.comp.val.supp)
    (xy : (skeleton G a b).Adj x y) : x ∈ d.boundary ∨ y ∈ d.boundary := by
  have root : d.root.val ∈ d.patch := ⟨d.root.property,.refl _⟩
  have someHit : d.boundary.Nonempty := by
    by_contra! empty
    have none (v : V) : v ∉ d.boundary := by simp [empty]
    have count := three_contacts three ⟨d.root.val,root⟩ (fun h => h.choose hx) (none x)
    have zero : d.boundary.toFinite.toFinset = ∅ := by
      ext v
      simp only [Set.Finite.mem_toFinset,Finset.not_mem_empty,iff_false]
      exact none v
    rw [zero,Finset.card_empty] at count
    omega
  obtain ⟨z,hz⟩ := someHit
  have inside := patch_contacts_subset d.root hz
  obtain ⟨w,zw⟩ := d.comp.exists_adj inside
  have palette := (skeleton_endpoint_palette zw).trans (skeleton_endpoint_palette xy).symm
  rcases Sym2.eq_iff.mp palette with h|h
  · exact Or.inl ((d.transfer inside hx h.1).mp hz)
  · exact Or.inr ((d.transfer inside ((d.comp.val.mem_supp_congr_adj xy).mp hx) h.1).mp hz)

theorem remote_contact {x z : V} (inside : x ∈ d.comp.val.supp) (hit : SkeletonContact G.graph
    (markedSet G (endMark G a b)) x z) (outside : z ∉ d.comp.val.supp) : x ∈ d.boundary := by
  have sub : d.comp.val.supp ⊆ markedSet G (endMark G a b) := by
    intro i hi
    obtain ⟨j,ij⟩ := d.comp.exists_adj hi
    exact (active_marked d.edge _).mpr ⟨j,ij.symm⟩
  exact (patch_contact_iff_other (G:=G) d.comp.val _ sub d.root
    ((active_marked d.edge _).mpr d.active) (fun t ht => d.others t ((active_marked d.edge _).mp ht)) inside).mpr
      ⟨z,hit,fun reach => outside ((reaches_iff_mem d.comp.val inside z).mp reach)⟩

end ComponentExterior
end PlanarWL.Article
