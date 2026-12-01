import PlanarWL.KieferNeuenRoot
import PlanarWL.KieferNeuenFace

/-! Lema 25 y corolario 26 de Kiefer y Neuen a partir de su teorema 23.
Una arista con un único vecino de su color propaga las clases unitarias. -/

namespace PlanarWL.Article

open Tutte
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V}

private def vertexColored (J : SimpleGraph V) (labels : V → ℕ) : Graph V :=
  ⟨J,labels,fun _ _ => 0⟩

/-- Tres colores unitarios para los clavos y un cuarto para los demás vértices. -/
noncomputable def individualizeThree (J : SimpleGraph V) (u v w : V) : Graph V :=
  vertexColored J (fun x => if x = u then 1 else if x = v then 2 else if x = w then 3 else 0)

/-- Teorema 23 de Kiefer y Neuen. El 1-WL ordinario distingue todos los
vértices tras individualizar tres vértices distintos de una misma cara. -/
def KieferNeuenFacialTriple : Prop := ∀ {V : Type} [Fintype V] (J : SimpleGraph V),
  ThreeConnected J → ∀ p, Drawing J p → ∀ z ∉ drawingTrace J p, ∀ u v w,
    u ≠ v → u ≠ w → v ≠ w →
    (∀ x ∈ ({u,v,w} : Set V), p x ∈ frontier (connectedComponentIn (drawingTrace J p)ᶜ z)) →
    ∃ r, Function.Injective (one (individualizeThree J u v w) r)

private abbrev SingletonAt (G : Graph V) (a : V) (r : ℕ) (x : V) :=
  ∀ y, pointedRound G a r x = pointedRound G a r y → x = y

private theorem root_singleton (a : V) : SingletonAt G a 0 a := by
  intro y same
  by_contra ne
  simp [pointedRound,ne] at same

private theorem next_singleton {a x : V} {r : ℕ} (h : SingletonAt G a r x) : SingletonAt G a (r+1) x :=
  fun y eq => h y (congrArg Prod.fst eq)

private def ForcedNeighbor (G : Graph V) (x y : V) : Prop :=
  G.graph.Adj x y ∧ ∀ z, profile G x z = profile G x y → z = y

private theorem forced_of_leaf {a b x y : V} (ab : G.graph.Adj a b) (xy : (skeleton G a b).Adj x y)
    (leaf : (skeleton G a b).degree x = 1) : ForcedNeighbor G x y := by
  let K := skeleton G a b
  refine ⟨xy.1,fun z same => ?_⟩
  have name : edgeNames G a b (profile G x z) := same ▸ xy.2
  have xz : K.Adj x z := ⟨names_are_edges ab name,name⟩
  exact Finset.card_le_one.mp (show (K.neighborFinset x).card ≤ 1 by
    rw [K.card_neighborFinset_eq_degree]; exact leaf.le) z ((K.mem_neighborFinset _ _).mpr xz)
      y ((K.mem_neighborFinset _ _).mpr xy)

private theorem forced_orientation (stars : StarEdgeColors G) {x y : V} (xy : G.graph.Adj x y) :
    ForcedNeighbor G x y ∨ ForcedNeighbor G y x := by
  have edge : (skeleton G x y).Adj x y := ⟨xy,Or.inl rfl⟩
  exact (stars x y xy).imp (forced_of_leaf xy edge) (forced_of_leaf xy edge.symm)

private noncomputable def witnesses (G : Graph V) (a : V) (r : ℕ) (x : V) (v : {v : V // v ≠ x}) :=
  (pointedRound G a r v,profile G x v,profile G v x)

private theorem pointed_match {a x y : V} {r : ℕ} (same : pointedRound G a (r+1) x = pointedRound G a (r+1) y) :
    ∃ e : {v : V // v ≠ x} ≃ {v : V // v ≠ y},
      ∀ v, witnesses G a r x v = witnesses G a r y (e v) :=
  (bag_eq_iff _ _).mp (congrArg Prod.snd same)

private theorem forced_singleton {a x y : V} {r : ℕ} (fixed : SingletonAt G a r x)
    (forced : ForcedNeighbor G x y) : SingletonAt G a (r+1) y := by
  intro z eq
  obtain ⟨e,he⟩ := pointed_match eq
  let t : {u : V // u ≠ y} := ⟨x,forced.1.ne⟩
  have atX : x = (e t).val := fixed _ (congrArg Prod.fst (he t))
  have atEdge : profile G x y = profile G (e t) z := congrArg (fun c => c.2.2) (he t)
  rw [← atX] at atEdge
  exact (forced.2 z atEdge.symm).symm

private def otherNeighbor {K : SimpleGraph V} {x : V} (y : K.neighborSet x) : {v : V // v ≠ x} :=
  ⟨y,(show K.Adj x y from y.property).ne.symm⟩

/-- Si la ronda inicial distingue todas las etiquetas, las rondas ancladas
posteriores refinan cada ronda de 1-WL con esas etiquetas en el grafo simple. -/
private theorem one_of_pointed {a : V} {base : ℕ} {labels : V → ℕ}
    (seed : ∀ x y, pointedRound G a base x = pointedRound G a base y → labels x = labels y)
    (r : ℕ) {x y : V} (same : pointedRound G a (base+r) x = pointedRound G a (base+r) y) :
    one (vertexColored G.graph labels) r x = one (vertexColored G.graph labels) r y := by
  induction r generalizing x y with
  | zero => exact seed x y same
  | succ r ih =>
    obtain ⟨e,he⟩ := pointed_match same
    have adj (t) := adj_of_atom (profile_atom (show profile G x t.val = profile G y (e t) from
      congrArg (fun c => c.2.1) (he t)))
    let f : G.graph.neighborSet x ≃ G.graph.neighborSet y := {
      toFun t := ⟨e (otherNeighbor t),(adj _).mp t.property⟩
      invFun t := ⟨e.symm (otherNeighbor t),(adj _).mpr (by rw [e.apply_symm_apply]; exact t.property)⟩
      left_inv t := Subtype.ext (congrArg (fun u : {v : V // v ≠ x} => u.val) (e.symm_apply_apply (otherNeighbor t)))
      right_inv t := Subtype.ext (congrArg (fun u : {v : V // v ≠ y} => u.val) (e.apply_symm_apply (otherNeighbor t))) }
    exact Prod.ext (ih (congrArg Prod.fst same)) (bag_congr f (fun v =>
      Prod.ext (ih (congrArg Prod.fst (he (otherNeighbor v)))) rfl))

private theorem fixed_triple_discrete (threePins : KieferNeuenFacialTriple) (three : ThreeConnected G.graph)
    {p : V → ℝ × ℝ} (draw : Drawing G.graph p) {z : ℝ × ℝ} (outside : z ∉ drawingTrace G.graph p)
    {u v w a : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (boundary : ∀ x ∈ ({u,v,w} : Set V), p x ∈ frontier (connectedComponentIn (drawingTrace G.graph p)ᶜ z))
    {r : ℕ} (fu : SingletonAt G a r u) (fv : SingletonAt G a r v) (fw : SingletonAt G a r w) :
    DiscreteAtRoot G a := by
  obtain ⟨s,inj⟩ := threePins G.graph three p draw z outside u v w uv uw vw boundary
  let labels := (individualizeThree G.graph u v w).vertex
  have seed (x y : V) (same : pointedRound G a r x = pointedRound G a r y) : labels x = labels y := by
    have marked (k : V) (one : SingletonAt G a r k) : x=k ↔ y=k :=
      ⟨fun eq => (one y (eq ▸ same)).symm,fun eq => (one x (eq ▸ same.symm)).symm⟩
    simp only [labels,individualizeThree,vertexColored,marked u fu,marked v fv,marked w fw]
  exact ⟨r+s,fun _ _ same => inj (one_of_pointed seed s same)⟩

private theorem fix_neighbors {x y w : V} (xy : ForcedNeighbor G x y)
    (xw : ForcedNeighbor G x w ∨ ForcedNeighbor G w x) :
    ∃ a, SingletonAt G a 2 x ∧ SingletonAt G a 2 y ∧ SingletonAt G a 2 w := by
  rcases xw with xw | wx
  · have root := root_singleton (G := G) x
    exact ⟨x,next_singleton (next_singleton root),next_singleton (forced_singleton root xy),
      next_singleton (forced_singleton root xw)⟩
  · have root := root_singleton (G := G) w
    have atX := forced_singleton root wx
    exact ⟨w,next_singleton atX,forced_singleton atX xy,next_singleton (next_singleton root)⟩

/-- Lema 25 y corolario 26. En una arista del borde de la cara se toma el
extremo que fuerza al otro. Con el siguiente vecino de ese extremo se
obtienen tres clases unitarias de la cara en dos rondas. -/
theorem starRoot_of_facial_triple (threePins : KieferNeuenFacialTriple) (faces : PlaneSubdivisionFaces) :
    KieferNeuenStarRoot := by
  intro V _ G planar three stars
  obtain ⟨p,draw⟩ := planar
  obtain ⟨n,c,z,long,out,rim,border⟩ := exists_facial_cycle faces three draw
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1<n) := ⟨by omega⟩
  have useCenter (i : ZMod n) (start : ForcedNeighbor G (c i) (c (i-1)) ∨ ForcedNeighbor G (c i) (c (i+1))) :
      ∃ a, ∀ x, FixedAtRoot G a x := by
    have prev : G.graph.Adj (c i) (c (i-1)) := by simpa only [sub_add_cancel] using (rim (i-1)).symm
    have threeFixed : ∃ a, SingletonAt G a 2 (c i) ∧ SingletonAt G a 2 (c (i-1)) ∧ SingletonAt G a 2 (c (i+1)) := by
      rcases start with left | right
      · exact fix_neighbors left (forced_orientation stars (rim i))
      · obtain ⟨a,hx,hr,hl⟩ := fix_neighbors right (forced_orientation stars prev)
        exact ⟨a,hx,hl,hr⟩
    obtain ⟨a,hx,hl,hr⟩ := threeFixed
    have sep := c.injective.ne (prev_ne_next long i)
    have onFace : ∀ x ∈ ({c i,c (i-1),c (i+1)} : Set V),
        p x ∈ frontier (connectedComponentIn (drawingTrace G.graph p)ᶜ z) := by
      intro x h
      rcases h with rfl | rfl | h
      · exact border _
      · exact border _
      · exact (Set.mem_singleton_iff.mp h) ▸ border _
    exact ⟨a,(discreteAtRoot_iff_fixed G a).mp
      (fixed_triple_discrete threePins three draw out prev.ne (rim i).ne sep onFace hx hl hr)⟩
  rcases forced_orientation stars (rim 0) with forward | backward
  · exact useCenter 0 (Or.inr forward)
  · apply useCenter (0+1)
    exact Or.inl (by simpa using backward)

end PlanarWL.Article
