import PlanarWL.SkeletonRegions

/-! Caminos en un solo lado de un contorno poligonal. -/

namespace PlanarWL.Tutte

/-- Consecuencia del teorema de Jordan en un disco. En un grafo plano
dos caminos que unen extremos alternados en un mismo lado de la poligonal
tienen un vértice común (Diestel, §4.1, lema del arco que corta un disco).
Se enuncia la consecuencia de alcanzabilidad, válida también para paseos. -/
def AlternatingDiskPaths : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ u : ZMod n → ℝ × ℝ, Drawing (polygonGraph n) u → ∀ z ∉ boundaryTrace u id,
  ∀ (J : SimpleGraph X) (p : X → ℝ × ℝ), Drawing J p →
  (∀ a b, J.Adj a b → openSegment ℝ (p a) (p b) ⊆ connectedComponentIn (boundaryTrace u id)ᶜ z) →
  ∀ i j k l : ZMod n, i.val < j.val → j.val < k.val → k.val < l.val →
  ∀ a b c d : X, p a=u i → p b=u j → p c=u k → p d=u l →
    J.Reachable a c → J.Reachable b d → J.Reachable a b

variable {V I : Type} {G : SimpleGraph V} {K : SimpleGraph I} {p : V → ℝ × ℝ} {c : I ↪ V}

/-- Subgrafo de los vértices permitidos, con las aristas cuyo interior
está en la región elegida. Incluye las cuerdas directas que pasan por ella. -/
def regionGraph (G : SimpleGraph V) (p : V → ℝ × ℝ) (D : Set V) (R : Set (ℝ × ℝ)) : SimpleGraph {v // v ∉ D} where
  Adj x y := G.Adj x y ∧ openSegment ℝ (p x) (p y) ⊆ R
  symm x y h := ⟨h.1.symm,openSegment_symm ℝ (p y) (p x) ▸ h.2⟩
  loopless _ h := h.1.ne rfl

theorem DrawnSkeleton.contact_within (d : DrawnSkeleton G K p c) (D : Set V) (only : D ⊆ Set.range c)
    {a b : I} (alive : c a ∉ D) (live : c b ∉ D) (nou : ¬K.Adj a b) (h : SkeletonContact G (Set.range c) (c a) (c b))
    {R : Set (ℝ × ℝ)} (unique : ∀ z ∉ drawingTrace K (p ∘ c),
      p (c a) ∈ frontier (connectedComponentIn (drawingTrace K (p ∘ c))ᶜ z) →
      p (c b) ∈ frontier (connectedComponentIn (drawingTrace K (p ∘ c))ᶜ z) →
        connectedComponentIn (drawingTrace K (p ∘ c))ᶜ z = R) :
    (regionGraph G p D R).Reachable ⟨c a,alive⟩ ⟨c b,live⟩ := by
  let T := drawingTrace K (p ∘ c)
  let J := regionGraph G p D R
  obtain direct | ⟨u,v,first,path,last⟩ := h.2.2.2
  · obtain ⟨z,off,one,two,within⟩ := d.direct_region nou direct
    exact SimpleGraph.Adj.reachable (show J.Adj _ _ from ⟨direct,(unique z off one two) ▸ within⟩)
  · let A := G.induce (Set.range c)ᶜ
    let leaf (x : {v // v ∉ Set.range c}) : {v // v ∉ D} := ⟨x,mt (@only x) x.property⟩
    have reg : connectedComponentIn Tᶜ (p u) = R := unique _ (d.off u.property)
      (d.contact_frontier u ⟨fun h => h.choose ⟨a,rfl⟩,u,⟨u.property,.refl _⟩,first.symm⟩)
      (d.contact_frontier u ⟨fun h => h.choose ⟨b,rfl⟩,v,⟨v.property,path⟩,last⟩)
    have same (x : {v // v ∉ Set.range c}) (ux : A.Reachable u x) : connectedComponentIn Tᶜ (p x) = R :=
      (connectedComponentIn_eq (d.patch_region ux)).symm.trans reg
    have walk {x : {v // v ∉ Set.range c}} (w : Relation.ReflTransGen A.Adj u x) : J.Reachable (leaf u) (leaf x) := by
      induction w with
      | refl => exact .refl _
      | @tail x y w e ih =>
        apply ih.trans
        have inFace := same x ((A.reachable_iff_reflTransGen _ _).mpr w)
        exact SimpleGraph.Adj.reachable (show J.Adj (leaf x) (leaf y) from
          ⟨e,inFace ▸ d.incident_segment (show G.Adj x y from e) x.property⟩)
    have left : J.Adj (leaf u) ⟨c a,alive⟩ := ⟨first.symm,reg ▸ d.incident_segment first.symm u.property⟩
    have right : J.Adj (leaf v) ⟨c b,live⟩ := ⟨last,(same _ path) ▸ d.incident_segment last v.property⟩
    exact left.symm.reachable.trans ((walk ((A.reachable_iff_reflTransGen _ _).mp path)).trans right.reachable)

end PlanarWL.Tutte
