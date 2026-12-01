import PlanarWL.FaryWoodSphereLink
import PlanarWL.FaryWoodStar

/-! Elección de una contracción sin disponer aún de un dibujo. La
conectividad de los enlaces descarta una cara doble salvo en el caso
base, y la separación de cuerdas da un radio que evita la arista marcada. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem card_le_three_of_cover {a b c : V} (all : ∀ x, x=a ∨ x=b ∨ x=c) : Fintype.card V ≤ 3 := by
  classical
  let K : Finset V := {a,b,c}
  have sub : Finset.univ ⊆ K := fun x _ => by simpa [K] using all x
  exact (Finset.card_le_card sub).trans (by
    calc
      K.card ≤ ({b,c} : Finset V).card+1 := Finset.card_insert_le _ _
      _ ≤ (({c} : Finset V).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp)

omit [Fintype V] in
private theorem two_neighbors (T : TriangleFaces G) (links : T.ConnectedLinks) {s i j : V}
    (f : T.Face s i j) (g : T.Face s j i) {x} (sx : G.Adj s x) : x=i ∨ x=j := by
  classical
  let v (z : V) : ℤ := if z=i ∨ z=j then 1 else 0
  have step (a b : V) (face : T.Face s a b) : (a=i ∨ a=j) ↔ (b=i ∨ b=j) := by
    constructor
    · rintro (rfl|rfl)
      · exact Or.inr (T.unique face f)
      · exact Or.inl (T.unique face g)
    · rintro (rfl|rfl)
      · exact Or.inr (T.unique (T.cycle (T.cycle face)) (T.cycle (T.cycle g)))
      · exact Or.inl (T.unique (T.cycle (T.cycle face)) (T.cycle (T.cycle f)))
  have eq := links s v (fun a b face => by simp only [v,step a b face]) x i sx (T.side f)
  by_contra no
  simp [v,no] at eq

theorem no_double (T : TriangleFaces G) (links : T.ConnectedLinks) (conn : G.Preconnected)
    (big : 3 < Fintype.card V) {s i j : V} (f : T.Face s i j) : ¬T.Face i s j := by
  intro back
  have next {x y} (one : x=s ∨ x=i ∨ x=j) (e : G.Adj x y) : y=s ∨ y=i ∨ y=j := by
    rcases one with rfl|rfl|rfl
    · exact Or.inr (two_neighbors T links f (T.cycle back) e)
    · exact (two_neighbors T links (T.cycle f) back e).elim (fun h => Or.inr (Or.inr h)) Or.inl
    · exact (two_neighbors T links (T.cycle (T.cycle f)) (T.cycle (T.cycle back)) e).imp id Or.inl
  apply not_le_of_gt big
  apply card_le_three_of_cover (a:=s) (b:=i) (c:=j)
  intro x
  have path := (G.reachable_iff_reflTransGen s x).mp (conn s x)
  induction path with
  | refl => exact Or.inl rfl
  | tail _ edge ih => exact next ih edge

/-- Una arista puede contraerse conservando ambos extremos de la arista
marcada y con exactamente las dos caras que requiere la expansión. -/
theorem exists_contraction (T : TriangleFaces G) (links : T.ConnectedLinks) (sphere : T.Spherical)
    (conn : G.Preconnected) (big : 3 < Fintype.card V) {r t : V} (rt : G.Adj r t) :
    ∃ s w u v, Disjoint ({s,w} : Set V) {r,t} ∧ u≠v ∧ T.Face s w u ∧ T.Face w s v ∧
      ∀ x, G.Adj s x → G.Adj w x → x=u ∨ x=v := by
  classical
  obtain ⟨s,f,_⟩ := T.incident rt
  have ds := T.distinct f
  have sr := T.side (T.cycle (T.cycle f))
  obtain ⟨n,hn,l,neighbors,rim⟩ := T.link_cycle links sr
  letI := hn
  obtain ⟨i,fi,_⟩ := T.incident sr
  obtain ⟨j,fj,_⟩ := T.incident sr.symm
  have diff : i≠j := fun eq => no_double T links conn big fi (eq ▸ fj)
  have size : 3 ≤ n := by
    obtain ⟨a,ha⟩ := (neighbors _).mp sr
    obtain ⟨b,hb⟩ := (neighbors _).mp (T.side (T.cycle (T.cycle fi))).symm
    obtain ⟨c,hc⟩ := (neighbors _).mp (T.side (T.cycle fj))
    have ab : a≠b := fun eq => (T.distinct fi).2.1 (ha.symm.trans ((congrArg l eq).trans hb))
    have bc : b≠c := fun eq => diff (hb.symm.trans ((congrArg l eq).trans hc))
    have ac : a≠c := fun eq => (T.distinct fj).2.2.symm (ha.symm.trans ((congrArg l eq).trans hc))
    have bound := Finset.card_le_univ ({a,b,c} : Finset (ZMod n))
    simpa [ab,bc,ac,ZMod.card] using bound
  obtain ⟨w,a,b,avoid,sw,ab,common⟩ := exists_contractible_off_edge_of_nonalternating
    rt ds.2.2 ds.2.1.symm l size neighbors (fun k => T.side (T.cycle (rim k)))
    (nonalternating_link T links sphere s l rim)
  obtain ⟨u,fu,_⟩ := T.incident sw
  obtain ⟨v,fv,_⟩ := T.incident sw.symm
  have uv : u≠v := fun eq => no_double T links conn big fu (eq ▸ fv)
  have which {x} (sx : G.Adj s x) (wx : G.Adj w x) : x=a ∨ x=b := by
    have mem : x ∈ G.commonNeighbors s w := ⟨sx,wx⟩
    simpa only [common,mem_insert_iff,mem_singleton_iff] using mem
  have hu := which (T.side (T.cycle (T.cycle fu))).symm (T.side (T.cycle fu))
  have hv := which (T.side (T.cycle fv)) (T.side (T.cycle (T.cycle fv))).symm
  refine ⟨s,w,u,v,avoid,uv,fu,fv,fun x sx wx => ?_⟩
  rcases which sx wx with h|h <;> rcases hu with h'|h' <;> rcases hv with h''|h'' <;>
    first | exact Or.inl (h.trans h'.symm) | exact Or.inr (h.trans h''.symm) | exact False.elim (uv (h'.trans h''.symm))

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
