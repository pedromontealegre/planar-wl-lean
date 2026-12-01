import PlanarWL.OneColorIncidence
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! En el segundo caso del lema 14 cada arista pertenece a un triángulo
único. Cada vértice pertenece a dos. El grafo de intersección de esos
triángulos es cúbico y el grafo original es su grafo de líneas. -/

namespace PlanarWL.Article
open scoped Classical

variable {V : Type} [Fintype V] {J : SimpleGraph V}

structure UniqueTriangles (J : SimpleGraph V) where
  reg : ∀ x, J.degree x=4
  one : ∀ {x y}, J.Adj x y → Fintype.card (J.commonNeighbors x y)=1

namespace UniqueTriangles
variable (d : UniqueTriangles J)
include d

theorem unique_at {a b : V} (ab : J.Adj a b) : ∃! t : TriangleOf J, a ∈ t.val ∧ b ∈ t.val := by
  classical
  obtain ⟨z,all⟩ := Fintype.card_eq_one_iff.mp (d.one ab)
  let t : TriangleOf J := ⟨{a,b,z.val},SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,z.property⟩⟩
  refine ⟨t,⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩,?_⟩
  rintro u ⟨ha,hb⟩
  obtain ⟨x,⟨hx,xa,xb⟩,_⟩ := u.third_unique ha hb ab.ne
  let v : J.commonNeighbors a b := ⟨x,u.property.isClique ha hx xa.symm,u.property.isClique hb hx xb.symm⟩
  have eq : x=z.val := congrArg Subtype.val (all v)
  exact Subtype.ext ((u.eq_triple ha hb hx ab.ne xa.symm xb.symm).trans (eq ▸ rfl))

noncomputable def atEdge {a b : V} (ab : J.Adj a b) : TriangleOf J := (d.unique_at ab).exists.choose
theorem atEdge_spec {a b : V} (ab : J.Adj a b) : a ∈ (d.atEdge ab).val ∧ b ∈ (d.atEdge ab).val :=
  (d.unique_at ab).exists.choose_spec

theorem count_at (x : V) : Fintype.card {t : TriangleOf J // x ∈ t.val} = 2 := by
  classical
  let P := {t : TriangleOf J // x ∈ t.val}
  let Q (t : P) := {v : V // v ∈ t.val.val ∧ v ≠ x}
  let e : J.neighborSet x ≃ Σ t : P, Q t :=
    { toFun := fun y => ⟨⟨d.atEdge y.property,(d.atEdge_spec y.property).1⟩,
                         ⟨y.val,(d.atEdge_spec y.property).2,y.property.ne.symm⟩⟩
      invFun := fun z => ⟨z.2.val,z.1.val.property.isClique z.1.property z.2.property.1 z.2.property.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨t,ht⟩,⟨v,hv,ne⟩⟩
        have adj := t.property.isClique ht hv ne.symm
        have eq := (d.unique_at adj).unique (d.atEdge_spec adj) ⟨ht,hv⟩
        apply Sigma.ext
        · exact Subtype.ext eq
        · apply (Subtype.heq_iff_coe_eq (by
            intro z
            change (z ∈ (d.atEdge adj).val ∧ z ≠ x) ↔ (z ∈ t.val ∧ z ≠ x)
            rw [eq])).mpr
          rfl }
  have fiber (t : P) : Fintype.card (Q t) = 2 := by
    let eq : Q t ≃ ↥(t.val.val.erase x) := Equiv.subtypeEquivRight fun v =>
      and_comm.trans Finset.mem_erase.symm
    rw [Fintype.card_congr eq,Fintype.card_coe,Finset.card_erase_of_mem t.property,t.val.property.card_eq]
  have n := Fintype.card_congr e
  rw [J.card_neighborSet_eq_degree,d.reg,Fintype.card_sigma,Finset.sum_congr rfl (fun t _ => fiber t)] at n
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at n
  change Fintype.card P=2
  omega

theorem pair_at (x : V) : ∃ t u : TriangleOf J, t ≠ u ∧ ∀ q, x ∈ q.val ↔ q=t ∨ q=u := by
  classical
  let S := Finset.univ.filter (fun t : TriangleOf J => x ∈ t.val)
  have count : S.card=2 := by simpa only [S,Fintype.card_subtype] using d.count_at x
  obtain ⟨t,u,tu,eq⟩ := Finset.card_eq_two.mp count
  refine ⟨t,u,tu,fun q => ?_⟩
  have h : q ∈ S ↔ q ∈ ({t,u} : Finset _) := eq ▸ Iff.rfl
  simpa [S] using h

def rootGraph (J : SimpleGraph V) : SimpleGraph (TriangleOf J) where
  Adj t u := t ≠ u ∧ ∃ x, x ∈ t.val ∧ x ∈ u.val
  symm := by rintro t u ⟨ne,x,ht,hu⟩; exact ⟨ne.symm,x,hu,ht⟩
  loopless := fun _ h => h.1 rfl

noncomputable def first (x : V) := (d.pair_at x).choose
noncomputable def second (x : V) := (d.pair_at x).choose_spec.choose

theorem ends (x : V) : d.first x ≠ d.second x ∧ ∀ q, x ∈ q.val ↔ q=d.first x ∨ q=d.second x :=
  (d.pair_at x).choose_spec.choose_spec

noncomputable def line (x : V) : (rootGraph J).edgeSet :=
  ⟨s(d.first x,d.second x),⟨(d.ends x).1,x,((d.ends x).2 _).mpr (Or.inl rfl),((d.ends x).2 _).mpr (Or.inr rfl)⟩⟩

theorem incident (x : V) (q : TriangleOf J) : q ∈ (d.line x).val ↔ x ∈ q.val :=
  Sym2.mem_iff.trans ((d.ends x).2 q).symm

theorem shared_unique {t u : TriangleOf J} (ne : t ≠ u) {x y : V} (xt : x ∈ t.val) (xu : x ∈ u.val)
    (yt : y ∈ t.val) (yu : y ∈ u.val) : x=y := by
  by_contra xy
  exact ne ((d.unique_at (t.property.isClique xt yt xy)).unique ⟨xt,yt⟩ ⟨xu,yu⟩)

theorem line_bijective : Function.Bijective d.line := by
  constructor
  · intro x y eq
    have mem (t : TriangleOf J) (h : x ∈ t.val) : y ∈ t.val := (d.incident y t).mp (eq ▸ (d.incident x t).mpr h)
    have a := ((d.ends x).2 _).mpr (Or.inl rfl)
    have b := ((d.ends x).2 _).mpr (Or.inr rfl)
    exact d.shared_unique (d.ends x).1 a b (mem _ a) (mem _ b)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ t u =>
      obtain ⟨ne,x,xt,xu⟩ := (show (rootGraph J).Adj t u from he)
      refine ⟨x,Subtype.ext ?_⟩
      apply Sym2.ext
      intro q
      rw [d.incident,Sym2.mem_iff]
      rcases ((d.ends x).2 t).mp xt with ht|ht <;> rcases ((d.ends x).2 u).mp xu with hu|hu
      · exact (ne (ht.trans hu.symm)).elim
      · rw [ht,hu]; exact (d.ends x).2 q
      · rw [ht,hu,or_comm]; exact (d.ends x).2 q
      · exact (ne (ht.trans hu.symm)).elim

noncomputable def lineIso : J ≃g (rootGraph J).lineGraph where
  toEquiv := Equiv.ofBijective d.line d.line_bijective
  map_rel_iff' := by
    intro x y
    change (rootGraph J).lineGraph.Adj (d.line x) (d.line y) ↔ J.Adj x y
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨ne,t,hx,hy⟩
      exact t.property.isClique ((d.incident x t).mp hx) ((d.incident y t).mp hy) (fun eq => ne (congrArg _ eq))
    · intro h
      exact ⟨d.line_bijective.1.ne h.ne,d.atEdge h,(d.incident _ _).mpr (d.atEdge_spec h).1,
        (d.incident _ _).mpr (d.atEdge_spec h).2⟩

theorem root_degree (t : TriangleOf J) : (rootGraph J).degree t=3 := by
  let H := rootGraph J
  let e : ↥t.val ≃ {z : H.edgeSet // t ∈ z.val} := d.lineIso.toEquiv.subtypeEquiv fun x => (d.incident x t).symm
  let f : {z : H.edgeSet // t ∈ z.val} ≃ H.incidenceSet t :=
    ⟨fun z => ⟨z.val.val,H.edge_mem_incidenceSet_iff.mpr z.property⟩,
      fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (H.card_neighborSet_eq_degree t).symm.trans
    ((Fintype.card_congr ((e.trans f).trans (H.incidenceSetEquivNeighborSet t))).symm.trans
      ((Fintype.card_coe _).trans t.property.card_eq))

theorem root_triangleFree : NoTriangle (rootGraph J) := by
  classical
  intro t u v tu uv vt
  obtain ⟨x,xt,xu⟩ := tu.2
  obtain ⟨y,yu,yv⟩ := uv.2
  obtain ⟨z,zv,zt⟩ := vt.2
  have two {a : V} (ht : a ∈ t.val) (hu : a ∈ u.val) (hv : a ∈ v.val) : False := by
    rcases ((d.ends a).2 t).mp ht with h|h <;> rcases ((d.ends a).2 u).mp hu with k|k <;>
      rcases ((d.ends a).2 v).mp hv with l|l <;>
      first | exact tu.1 (h.trans k.symm) | exact uv.1 (k.trans l.symm) | exact vt.1 (l.trans h.symm)
  have xy : x ≠ y := fun eq => two xt xu (eq ▸ yv)
  have yz : y ≠ z := fun eq => two (eq ▸ zt) yu yv
  have zx : z ≠ x := fun eq => two zt (eq ▸ xu) zv
  let T : TriangleOf J := ⟨{x,y,z},SimpleGraph.is3Clique_triple_iff.mpr
    ⟨u.property.isClique xu yu xy,t.property.isClique xt zt zx.symm,v.property.isClique yv zv yz⟩⟩
  have mem : x ∈ T.val ∧ y ∈ T.val ∧ z ∈ T.val := by simp [T]
  have U := (d.unique_at (u.property.isClique xu yu xy)).unique (And.intro mem.1 mem.2.1) ⟨xu,yu⟩
  have W := (d.unique_at (v.property.isClique yv zv yz)).unique (And.intro mem.2.1 mem.2.2) ⟨yv,zv⟩
  exact uv.1 (U.symm.trans W)

end UniqueTriangles
end PlanarWL.Article
