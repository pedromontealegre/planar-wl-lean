import PlanarWL.Planarity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace PlanarWL

/-- Un conjunto de contracción conexo por vértice, disjunto de los demás,
y una arista entre los conjuntos para cada arista del menor. -/
structure MinorModel {I V : Type*} (A : SimpleGraph I) (K : SimpleGraph V) where
  branch : I → Set V
  connected : ∀ i, (K.induce (branch i)).Connected
  disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  edge : ∀ i j, A.Adj i j → ∃ x ∈ branch i, ∃ y ∈ branch j, K.Adj x y

/-- El subgrafo inducido usa una rama unitaria por cada vértice que se conserva. -/
def MinorModel.induce {V : Type*} (K : SimpleGraph V) (S : Set V) : MinorModel (K.induce S) K where
  branch x := {x.val}
  connected x := by
    let root : ({x.val} : Set V) := ⟨x.val,rfl⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root,fun y => ?_⟩
    have eq : y = root := Subtype.ext (Set.mem_singleton_iff.mp y.property)
    rw [eq]
  disjoint x y ne := Set.disjoint_singleton_right.mpr (fun h =>
    ne (Subtype.ext (Set.mem_singleton_iff.mp h).symm))
  edge x y adj := ⟨x.val,rfl,y.val,rfl,adj⟩

/-- Cierre de una clase de grafos finitos bajo modelos de menor. -/
def MinorClosed (P : {I : Type} → SimpleGraph I → Prop) : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : SimpleGraph I) (K : SimpleGraph V),
    P K → MinorModel A K → P A

/-- Cierre por menores de la planaridad expresada mediante dibujos rectilíneos. -/
def PlanarMinorClosure : Prop := MinorClosed (@Planar)

end PlanarWL
