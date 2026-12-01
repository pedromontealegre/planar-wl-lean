import PlanarWL.FaryWoodFace

/-! Una arista de apoyo permite identificar la región exterior tras
expandir cualquier centro distinto de sus dos extremos. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter Metric
open scoped Topology
open PolygonSeparation (Plane)

/-- Coordenadas de una arista exterior orientada de forma que el resto
de los vértices quede en el semiplano superior abierto. -/
structure SupportingEdge {V : Type*} (p : V → Plane) (a b : V) : Prop where
  first : p a = (0,0)
  last : p b = (1,0)
  above : ∀ i, i ≠ a → i ≠ b → 0 < (p i).2

/-- El semiplano inferior está en una única componente no acotada cuyo
borde contiene el segmento de apoyo completo. -/
theorem SupportingEdge.exterior {V : Type*} {G : SimpleGraph V} {p : V → Plane} {a b : V}
    (h : SupportingEdge p a b) (edge : G.Adj a b) :
    let z : Plane := (0,-1)
    let R := connectedComponentIn (drawingTrace G p)ᶜ z
    z ∉ drawingTrace G p ∧ ¬ Bornology.IsBounded R ∧ segment ℝ (p a) (p b) ⊆ frontier R := by
  let H : Set Plane := {x | x.2 < 0}
  let z : Plane := (0,-1)
  let R := connectedComponentIn (drawingTrace G p)ᶜ z
  have below : z ∈ H := by change (-1:ℝ) < 0; norm_num
  have heights (i : V) : 0 ≤ (p i).2 := by
    by_cases ia : i=a
    · rw [ia,h.first]
    by_cases ib : i=b
    · rw [ib,h.last]
    exact (h.above i ia ib).le
  have off : H ⊆ (drawingTrace G p)ᶜ := by
    rintro w low (⟨i,rfl⟩|⟨i,j,_,l,r,hl,hr,_,rfl⟩)
    · exact (not_lt_of_ge (heights i)) low
    · exact (not_lt_of_ge (add_nonneg (mul_nonneg hl (heights i)) (mul_nonneg hr (heights j)))) low
  have convex : Convex ℝ H := convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  have inside : H ⊆ R := convex.isPreconnected.subset_connectedComponentIn below off
  refine ⟨off below,?_,?_⟩
  · intro bound
    obtain ⟨r,ball⟩ := (isBounded_iff_subset_closedBall (0:Plane)).mp (bound.subset inside)
    have within := ball (show (max r 0+1,(-1:ℝ)) ∈ H from by change (-1:ℝ)<0; norm_num)
    change max (dist (max r 0+1) 0) (dist (-1:ℝ) 0) ≤ r at within
    have coord := (max_le_iff.mp within).1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith [le_max_right r 0])] at coord
    linarith [le_max_left r 0]
  · intro w hw
    have on : w ∈ drawingTrace G p := Or.inr ⟨a,b,edge,hw⟩
    have zero : w.2=0 := by
      obtain ⟨l,r,_,_,_,rfl⟩ := hw
      simp [h.first,h.last]
    have cl : w ∈ closure H := by
      have prod : H = (univ : Set ℝ) ×ˢ Iio (0:ℝ) := by ext x; simp [H]
      rw [prod,closure_prod_eq,closure_univ,closure_Iio]
      exact ⟨mem_univ _,zero.le⟩
    exact ⟨closure_mono inside cl,fun hi => connectedComponentIn_subset _ _ (interior_subset hi) on⟩

/-- El centro puede ser cualquiera fuera de la arista marcada, incluso otro
vértice del ciclo exterior. La expansión mantiene sus coordenadas de apoyo. -/
theorem expand_with_support [Finite X] {G : SimpleGraph (X ⊕ Bool)} (p : Option X → Plane)
    (old : Drawing (contractGraph G) p) (gp : GeneralPosition p) {u v a b : X} (uv : u ≠ v)
    (order : RotationBlocks G p u v) (support : SupportingEdge p (some a) (some b))
    {U : Set Plane} (near : U ∈ 𝓝 (p none)) :
    ∃ q : X ⊕ Bool → Plane, Drawing G q ∧ GeneralPosition q ∧ (∀ i, q (.inl i)=p (some i)) ∧
      q (.inr false) ∈ U ∧ q (.inr true) ∈ U ∧ ExpandedRotation G p q u v ∧
      SupportingEdge q (.inl a) (.inl b) := by
  have upper : {x : Plane | 0 < x.2} ∈ 𝓝 (p none) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (support.above none (by simp) (by simp))
  obtain ⟨q,draw,gen,fixed,l,r,rotation⟩ := expand_embedding G p old gp uv order (inter_mem near upper)
  refine ⟨q,draw,gen,fixed,l.1,r.1,rotation,(fixed a).trans support.first,(fixed b).trans support.last,?_⟩
  rintro (i|(_|_)) ia ib
  · rw [fixed]
    exact support.above _ (fun h => ia (congrArg Sum.inl (Option.some.inj h)))
      (fun h => ib (congrArg Sum.inl (Option.some.inj h)))
  · exact l.2
  · exact r.2

end PlanarWL.Tutte.Fary.Wood
