import PlanarWL.FaryWoodDisk

/-! Una triangulación esférica ya dada admite cualquiera de sus caras
como exterior. Las caras restantes dan la cadena del disco. Contar cada
cara en sus tres rotaciones produce tres veces el borde del triángulo. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set
noncomputable section
open scoped Classical
variable {W : Type*} [Fintype W] {H : SimpleGraph W}

omit [Fintype W] in
private theorem neighbor_of_root (conn : H.Preconnected) {r s : W} (rs : H.Adj r s) (x : W) :
    ∃ y, H.Adj x y := by
  by_cases xr : x=r
  · exact ⟨s,xr ▸ rs⟩
  obtain ⟨walk⟩ := conn x r
  cases walk with
  | nil => exact False.elim (xr rfl)
  | cons e _ => exact ⟨_,e⟩

/-- El borde de una cara triangular concreta es la frontera completa de
la región no acotada de un dibujo por segmentos del grafo. -/
theorem outerCycle_of_triangle (T : TriangleFaces H) (links : T.ConnectedLinks) (sphere : T.Spherical)
    (conn : H.Preconnected) (c : ZMod 3 ↪ W) (outer : T.Face (c 1) (c 0) (c 2)) : OuterCycle H c := by
  classical
  let r := c 0
  let s := c 1
  let k := c 2
  let o : Triple W := (s,r,k)
  have root := (T.side outer).symm
  have rim (i : ZMod 3) : H.Adj (c i) (c (i+1)) := by
    fin_cases i
    · exact root
    · exact (T.side (T.cycle (T.cycle outer))).symm
    · exact (T.side (T.cycle outer)).symm
  let tiles := Finset.univ.filter (fun t : Triple W => onMap T t ∧ ¬cycled o t)
  obtain ⟨p,_,_,marked,_⟩ := T.exists_drawing links sphere conn root
  have cover {i j : W} (ij : H.Adj i j) : ∃ t∈tiles, corner t i ∧ corner t j := by
    obtain ⟨a,b,l,ends,f,pos⟩ := positive_side T root marked ij
    let t : Triple W := (a,b,l)
    have inner : ¬OuterDart r s a b l := fun h => not_lt_of_gt pos ((marked _ _ _ f).1 h)
    have mem : t ∈ tiles := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,mt (outer_orbit T outer (t:=t) f).mpr inner⟩
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t,mem,Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨t,mem,Or.inr (Or.inl rfl),Or.inl rfl⟩
  apply T.outerCycle_of_disk links sphere conn root (inc:=Function.Embedding.refl W) (by decide) rim
  refine ⟨tiles,fun _ h => (Finset.mem_filter.mp h).2.1,fun _ h =>
    mt (outer_orbit T outer (Finset.mem_filter.mp h).2.1).mp (Finset.mem_filter.mp h).2.2,?_,
    fun _ _ adj => cover adj,3,by decide,?_⟩
  · intro i
    obtain ⟨j,e⟩ := neighbor_of_root conn root i
    obtain ⟨t,h,g,_⟩ := cover e
    exact ⟨t,h,g⟩
  intro x y
  let w (i j : W) := sideCoeff i j x y
  have swap (i j : W) : w i j = -w j i := by unfold w sideCoeff; ring
  let g (t : Triple W) := if onMap T t then perimeter w t else 0
  have all : ∑ t, g t=0 := T.sum_face_perimeters w swap
  have split (t : Triple W) : g t = (if t∈tiles then perimeter w t else 0)+indicator o t * perimeter w o := by
    by_cases ov : cycled o t
    · have f : onMap T t := by
        rcases ov with h|h|h <;> subst t <;> first | exact outer | exact T.cycle outer | exact T.cycle (T.cycle outer)
      have same : perimeter w t=perimeter w o := by
        rcases ov with h|h|h <;> subst t <;> dsimp [perimeter,rot,o] <;> ring
      simp [g,tiles,indicator,ov,f,same]
    · simp [g,tiles,indicator,ov]
  have ds := T.distinct outer
  have cnt : ∑ t, indicator o t=3 := sum_indicator ds.1 ds.2.1 ds.2.2
  rw [Finset.sum_congr rfl (fun t _ => split t),Finset.sum_add_distrib,←Finset.sum_mul,cnt] at all
  simp only [←Finset.sum_filter] at all
  have filter : Finset.univ.filter (fun t => t∈tiles)=tiles := by ext; simp
  rw [filter] at all
  have sumR : (∑ i : ZMod 3, w (c i) (c (i+1))) = w r s + w s k + w k r := by
    change (∑ i : Fin 3, w (c (show ZMod 3 from i)) (c ((show ZMod 3 from i)+1)))=_
    rw [Fin.sum_univ_three]; rfl
  change ∑ t ∈ tiles, perimeter w t = 3 * ∑ i, w (c i) (c (i+1))
  rw [sumR]
  change (∑ t ∈ tiles, perimeter w t)+3*(w s r+w r k+w k s)=0 at all
  linarith only [all,swap r s,swap s k,swap k r]

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
