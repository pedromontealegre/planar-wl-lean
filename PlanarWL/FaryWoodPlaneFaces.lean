import PlanarWL.FaryWoodFrame

/-! Reconocimiento local de las caras del dibujo maximal. En cada lado
dirigido que tiene algún radio a su izquierda se obtiene exactamente un
triángulo de área positiva sin vértices en su interior. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

def EmptyFace (G : SimpleGraph V) (p : V → Plane) (s a b : V) : Prop :=
  G.Adj s a ∧ G.Adj a b ∧ G.Adj b s ∧ 0<orient (p s) (p a) (p b) ∧ ∀ i, ¬Inside (p s) (p a) (p b) (p i)

private theorem standard_inside (z : Plane) : Inside 0 (1,0) (0,1) z ↔ z∈standardTriangle := by
  change (_ ∧ _ ∧ _) ↔ 0<z.1 ∧ 0<z.2 ∧ z.1+z.2<1
  unfold orient; dsimp; constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem chart_side {s a b : Plane} (pos : 0<orient s a b) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e s=0 ∧ e a=(1,0) ∧ e b=(0,1) ∧
      (∀ x y z, 0<orient (e x) (e y) (e z) ↔ 0<orient x y z) ∧
      (∀ x, InOpenSector s a b x ↔ 0<(e x).1 ∧ 0<(e x).2) ∧
      ∀ x, Inside s a b x ↔ e x∈standardTriangle := by
  obtain ⟨e,es,ea,eb,sector⟩ := sector_chart pos.ne'
  have signs := chart_sign e pos (by rw [es,ea,eb]; norm_num [orient])
  refine ⟨e,es,ea,eb,signs,sector,fun x => ?_⟩
  rw [←standard_inside,←es,←ea,←eb]
  simp only [Inside,signs]

theorem empty_face_iff_sector [Finite V] (maximal : MaximalDrawing G p) (gp : GeneralPosition p)
    {s a b : V} (sa : G.Adj s a) (sb : G.Adj s b) (pos : 0<orient (p s) (p a) (p b)) :
    EmptyFace G p s a b ↔ ∀ i, G.Adj s i → ¬InOpenSector (p s) (p a) (p b) (p i) := by
  obtain ⟨e,es,ea,eb,_,sector,cell⟩ := chart_side pos
  let q := e ∘ p
  have max' : MaximalDrawing G q := by
    refine ⟨draw_affine maximal.1 e,fun H sub d => maximal.2 H sub ?_⟩
    simpa [q,Function.comp_def] using draw_affine d e.symm
  constructor
  · rintro ⟨_,ab,_,_,clear⟩ i si within
    obtain ⟨x,y⟩ := (sector _).mp within
    have ia : i≠a := by rintro rfl; rw [ea] at y; exact (lt_irrefl (0:ℝ)) y
    have ib : i≠b := by rintro rfl; rw [eb] at x; exact (lt_irrefl (0:ℝ)) x
    have miss := closed_edges_disjoint max'.1 si ab sa.ne sb.ne ia ib
    change Disjoint (segment ℝ (e (p s)) (e (p i))) (segment ℝ (e (p a)) (e (p b))) at miss
    rw [es,ea,eb] at miss
    exact clear i ((cell _).mpr (inside_of_radial x y miss))
  · intro gap
    obtain ⟨free,ab⟩ := convex_wedge max' (gp_affine gp e) sa sb es ea eb
      (fun i si h => gap i si ((sector _).mpr h))
    exact ⟨sa,ab,sb.symm,pos,fun i h => free i ((cell _).mp h)⟩

/-- Unicidad de la cara a la izquierda de un lado con al menos un vecino
en ese semiplano. El máximo de la pendiente en la carta elige el primer
radio en orden angular. -/
theorem incident_empty_face [Finite V] (maximal : MaximalDrawing G p) (gp : GeneralPosition p)
    {s a : V} (sa : G.Adj s a) (left : ∃ b, G.Adj s b ∧ 0<orient (p s) (p a) (p b)) :
    ∃! b, EmptyFace G p s a b := by
  classical
  obtain ⟨v,sv,pos⟩ := left
  obtain ⟨e,es,ea,_,signs,_,_⟩ := chart_side pos
  let q := e ∘ p
  have up (i : V) : 0<orient (p s) (p a) (p i) ↔ 0<(q i).2 := by
    rw [←signs,es,ea]; simp [orient,q]
  let K := {i | G.Adj s i ∧ 0<(q i).2}
  let slope (i : V) := (q i).1/(q i).2
  have order {i j} (ih : i∈K) (jh : j∈K) : InOpenSector (p s) (p a) (p j) (p i) ↔ slope j<slope i := by
    have pi := (up i).mpr ih.2
    have pj := (up j).mpr jh.2
    rw [inOpenSector_iff_turns pj.ne',mul_pos_iff_of_pos_right pj,mul_pos_iff_of_pos_right pj,and_iff_right pi,
      ←signs,es]
    change 0<orient 0 (q i) (q j) ↔ (q j).1/(q j).2 < (q i).1/(q i).2
    rw [div_lt_div_iff₀ jh.2 ih.2]; simp [orient]; constructor <;> intro h <;> linarith
  obtain ⟨b,hb,max⟩ := K.toFinite.exists_maximal_wrt slope K ⟨v,sv,(up v).mp pos⟩
  have turn {j i : V} (hj : j∈K) (inner : InOpenSector (p s) (p a) (p j) (p i)) : 0<(q i).2 :=
    (up i).mp ((mul_pos_iff_of_pos_right ((up j).mpr hj.2)).mp
      (((inOpenSector_iff_turns ((up j).mpr hj.2).ne').mp inner).1))
  have gap : ∀ i, G.Adj s i → ¬InOpenSector (p s) (p a) (p b) (p i) := by
    intro i si inner
    have hi : i∈K := ⟨si,turn hb inner⟩
    have greater := (order hi hb).mp inner
    exact greater.ne (max i hi greater.le)
  refine ⟨b,(empty_face_iff_sector maximal gp sa hb.1 ((up b).mpr hb.2)).mpr gap,?_⟩
  intro j face
  have hj : j∈K := ⟨face.2.2.1.symm,(up j).mp face.2.2.2.1⟩
  have gj := (empty_face_iff_sector maximal gp sa hj.1 ((up j).mpr hj.2)).mp face
  have equal : slope j=slope b := le_antisymm
    (le_of_not_gt (fun gt => gap j hj.1 ((order hj hb).mpr gt)))
    (le_of_not_gt (fun gt => gj b hb.1 ((order hb hj).mpr gt)))
  by_contra ne
  have notFlat := gp_affine gp e s j b hj.1.ne hb.1.ne ne
  change orient (e (p s)) (q j) (q b) ≠ 0 at notFlat
  rw [es] at notFlat
  have eq := (div_eq_div_iff hj.2.ne' hb.2.ne').mp equal
  apply notFlat; simp [orient]; linarith

end
end PlanarWL.Tutte.Fary.Wood
