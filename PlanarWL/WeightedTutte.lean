import PlanarWL.TutteCurrentSeparation

/-! Teorema del dibujo baricéntrico 3-conexo con pesos dirigidos positivos
(Gortler, Gotsman y Thurston, teorema 4.1, con borde estrictamente convexo).
Dos posiciones coincidentes producirían una carga de momento cero soportada
en los extremos de dos aristas. La separación de corrientes lo impide. -/
namespace PlanarWL.Tutte
open PolygonSeparation (Plane)
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {J : SimpleGraph X}

private structure EdgePoint (J : SimpleGraph X) where
  a : X
  b : X
  side : a=b ∨ J.Adj a b
  s : ℝ
  t : ℝ
  hs : 0<s
  ht : 0<t
  total : s+t=1

namespace EdgePoint
private def atVertex (x : X) : EdgePoint J :=
  ⟨x,x,Or.inl rfl,1/2,1/2,by norm_num,by norm_num,by norm_num⟩

private def value (e : EdgePoint J) (p : X → Plane) := e.s • p e.a + e.t • p e.b

omit [Fintype X] in
private theorem atVertex_value (x : X) (p : X → Plane) : (atVertex (J:=J) x).value p=p x := by
  simp only [value,atVertex,←add_smul]; norm_num

private def load (e : EdgePoint J) (x : X) : ℝ := (if e.a=x then e.s else 0)+(if e.b=x then e.t else 0)
private theorem mass (e : EdgePoint J) : ∑ x, e.load x=1 := by simp [load,Finset.sum_add_distrib,e.total]
private theorem moment (e : EdgePoint J) (p : X → Plane) : ∑ x, e.load x • p x=e.value p := by
  simp [load,value,add_smul,Finset.sum_add_distrib,ite_smul]
omit [Fintype X] in
private theorem nonneg (e : EdgePoint J) (x : X) : 0≤e.load x :=
  add_nonneg (by split <;> first | exact e.hs.le | exact le_rfl) (by split <;> first | exact e.ht.le | exact le_rfl)

omit [Fintype X] in
private theorem positive (e : EdgePoint J) (x : X) : 0<e.load x ↔ x=e.a ∨ x=e.b := by
  by_cases a : e.a=x <;> by_cases b : e.b=x <;> simp [load,a,b,eq_comm (a:=x),e.hs,e.ht,add_pos e.hs e.ht]

private theorem separation_draws (p : X → Plane)
    (sep : ∀ s : X → ℝ, ∑ x, s x=0 → (∃ x, s x≠0) → SupportedOnEdge J {x | 0<s x} →
      SupportedOnEdge J {x | s x<0} → ∑ x, s x • p x ≠ 0) : Drawing J p := by
  have ends (e d : EdgePoint J) (eq : e.value p=d.value p) (x : X) :
      (x=e.a ∨ x=e.b) ↔ (x=d.a ∨ x=d.b) := by
    let s (v) := e.load v - d.load v
    have mp (v) (pos : 0<s v) := (e.positive v).mp (lt_of_le_of_lt (d.nonneg v) (sub_pos.mp pos))
    have mm (v) (neg : s v<0) := (d.positive v).mp (lt_of_le_of_lt (e.nonneg v) (sub_neg.mp neg))
    have same : e.load x=d.load x := by
      by_contra ne
      apply sep s (by simp [s,Finset.sum_sub_distrib,mass]) ⟨x,sub_ne_zero.mpr ne⟩
        ⟨e.a,e.b,e.side,mp⟩ ⟨d.a,d.b,d.side,mm⟩
      simp only [s,sub_smul,Finset.sum_sub_distrib,moment,eq,sub_self]
    rw [←e.positive,←d.positive,same]
  refine ⟨?_,?_,?_⟩
  · intro x y eq
    have h := ends (atVertex x) (atVertex y) (by simpa only [atVertex_value] using eq) x
    exact (h.mp (Or.inl rfl)).elim id id
  · rintro a b x ab xa xb ⟨s,t,hs,ht,m,place⟩
    let e : EdgePoint J := ⟨a,b,Or.inr ab,s,t,hs,ht,m⟩
    have h : (atVertex (J:=J) x).value p=e.value p := (atVertex_value x p).trans place.symm
    exact ((ends _ _ h x).mp (Or.inl rfl)).elim xa xb
  · intro a b u v ab uv different reversed
    apply Set.disjoint_left.mpr
    rintro z ⟨s,t,hs,ht,m,place⟩ ⟨α,β,hα,hβ,k,place'⟩
    let e : EdgePoint J := ⟨a,b,Or.inr ab,s,t,hs,ht,m⟩
    let d : EdgePoint J := ⟨u,v,Or.inr uv,α,β,hα,hβ,k⟩
    have h := ends e d (place.trans place'.symm)
    have ha : a=u ∨ a=v := (h a).mp (Or.inl rfl)
    have hb : b=u ∨ b=v := (h b).mp (Or.inr rfl)
    rcases ha with one|one <;> rcases hb with two|two
    · exact ab.ne (one.trans two.symm)
    · exact different ⟨one,two⟩
    · exact reversed ⟨one,two⟩
    · exact ab.ne (one.trans two.symm)

end EdgePoint

/-- El teorema ponderado de Tutte para cualquier grafo simple finito
3-conexo, con los clavos estrictamente convexos en el orden de la cara. -/
theorem threeConnectedWeightedTutte : ThreeConnectedWeightedTutte := by
  intro X _ n _ size J c rim outer three p _ strict mean
  have con : J.Preconnected := by
    intro x y
    have path := three.2 ∅ (by simp) ⟨x,by simp⟩ ⟨y,by simp⟩
    exact path.map (SimpleGraph.Embedding.induce _).toHom
  have internal : InternallyThreeConnected J c := ⟨by have := three.1; omega,
    fun D small => Or.inl (three.2 D small)⟩
  have collared := collar_three_connected_of_internal size J c rim internal
  obtain ⟨g,_,draw,_,_,_⟩ := outerCycle_of_collar size J c rim outer con
  obtain ⟨q,polygon,⟨D⟩⟩ := exists_diskNetwork size rim con p strict mean
  exact EdgePoint.separation_draws p (D.nonzero_moment size polygon collared ⟨g,draw⟩)

/-- Resultado 9 del artículo para el disco internamente 3-conexo. -/
theorem convexBarycentricEmbedding : ConvexBarycentricEmbedding :=
  convexBarycentricEmbedding_of_threeConnected threeConnectedWeightedTutte

end
end PlanarWL.Tutte
