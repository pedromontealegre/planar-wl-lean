import PlanarWL.FaryStraightening

/-! Geometría de la expansión de una arista en la prueba de Wood. La
orientación de ternas controla las incidencias en un vértice. Para las
aristas alejadas, la disyunción de dos segmentos cerrados es abierta en
las posiciones de sus cuatro extremos. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology
open PolygonSeparation (Plane)

noncomputable section

def orient (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def GeneralPosition {V : Type*} (p : V → Plane) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0

theorem orient_cycle (a b c : Plane) : orient a b c = orient b c a := by
  unfold orient; ring

theorem orient_swap (a b c : Plane) : orient b a c = -orient a b c := by
  unfold orient; ring

theorem orient_mix (a b c d : Plane) {s t : ℝ} (sum : s+t=1) :
    orient a b (s • c + t • d) = s*orient a b c + t*orient a b d := by
  rcases (show s=1-t by linarith) with rfl
  simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem flat_segment {a b z : Plane} (h : z ∈ segment ℝ a b) : orient a b z = 0 := by
  obtain ⟨s,t,_,_,sum,rfl⟩ := h
  rw [orient_mix _ _ _ _ sum,show orient a b a = 0 by simp [orient],show orient a b b = 0 by unfold orient; ring]; simp

private theorem fan_disjoint {a b c : Plane} (noncol : orient a b c ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a c) := by
  rw [disjoint_left]
  rintro z first ⟨s,t,_,ht,sum,rfl⟩
  have line := flat_segment (openSegment_subset_segment ℝ _ _ first)
  rw [orient_mix _ _ _ _ sum,show orient a b a = 0 by simp [orient],mul_zero,zero_add] at line
  exact noncol ((mul_eq_zero.mp line).resolve_left ht.ne')

/-- En posición general solo hay que comprobar los cruces de aristas
sin extremos comunes. -/
theorem drawing_of_separated {V : Type*} {G : SimpleGraph V} {p : V → Plane}
    (inject : Function.Injective p) (gp : GeneralPosition p)
    (sep : ∀ a b c d, G.Adj a b → G.Adj c d → a≠c → a≠d → b≠c → b≠d →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))) : Drawing G p := by
  refine ⟨inject,?_,?_⟩
  · intro a b c ab ca cb h
    exact gp a b c ab.ne ca.symm cb.symm (flat_segment (openSegment_subset_segment ℝ _ _ h))
  · intro a b c d e f diff rev
    by_cases ac : a=c
    · subst c
      exact fan_disjoint (gp _ _ _ e.ne f.ne (fun bd => diff ⟨rfl,bd⟩))
    by_cases ad : a=d
    · subst d
      rw [openSegment_symm ℝ (p c) (p a)]
      exact fan_disjoint (gp _ _ _ e.ne ac (fun bc => rev ⟨rfl,bc⟩))
    by_cases bc : b=c
    · subst c
      rw [openSegment_symm ℝ (p a) (p b)]
      exact fan_disjoint (gp _ _ _ e.ne.symm f.ne ad)
    by_cases bd : b=d
    · subst d
      rw [openSegment_symm ℝ (p a) (p b),openSegment_symm ℝ (p c) (p b)]
      exact fan_disjoint (gp _ _ _ e.ne.symm f.ne.symm ac)
    exact sep _ _ _ _ e f ac ad bc bd

/-- Dos aristas sin extremos comunes de un dibujo tienen disjuntos
incluso sus segmentos cerrados. -/
theorem closed_edges_disjoint {V : Type*} {G : SimpleGraph V} {p : V → Plane} (draw : Drawing G p)
    {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)) := by
  have off {i j k : V} (edge : G.Adj i j) (ik : i≠k) (jk : j≠k) : p k ∉ segment ℝ (p i) (p j) :=
    fun h => no_vertex_in_edge draw edge k (mem_openSegment_of_ne_left_right (draw.1.ne ik) (draw.1.ne jk) h)
  rw [disjoint_left]
  intro z h k
  have a' : p a ≠ z := fun eq => off cd ac.symm ad.symm (eq.symm ▸ k)
  have b' : p b ≠ z := fun eq => off cd bc.symm bd.symm (eq.symm ▸ k)
  have c' : p c ≠ z := fun eq => off ab ac bc (eq.symm ▸ h)
  have d' : p d ≠ z := fun eq => off ab ad bd (eq.symm ▸ h)
  exact disjoint_left.mp (draw.2.2 a b c d ab cd (fun h => ac h.1) (fun h => ad h.1))
    (mem_openSegment_of_ne_left_right a' b' h) (mem_openSegment_of_ne_left_right c' d' k)

/-- La condición de intersección proyecta un cerrado con fibra compacta
(el par de parámetros de los segmentos). -/
theorem eventually_disjoint {T : Type*} [TopologicalSpace T] {a b c d : T → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    {t₀ : T} (off : Disjoint (segment ℝ (a t₀) (b t₀)) (segment ℝ (c t₀) (d t₀))) :
    ∀ᶠ t in 𝓝 t₀, Disjoint (segment ℝ (a t) (b t)) (segment ℝ (c t) (d t)) := by
  let I := Icc (0:ℝ) 1
  let L (h k : T → Plane) (t : T) (s : I) := AffineMap.lineMap (h t) (k t) (s : ℝ)
  let K : Set (T × (I × I)) := {w | L a b w.1 w.2.1 = L c d w.1 w.2.2}
  have closed : IsClosed K := by
    apply isClosed_eq <;> dsimp [L] <;> simp only [AffineMap.lineMap_apply_module] <;> fun_prop
  let intersecting := Prod.fst '' K
  have ct : IsClosed intersecting := isClosedMap_fst_of_compactSpace _ closed
  have good (t : T) : t ∉ intersecting ↔ Disjoint (segment ℝ (a t) (b t)) (segment ℝ (c t) (d t)) := by
    rw [disjoint_left,segment_eq_image_lineMap,segment_eq_image_lineMap]
    constructor
    · rintro ht _ ⟨s,hs,rfl⟩ ⟨r,hr,eq⟩
      exact ht ⟨(t,⟨s,hs⟩,⟨r,hr⟩),eq.symm,rfl⟩
    · rintro disj ⟨⟨v,s,r⟩,hk,rfl⟩
      exact disj ⟨s,s.property,rfl⟩ ⟨r,r.property,(show L a b v s = L c d v r from hk).symm⟩
  filter_upwards [ct.isOpen_compl.mem_nhds ((good _).mpr off)] with t ht using (good t).mp ht

def leftPoint (t : ℝ) : Plane := (-t,0)
def rightPoint (t : ℝ) : Plane := (t,0)

/-- En la recta horizontal de ordenada `y`, la arista izquierda se
desplaza hacia la izquierda y la derecha hacia la derecha. La condición
compara las pendientes solo para rayos en el mismo semiplano. -/
theorem opposite_spokes {p q : Plane} {t : ℝ} (pos : 0<t) (py : p.2 ≠ 0) (qy : q.2 ≠ 0)
    (order : 0 < p.2*q.2 → p.1/|p.2| ≤ q.1/|q.2|) :
    Disjoint (openSegment ℝ (leftPoint t) p) (openSegment ℝ (rightPoint t) q) := by
  rw [disjoint_left]
  rintro z ⟨u,v,hu,hv,_,rfl⟩ ⟨a,b,ha,hb,_,eq⟩
  have ey := congrArg Prod.snd eq
  have ex := congrArg Prod.fst eq
  change a*0+b*q.2=u*0+v*p.2 at ey
  simp only [mul_zero,zero_add] at ey
  change a*t+b*q.1=u*(-t)+v*p.1 at ex
  have same : 0 < p.2*q.2 := by
    rcases lt_or_gt_of_ne py with hp|hp
    · have hq : q.2 < 0 := lt_of_not_ge (fun h => by linarith only [mul_nonneg hb.le h,ey,mul_neg_of_pos_of_neg hv hp])
      exact mul_pos_of_neg_of_neg hp hq
    · have hq : 0 < q.2 := lt_of_not_ge (fun h => by linarith only [mul_nonpos_of_nonneg_of_nonpos hb.le h,ey,mul_pos hv hp])
      exact mul_pos hp hq
  have mag : b*|q.2|=v*|p.2| := by simpa only [abs_mul,abs_of_pos hb,abs_of_pos hv] using congrArg abs ey
  have bound : v*p.1 ≤ b*q.1 := calc
    v*p.1 = (v*|p.2|)*(p.1/|p.2|) := by field_simp [abs_ne_zero.mpr py]; ring
    _ ≤ (v*|p.2|)*(q.1/|q.2|) := mul_le_mul_of_nonneg_left (order same) (mul_nonneg hv.le (abs_nonneg _))
    _ = b*q.1 := by rw [←mag]; field_simp [abs_ne_zero.mpr qy]; ring
  linarith only [ex,bound,mul_pos ha pos,mul_pos hu pos,mul_neg u t]

end
end PlanarWL.Tutte.Fary.Wood
