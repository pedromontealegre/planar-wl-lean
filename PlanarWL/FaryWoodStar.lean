import PlanarWL.FaryWoodCones
import PlanarWL.FaryWoodLink

/-! En el orden angular de las aristas incidentes, los pares unidos por
cuerdas no alternan. El ciclo de tres segmentos formado por dos radios
y una cuerda separa el tercer radio interior de las direcciones exteriores. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)

private abbrev A : Plane := (1,0)
private abbrev B : Plane := (0,1)
def standardTriangle : Set Plane := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}

theorem triangle_open : IsOpen standardTriangle :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem triangle_border :
    frontier standardTriangle ⊆ segment ℝ 0 (1,0) ∪ segment ℝ 0 (0,1) ∪ segment ℝ (1,0) (0,1) := by
  let K : Set Plane := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1}
  have closed : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have inside : standardTriangle ⊆ K := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  intro z hz
  obtain ⟨hx,hy,hs⟩ := closure_minimal inside closed hz.1
  have notIn : z ∉ standardTriangle := triangle_open.interior_eq ▸ hz.2
  by_cases x : z.1=0
  · refine Or.inl (Or.inr ⟨1-z.2,z.2,by linarith,hy,by ring,?_⟩)
    ext <;> simp [B,x]
  by_cases y : z.2=0
  · refine Or.inl (Or.inl ⟨1-z.1,z.1,by linarith,hx,by ring,?_⟩)
    ext <;> simp [A,y]
  have sum : z.1+z.2=1 := hs.antisymm (le_of_not_gt (fun lt => notIn ⟨hx.lt_of_ne' x,hy.lt_of_ne' y,lt⟩))
  exact Or.inr ⟨z.1,z.2,hx,hy,sum,by ext <;> simp⟩

/-- Un radio que entra en el sector abierto y evita el lado opuesto
termina dentro del triángulo. Se considera el segmento cerrado. -/
theorem inside_of_radial {x : Plane} (hx : 0 < x.1) (hy : 0 < x.2)
    (miss : Disjoint (segment ℝ 0 x) (segment ℝ (1,0) (0,1))) : x ∈ standardTriangle := by
  refine ⟨hx,hy,lt_of_not_ge (fun ge => ?_)⟩
  let k := (x.1+x.2)⁻¹
  have pos : 0 < k := inv_pos.mpr (add_pos hx hy)
  have small : k ≤ 1 := inv_le_one_of_one_le₀ ge
  have sum : k*x.1+k*x.2=1 := by rw [←mul_add]; exact inv_mul_cancel₀ (add_pos hx hy).ne'
  have spoke : k • x ∈ segment ℝ 0 x := ⟨1-k,k,by linarith,pos.le,by ring,by simp⟩
  exact disjoint_left.mp miss spoke ⟨k*x.1,k*x.2,mul_nonneg pos.le hx.le,mul_nonneg pos.le hy.le,
    sum,by ext <;> simp⟩

private theorem segment_stays {x y : Plane} (start : x ∈ standardTriangle)
    (miss : Disjoint (segment ℝ x y) (segment ℝ 0 A ∪ segment ℝ 0 B ∪ segment ℝ A B)) :
    y ∈ standardTriangle := by
  have all : segment ℝ x y ⊆ standardTriangle := by
    apply (convex_segment x y).isPreconnected.subset_of_closure_inter_subset triangle_open
      ⟨x,left_mem_segment ℝ _ _,start⟩
    rintro z ⟨cl,on⟩
    by_contra no
    exact disjoint_left.mp miss on (triangle_border ⟨cl,fun h => no (interior_subset h)⟩)
  exact all (right_mem_segment ℝ _ _)

variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

/-- Dos triángulos de un dibujo que solo comparten el centro no pueden
salir de él en orden alternado. -/
theorem triangles_do_not_alternate (draw : Drawing G p) (gp : GeneralPosition p)
    {s a b c d : V} (sa : G.Adj s a) (sb : G.Adj s b) (sc : G.Adj s c) (sd : G.Adj s d)
    (ac : G.Adj a c) (bd : G.Adj b d) (ab : a ≠ b) (ad : a ≠ d) (cb : c ≠ b) (cd : c ≠ d) :
    InOpenSector (p s) (p a) (p c) (p b) → InOpenSector (p s) (p a) (p c) (p d) := by
  obtain ⟨e,es,ea,ec,coord⟩ := sector_chart (gp _ _ _ sa.ne sc.ne ac.ne)
  let q := e ∘ p
  have ds := draw_affine draw e
  have os : q s = 0 := es
  have oa : q a = A := ea
  have oc : q c = B := ec
  have avoids {i j k l} (ij : G.Adj i j) (kl : G.Adj k l) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) :
      Disjoint (segment ℝ (q i) (q j)) (segment ℝ (q k) (q l)) :=
    closed_edges_disjoint ds ij kl ik il jk jl
  intro within
  obtain ⟨x,y⟩ := (coord _).1 within
  have first := avoids sb ac sa.ne sc.ne ab.symm cb.symm
  rw [os,oa,oc] at first
  have inside := inside_of_radial x y first
  have sideA := avoids bd sa sb.ne.symm ab.symm sd.ne.symm ad.symm
  have sideB := avoids bd sc sb.ne.symm cb.symm sd.ne.symm cd.symm
  have sideC := avoids bd ac ab.symm cb.symm ad.symm cd.symm
  rw [os,oa] at sideA
  rw [os,oc] at sideB
  rw [oa,oc] at sideC
  have other := segment_stays inside ((sideA.union_right sideB).union_right sideC)
  exact (coord _).2 ⟨other.1,other.2.1⟩

variable {n : ℕ} [NeZero n]

/-- Orden circular expresado sin elegir un sentido de giro. De las dos
direcciones intercaladas, exactamente una entra en el sector convexo
entre los dos rayos extremos. -/
def InCircularOrder (s : Plane) (p : ZMod n → Plane) : Prop :=
  ∀ a b c d : ZMod n, a.val < b.val → b.val < c.val → c.val < d.val →
    (InOpenSector s (p a) (p c) (p b) ↔ ¬ InOpenSector s (p a) (p c) (p d))

omit [NeZero n] in
theorem nonalternating_star (draw : Drawing G p) (gp : GeneralPosition p) {s : V}
    (link : ZMod n ↪ V) (rays : ∀ i, G.Adj s (link i))
    (order : InCircularOrder (p s) (p ∘ link)) : Nonalternating (G.comap link) := by
  intro a b c d ab bc cd ac bd
  have ne {i j : ZMod n} (h : i.val < j.val) : link i ≠ link j :=
    link.injective.ne (fun e => h.ne (congrArg ZMod.val e))
  have one := triangles_do_not_alternate draw gp (rays a) (rays b) (rays c) (rays d)
    ac bd (ne ab) (ne ((ab.trans bc).trans cd)) (ne bc).symm (ne cd)
  have two := triangles_do_not_alternate draw gp (rays a) (rays d) (rays c) (rays b)
    ac (show G.Adj (link d) (link b) from bd.symm) (ne ((ab.trans bc).trans cd)) (ne ab) (ne cd) (ne bc).symm
  have diff := order _ _ _ _ ab bc cd
  by_cases hb : InOpenSector (p s) (p (link a)) (p (link c)) (p (link b))
  · exact diff.mp hb (one hb)
  · exact hb (diff.mpr fun hd => hb (two hd))

/-- En una estrella triangulada existe un radio cuyos dos triángulos
incidentes contienen todos los vecinos comunes de sus extremos. -/
theorem exists_contractible_in_star (draw : Drawing G p) (gp : GeneralPosition p) {s : V}
    (link : ZMod n ↪ V) (size : 3 ≤ n) (neighbors : ∀ x, G.Adj s x ↔ x ∈ range link)
    (rim : ∀ i, G.Adj (link i) (link (i+1))) (order : InCircularOrder (p s) (p ∘ link)) :
    ∃ w a b, G.Adj s w ∧ a ≠ b ∧ G.commonNeighbors s w = {a,b} := by
  have nc := nonalternating_star draw gp link (fun i => (neighbors _).2 ⟨i,rfl⟩) order
  obtain ⟨i,_,_,ear⟩ := exists_inner_vertex_without_chord _ size nc
  exact ⟨_,_,_,common_neighbors_of_ear G s link size neighbors rim ear⟩

/-- Elección combinatoria del radio fuera de una arista marcada. -/
theorem exists_contractible_off_edge_of_nonalternating {s r t : V}
    (rt : G.Adj r t) (sr : s ≠ r) (st : s ≠ t)
    (link : ZMod n ↪ V) (size : 3 ≤ n) (neighbors : ∀ x, G.Adj s x ↔ x ∈ range link)
    (rim : ∀ i, G.Adj (link i) (link (i+1))) (nc : Nonalternating (G.comap link)) :
    ∃ w a b, Disjoint ({s,w} : Set V) {r,t} ∧ G.Adj s w ∧ a ≠ b ∧ G.commonNeighbors s w = {a,b} := by
  let H := G.comap link
  have choose (i j : ZMod n) (edge : H.Adj i j)
      (covered : ∀ k, link k = r ∨ link k = t → k = i ∨ k = j) :
      ∃ k, link k ≠ r ∧ link k ≠ t ∧ ∀ l, H.Adj k l → l=k+1 ∨ k=l+1 := by
    obtain ⟨k,ki,kj,ear⟩ := exists_ear_off_edge size nc edge
    exact ⟨k,fun h => (covered k (Or.inl h)).elim ki kj,
      fun h => (covered k (Or.inr h)).elim ki kj,ear⟩
  have pick : ∃ k, link k ≠ r ∧ link k ≠ t ∧ ∀ l, H.Adj k l → l=k+1 ∨ k=l+1 := by
    by_cases rmem : r ∈ range link
    · obtain ⟨i,rfl⟩ := rmem
      by_cases tmem : t ∈ range link
      · obtain ⟨j,rfl⟩ := tmem
        exact choose i j rt (fun _ h => h.imp (fun eq => link.injective eq) (fun eq => link.injective eq))
      · exact choose i (i+1) (rim i) (fun k h => Or.inl (link.injective
          (h.resolve_right (fun eq => tmem ⟨k,eq⟩))))
    · by_cases tmem : t ∈ range link
      · obtain ⟨j,rfl⟩ := tmem
        exact choose j (j+1) (rim j) (fun k h => Or.inl (link.injective
          (h.resolve_left (fun eq => rmem ⟨k,eq⟩))))
      · exact choose 0 1 (by simpa [H] using rim 0) (fun k h =>
          False.elim (h.elim (fun eq => rmem ⟨k,eq⟩) (fun eq => tmem ⟨k,eq⟩)))
  obtain ⟨i,ir,it,ear⟩ := pick
  refine ⟨link i,link (i-1),link (i+1),?_,common_neighbors_of_ear G s link size neighbors rim ear⟩
  rw [disjoint_left]; rintro x (rfl|rfl) (h|h)
  · exact sr h
  · exact st h
  · exact ir h
  · exact it h

/-- Al marcar una arista de la cara exterior se pueden proteger sus dos
extremos. En cualquier estrella de centro ajeno a ellos hay un radio
contraíble que evita ambos. -/
theorem exists_contractible_off_edge (draw : Drawing G p) (gp : GeneralPosition p) {s r t : V}
    (rt : G.Adj r t) (sr : s ≠ r) (st : s ≠ t)
    (link : ZMod n ↪ V) (size : 3 ≤ n) (neighbors : ∀ x, G.Adj s x ↔ x ∈ range link)
    (rim : ∀ i, G.Adj (link i) (link (i+1))) (order : InCircularOrder (p s) (p ∘ link)) :
    ∃ w a b, Disjoint ({s,w} : Set V) {r,t} ∧ G.Adj s w ∧ a ≠ b ∧ G.commonNeighbors s w = {a,b} := by
  exact exists_contractible_off_edge_of_nonalternating rt sr st link size neighbors rim
    (nonalternating_star draw gp link (fun i => (neighbors _).2 ⟨i,rfl⟩) order)

end PlanarWL.Tutte.Fary.Wood
