import PlanarWL.FaryWoodGeometry

/-! Expansión geométrica de una arista en la inducción de Wood. Los dos
vértices contraídos se representan por los dos valores de `Bool`. Las
coordenadas se toman con el vértice contraído en el origen y el eje de
separación horizontal. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set Filter
open scoped Topology Classical
open PolygonSeparation (Plane)
noncomputable section

variable {X : Type*}

def collapse : X ⊕ Bool → Option X
  | .inl x => some x
  | .inr _ => none

/-- Grafo simple obtenido al identificar el par de vértices. -/
def contractGraph (G : SimpleGraph (X ⊕ Bool)) : SimpleGraph (Option X) where
  Adj a b := a ≠ b ∧ ∃ i j, G.Adj i j ∧ collapse i=a ∧ collapse j=b
  symm _ _ := fun ⟨ne,i,j,edge,hi,hj⟩ => ⟨ne.symm,j,i,edge.symm,hj,hi⟩
  loopless _ := fun h => h.1 rfl

def oldPosition (p : X → Plane) : Option X → Plane
  | some x => p x
  | none => 0

def splitPosition (p : X → Plane) (t : ℝ) : X ⊕ Bool → Plane
  | .inl x => p x
  | .inr false => leftPoint t
  | .inr true => rightPoint t

theorem continuous_split (p : X → Plane) (i : X ⊕ Bool) :
    Continuous (fun t => splitPosition p t i) := by
  rcases i with u|(_|_) <;> dsimp [splitPosition,leftPoint,rightPoint] <;> fun_prop

theorem at_zero (p : X → Plane) (i : X ⊕ Bool) : splitPosition p 0 i = oldPosition p (collapse i) := by
  rcases i with u|(_|_) <;> simp [splitPosition,oldPosition,collapse,leftPoint,rightPoint]

/-- Cada terna de imágenes distintas conserva el signo de su área orientada.
En particular, esta condición controla la rotación de los rayos que ya eran
distintos antes de deshacer la contracción. -/
def PreservesTurns (p : Option X → Plane) (q : X ⊕ Bool → Plane) : Prop :=
  ∀ i j k, collapse i ≠ collapse j → collapse i ≠ collapse k → collapse j ≠ collapse k →
    0 < orient (p (collapse i)) (p (collapse j)) (p (collapse k)) * orient (q i) (q j) (q k)

theorem eventually_preservesTurns [Finite X] {p : Option X → Plane} (gp : GeneralPosition p)
    (q : ℝ → X ⊕ Bool → Plane) (cont : ∀ i, Continuous (fun t => q t i))
    (start : ∀ i, q 0 i = p (collapse i)) : ∀ᶠ t in 𝓝[>] (0:ℝ), PreservesTurns p (q t) := by
  have each (i j k : X ⊕ Bool) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      collapse i ≠ collapse j → collapse i ≠ collapse k → collapse j ≠ collapse k →
      0 < orient (p (collapse i)) (p (collapse j)) (p (collapse k)) * orient (q t i) (q t j) (q t k) := by
    let a := orient (p (collapse i)) (p (collapse j)) (p (collapse k))
    by_cases distinct : collapse i ≠ collapse j ∧ collapse i ≠ collapse k ∧ collapse j ≠ collapse k
    · have hi := cont i
      have hj := cont j
      have hk := cont k
      have con : Continuous (fun t => a * orient (q t i) (q t j) (q t k)) := by unfold orient; fun_prop
      have positive : 0 < a * orient (q 0 i) (q 0 j) (q 0 k) := by
        rw [start,start,start]
        exact mul_self_pos.mpr (gp _ _ _ distinct.1 distinct.2.1 distinct.2.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((con.tendsto 0) (Ioi_mem_nhds positive))]
        with t ht _ _ _ using ht
    · exact Eventually.of_forall (fun _ ij ik jk => False.elim (distinct ⟨ij,ik,jk⟩))
  exact eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr (each i j)))

private theorem ordinary {z : X ⊕ Bool} (l : z ≠ .inr false) (r : z ≠ .inr true) :
    ∃ u : X, z = .inl u := by
  rcases z with u|(_|_)
  · exact ⟨_,rfl⟩
  · exact False.elim (l rfl)
  · exact False.elim (r rfl)

private theorem only_centers {i j : X ⊕ Bool} (ne : i ≠ j) (eq : collapse i=collapse j) :
    (i=.inr false ∧ j=.inr true) ∨ (i=.inr true ∧ j=.inr false) := by
  rcases i with a|(_|_) <;> rcases j with b|(_|_) <;> simp_all [collapse]

private theorem split_injective [Finite X] {p : X → Plane} (old : Function.Injective (oldPosition p)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (splitPosition p t) := by
  have each (i j : X ⊕ Bool) : ∀ᶠ t in 𝓝[>] (0:ℝ), i ≠ j → splitPosition p t i ≠ splitPosition p t j := by
    by_cases ij : i=j
    · simp [ij]
    by_cases same : collapse i=collapse j
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      have h : leftPoint t ≠ rightPoint t := fun eq => by
        have ex : -t=t := congrArg Prod.fst eq
        linarith [show 0<t from ht]
      rcases only_centers ij same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact h.symm
    · have start : splitPosition p 0 i ≠ splitPosition p 0 j := by simpa only [at_zero] using old.ne same
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun (continuous_split p i)
        (continuous_split p j)).mem_nhds start)] with t ht _ using ht
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (each i))] with t separate
  exact fun i j eq => Classical.not_not.mp (fun ne => separate i j ne eq)

private theorem split_generalPosition [Finite X] {p : X → Plane} (old : GeneralPosition (oldPosition p))
    (offAxis : ∀ u, (p u).2 ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), GeneralPosition (splitPosition p t) := by
  have stable (i j k : X ⊕ Bool) (h : orient (splitPosition p 0 i) (splitPosition p 0 j) (splitPosition p 0 k) ≠ 0) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), orient (splitPosition p t i) (splitPosition p t j) (splitPosition p t k) ≠ 0 := by
    have cont : Continuous (fun t => orient (splitPosition p t i) (splitPosition p t j) (splitPosition p t k)) := by
      have hi := continuous_split p i
      have hj := continuous_split p j
      have hk := continuous_split p k
      unfold orient; fun_prop
    exact (cont.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
  have opposite {i j k : X ⊕ Bool} (ij : i≠j) (ik : i≠k) (jk : j≠k) (same : collapse i=collapse j)
      {t : ℝ} (pos : 0<t) : orient (splitPosition p t i) (splitPosition p t j) (splitPosition p t k) ≠ 0 := by
    have determinant (w : X) : orient (leftPoint t) (rightPoint t) (p w) ≠ 0 := by
      have e : orient (leftPoint t) (rightPoint t) (p w) = (t+t)*(p w).2 := by
        dsimp [orient,leftPoint,rightPoint]; ring
      rw [e]; exact mul_ne_zero (add_pos pos pos).ne' (offAxis w)
    rcases only_centers ij same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨w,rfl⟩ := ordinary ik.symm jk.symm
      exact determinant w
    · obtain ⟨w,rfl⟩ := ordinary jk.symm ik.symm
      rw [orient_swap]; exact neg_ne_zero.mpr (determinant w)
  have each (i j k : X ⊕ Bool) : ∀ᶠ t in 𝓝[>] (0:ℝ), i≠j → i≠k → j≠k →
      orient (splitPosition p t i) (splitPosition p t j) (splitPosition p t k) ≠ 0 := by
    by_cases distinct : collapse i≠collapse j ∧ collapse i≠collapse k ∧ collapse j≠collapse k
    · have initial := old _ _ _ distinct.1 distinct.2.1 distinct.2.2
      filter_upwards [stable i j k (by simpa only [at_zero] using initial)] with t ht _ _ _ using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht ij ik jk
      by_cases a : collapse i=collapse j
      · exact opposite ij ik jk a ht
      by_cases b : collapse j=collapse k
      · rw [orient_cycle]; exact opposite jk ij.symm ik.symm b ht
      have c : collapse k=collapse i := Classical.not_not.mp (fun no => distinct ⟨a,Ne.symm no,b⟩)
      rw [←orient_cycle (splitPosition p t k)]
      exact opposite ik.symm jk.symm ij c ht
  exact eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_all.mpr (each i j)))

/-- En los dos semiplanos horizontales las aristas de la estrella están
en los dos bloques determinados por los vecinos comunes. Las pendientes
se leen respecto del valor absoluto de la ordenada. -/
def OrderedBlocks (G : SimpleGraph (X ⊕ Bool)) (p : X → Plane) : Prop :=
  ∀ u v : X, G.Adj (.inr false) (.inl u) → G.Adj (.inr true) (.inl v) →
    0 < (p u).2*(p v).2 → (p u).1/|(p u).2| ≤ (p v).1/|(p v).2|

private theorem weak_disjoint {V : Type*} {G : SimpleGraph V} {q : V → Plane} (draw : Drawing G q)
    {a b c d : V} (ab : a=b ∨ G.Adj a b) (cd : c=d ∨ G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Disjoint (segment ℝ (q a) (q b)) (segment ℝ (q c) (q d)) := by
  have vertex {i j k : V} (e : G.Adj i j) (ik : i≠k) (jk : j≠k) : q k ∉ segment ℝ (q i) (q j) :=
    fun h => no_vertex_in_edge draw e k (mem_openSegment_of_ne_left_right (draw.1.ne ik) (draw.1.ne jk) h)
  rcases ab with rfl|ab <;> rcases cd with rfl|cd
  · simpa only [segment_same,disjoint_singleton] using draw.1.ne ac
  · rw [segment_same,disjoint_singleton_left]; exact vertex cd ac.symm ad.symm
  · rw [segment_same,disjoint_singleton_right]; exact vertex ab ac bc
  · exact closed_edges_disjoint draw ab cd ac ad bc bd

private theorem shared {G : SimpleGraph (X ⊕ Bool)} {p : X → Plane}
    (offAxis : ∀ v, (p v).2 ≠ 0) (order : OrderedBlocks G p) {a b c d : X ⊕ Bool}
    (ab : G.Adj a b) (cd : G.Adj c d) (ac : a≠c) (ad : a≠d) (bc : b≠c)
    (same : collapse a=collapse c) {t : ℝ} (pos : 0<t) :
    Disjoint (openSegment ℝ (splitPosition p t a) (splitPosition p t b))
      (openSegment ℝ (splitPosition p t c) (splitPosition p t d)) := by
  rcases only_centers ac same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨i,rfl⟩ := ordinary ab.ne.symm bc
    obtain ⟨j,rfl⟩ := ordinary ad.symm cd.ne.symm
    exact opposite_spokes pos (offAxis i) (offAxis j) (order i j ab cd)
  · obtain ⟨i,rfl⟩ := ordinary bc ab.ne.symm
    obtain ⟨j,rfl⟩ := ordinary cd.ne.symm ad.symm
    exact (opposite_spokes pos (offAxis j) (offAxis i) (order j i cd ab)).symm

/-- Paso geométrico de Wood. Para todo ε positivo suficientemente pequeño,
los vértices que sustituyen al origen están en (−ε,0) y (ε,0). Se
reconstruyen todas las aristas del grafo por segmentos, sin cruces y en
posición general. Los otros vértices conservan sus posiciones. -/
theorem expand_drawing [Finite X] {G : SimpleGraph (X ⊕ Bool)} {p : X → Plane}
    (old : Drawing (contractGraph G) (oldPosition p))
    (gp : GeneralPosition (oldPosition p)) (offAxis : ∀ i, (p i).2 ≠ 0) (order : OrderedBlocks G p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Drawing G (splitPosition p t) ∧ GeneralPosition (splitPosition p t) := by
  have weak {i j} (e : G.Adj i j) : collapse i=collapse j ∨ (contractGraph G).Adj (collapse i) (collapse j) := by
    by_cases eq : collapse i=collapse j
    · exact Or.inl eq
    · exact Or.inr ⟨eq,i,j,e,rfl,rfl⟩
  let sep (t : ℝ) (a b c d : X ⊕ Bool) := Disjoint (openSegment ℝ (splitPosition p t a) (splitPosition p t b))
      (openSegment ℝ (splitPosition p t c) (splitPosition p t d))
  have each (a b c d : X ⊕ Bool) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      G.Adj a b → G.Adj c d → a≠c → a≠d → b≠c → b≠d → sep t a b c d := by
    by_cases e : G.Adj a b ∧ G.Adj c d
    · obtain ⟨ab,cd⟩ := e
      by_cases distinct : collapse a≠collapse c ∧ collapse a≠collapse d ∧ collapse b≠collapse c ∧ collapse b≠collapse d
      · have oldsep := weak_disjoint old (weak ab) (weak cd) distinct.1 distinct.2.1 distinct.2.2.1 distinct.2.2.2
        have stable := eventually_disjoint (continuous_split p a) (continuous_split p b)
          (continuous_split p c) (continuous_split p d) (t₀ := 0) (by simpa only [at_zero] using oldsep)
        filter_upwards [stable.filter_mono nhdsWithin_le_nhds] with t ht _ _ _ _ _ _
        exact ht.mono (openSegment_subset_segment ..) (openSegment_subset_segment ..)
      · filter_upwards [self_mem_nhdsWithin] with t ht _ _ ac ad bc bd
        by_cases s : collapse a=collapse c
        · exact shared offAxis order ab cd ac ad bc s ht
        by_cases r : collapse a=collapse d
        · dsimp [sep]; rw [openSegment_symm ℝ (splitPosition p t c) (splitPosition p t d)]
          exact shared offAxis order ab cd.symm ad ac bd r ht
        by_cases w : collapse b=collapse c
        · dsimp [sep]; rw [openSegment_symm ℝ (splitPosition p t a) (splitPosition p t b)]
          exact shared offAxis order ab.symm cd bc bd ac w ht
        have v : collapse b=collapse d := Classical.not_not.mp (fun no => distinct ⟨s,r,w,no⟩)
        dsimp [sep]; rw [openSegment_symm ℝ (splitPosition p t a) (splitPosition p t b),
          openSegment_symm ℝ (splitPosition p t c) (splitPosition p t d)]
        exact shared offAxis order ab.symm cd.symm bd bc ad v ht
    · exact Eventually.of_forall (fun _ ab cd => False.elim (e ⟨ab,cd⟩))
  have all := eventually_all.mpr (fun a => eventually_all.mpr (fun b =>
    eventually_all.mpr (fun c => eventually_all.mpr (each a b c))))
  filter_upwards [split_injective old.1,split_generalPosition gp offAxis,all] with t inj gen s
  exact ⟨drawing_of_separated inj gen s,gen⟩

end
end PlanarWL.Tutte.Fary.Wood
