import PlanarWL.TutteCollar
import PlanarWL.SingleBoundary
import Mathlib.Topology.MetricSpace.Bounded

/-! Paso del dibujo planar de entrada a los discos utilizados en el tipo II.
La cara exterior se formula con la frontera de la componente no acotada del
complemento del dibujo. El orden de sus vértices forma parte del enunciado. -/

namespace PlanarWL.Tutte

open scoped Classical

variable {V X : Type*} {n : ℕ} [NeZero n]

theorem restrict_drawing {G : SimpleGraph V} {J : SimpleGraph X} (inc : V ↪ X)
    (edges : ∀ {u v}, G.Adj u v → J.Adj (inc u) (inc v)) {p : X → ℝ × ℝ} (full : Drawing J p) :
    Drawing G (p ∘ inc) := by
  refine ⟨full.1.comp inc.injective,?_,?_⟩
  · intro u v x e xu xv
    exact full.2.1 (inc u) (inc v) (inc x) (edges e) (inc.injective.ne xu) (inc.injective.ne xv)
  · intro u v x y e f different reverse
    exact full.2.2 _ _ _ _ (edges e) (edges f) (fun h => different ⟨inc.injective h.1,inc.injective h.2⟩)
      (fun h => reverse ⟨inc.injective h.1,inc.injective h.2⟩)

def drawingTrace (J : SimpleGraph X) (p : X → ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.range p ∪ {z | ∃ u v, J.Adj u v ∧ z ∈ segment ℝ (p u) (p v)}

def boundaryTrace (p : X → ℝ × ℝ) (c : ZMod n → X) : Set (ℝ × ℝ) :=
  ⋃ i, segment ℝ (p (c i)) (p (c (i+1)))

/-- En algún dibujo de J, el borde de la cara exterior es el ciclo indicado.
Las posiciones de ese dibujo son libres. -/
def OuterCycle (J : SimpleGraph X) (c : ZMod n → X) : Prop :=
  ∃ (p : X → ℝ × ℝ) (z : ℝ × ℝ), Drawing J p ∧ z ∉ drawingTrace J p ∧
    let outside := connectedComponentIn (drawingTrace J p)ᶜ z
    ¬ Bornology.IsBounded outside ∧ frontier outside = boundaryTrace p c

/-- Versión del teorema de Tutte para el disco que deduce el §3 del teorema
3-conexo, especializada a la frontera regular y pesos uniformes en el interior. -/
def RegularDiskTutte : Prop := ∀ {X : Type} [Fintype X] {n : ℕ} [NeZero n], 3 ≤ n →
  ∀ (J : SimpleGraph X) (c : ZMod n ↪ X) (K : SimpleGraph (ZMod n)),
  (∀ i, K.Adj i (i+1)) → (∀ i j, K.Adj i j → j = i+1 ∨ i = j+1) →
  (∀ i j, K.Adj i j → J.Adj (c i) (c j)) →
  OuterCycle J c → ThreeConnected (collarGraph J K c) →
  ∀ p : X → ℝ × ℝ, (∀ i, p (c i) = Complex.equivRealProdLm (ZMod.stdAddChar i)) →
    (∀ x ∉ Set.range c, p x = ∑ y, transition (uncolored J) x y • p y) → Drawing J p

variable [Fintype V]

def diskInterior (J : SimpleGraph V) (F : Set V) (k : ℕ) : Set V :=
  {v | v ∉ F ∧ diskIndex J F v = k}

def diskVertices (J : SimpleGraph V) (c : ZMod n → V) (k : ℕ) : Set V :=
  Set.range c ∪ diskInterior J (Set.range c) k

def diskPin (J : SimpleGraph V) (c : ZMod n ↪ V) (k : ℕ) : ZMod n ↪ diskVertices J c k :=
  ⟨fun i => ⟨c i,Or.inl ⟨i,rfl⟩⟩,fun _ _ h => c.injective (congrArg Subtype.val h)⟩

omit [NeZero n] in
private theorem pin_mem_iff {G : SimpleGraph V} {c : ZMod n ↪ V} {k : ℕ} (x : diskVertices G c k) :
    x ∈ Set.range (diskPin G c k) ↔ x.val ∈ Set.range c :=
  ⟨fun ⟨i,eq⟩ => ⟨i,congrArg Subtype.val eq⟩,fun ⟨i,eq⟩ => ⟨i,Subtype.ext eq⟩⟩

private theorem disk_neighbors {G : SimpleGraph V} {c : ZMod n ↪ V} {k : ℕ}
    (x : diskVertices G c k) (interior : x ∉ Set.range (diskPin G c k)) (y : V) (adj : G.Adj x y) :
    y ∈ diskVertices G c k := by
  have off := mt (pin_mem_iff x).mpr interior
  by_cases onRim : y ∈ Set.range c
  · exact Or.inl onRim
  · have whereX := x.property.resolve_left off
    have same := (diskIndex_iff_reachable (J := G) (⟨x,off⟩ : {v // v ∉ Set.range c}) ⟨y,onRim⟩).mpr
      (SimpleGraph.Adj.reachable (show (G.induce (Set.range c)ᶜ).Adj _ _ from adj))
    exact Or.inr ⟨onRim,same.symm.trans whereX.2⟩

/-- Una componente de G−F con su ciclo. Se conservan todos los vecinos de cada
vértice interior. Las cuerdas entre clavos pueden pertenecer al otro lado. -/
structure FacialDisk (G : SimpleGraph V) (c : ZMod n ↪ V) (k : ℕ) where
  graph : SimpleGraph (diskVertices G c k)
  rim : SimpleGraph (ZMod n)
  steps : ∀ i, rim.Adj i (i+1)
  consecutive : ∀ i j, rim.Adj i j → j = i+1 ∨ i = j+1
  edges : ∀ i j, rim.Adj i j → graph.Adj (diskPin G c k i) (diskPin G c k j)
  localAdj : ∀ x y, x ∉ Set.range (diskPin G c k) → (graph.Adj x y ↔ G.Adj x.val y.val)
  outer : OuterCycle graph (diskPin G c k)

theorem harmonicPolygon_mean (G : Graph V) (c : ZMod n → V) (x : V) (off : x ∉ Set.range c) :
    harmonicPolygon G c x = ∑ y, transition G x y • harmonicPolygon G c y := by
  simp only [harmonicPolygon,polygonMean_eq_sum,cycleHit,Finset.smul_sum]
  simp_rw [harmonic_value G (· ∈ Set.range c) x _ off,Finset.sum_smul,mul_smul]
  exact Finset.sum_comm

theorem local_transition {G : Graph V} {D : Set V} (J : SimpleGraph D) (x : D)
    (neighbors : ∀ y, G.graph.Adj x y → y ∈ D) (edges : ∀ y : D, J.Adj x y ↔ G.graph.Adj x y)
    (y : D) : transition (uncolored J) x y = transition G x.val y.val := by
  have eq : valency (uncolored J) x = valency G x := by
    unfold valency
    simp only [uncolored,edges]
    apply sum_restrict_to_pins D (fun u => indicator (G.graph.Adj x u))
    intro u off
    simp [indicator,show ¬ G.graph.Adj x u from fun e => off (neighbors _ e)]
  have adj : (uncolored J).graph.Adj x y ↔ G.graph.Adj x y := edges y
  simp only [transition,eq,adj,Subtype.ext_iff]

private theorem local_equilibrium {G : Graph V} {c : ZMod n ↪ V} {k : ℕ}
    (disk : FacialDisk G.graph c k) (x : diskVertices G.graph c k) (off : x ∉ Set.range (diskPin G.graph c k)) :
    harmonicPolygon G c x = ∑ y, transition (uncolored disk.graph) x y • harmonicPolygon G c y := by
  have neighbors := disk_neighbors x off
  simp_rw [local_transition disk.graph x neighbors (fun y => disk.localAdj x y off)]
  rw [harmonicPolygon_mean G c x (mt (pin_mem_iff x).mpr off)]
  symm
  apply sum_restrict_to_pins (diskVertices G.graph c k) (fun u => transition G x u • harmonicPolygon G c u)
  intro u out
  have zero : transition G x u = 0 := by
    apply le_antisymm _ ((transition_stochastic G).nonneg x u)
    apply le_of_not_gt
    intro pos
    exact out ((transition_step pos).elim (fun eq => eq ▸ x.property) (neighbors u))
  rw [zero,zero_smul]

/-- El polígono armónico dibuja la componente interior una vez que el
corte proporciona su cara exterior y se aplica el teorema de Tutte. -/
theorem component_drawing_of_tutte {V : Type} [Fintype V] (tutte : RegularDiskTutte)
    (G : Graph V) (three : ThreeConnected G.graph) (c : ZMod n ↪ V) (size : 3 ≤ n) (k : ℕ)
    (disk : FacialDisk G.graph c k) :
    Drawing (G.graph.induce (diskInterior G.graph (Set.range c) k)) (fun x => harmonicPolygon G c x) := by
  let pin := diskPin G.graph c k
  have card : 3 ≤ Fintype.card (ZMod n) := by simpa only [ZMod.card] using size
  have connected : ThreeConnected (collarGraph disk.graph disk.rim pin) := collar_three_connected disk.graph disk.rim pin card disk.edges
    (cycle_delete_one size disk.rim disk.steps)
    (escape_to_boundary_in_disk G.graph three _ disk.graph pin card (fun x h => disk_neighbors x h)
      (fun x y h e => (disk.localAdj x y h).mpr e))
  have full : Drawing disk.graph (fun x => harmonicPolygon G c x) := tutte size disk.graph pin disk.rim disk.steps disk.consecutive disk.edges disk.outer connected
    (fun x => harmonicPolygon G c x) (harmonicPolygon_on_boundary c c.injective) (local_equilibrium disk)
  let inner := diskInterior G.graph (Set.range c) k
  let inc : inner ↪ diskVertices G.graph c k :=
    ⟨fun x => ⟨x,Or.inr x.property⟩,fun _ _ eq => Subtype.ext (congrArg (fun y : diskVertices G.graph c k => y.val) eq)⟩
  have inside (v : inner) : inc v ∉ Set.range pin := mt (pin_mem_iff (inc v)).mp v.property.1
  have edge {u v : inner} (e : G.graph.Adj u v) : disk.graph.Adj (inc u) (inc v) :=
    (disk.localAdj _ _ (inside u)).mpr e
  exact restrict_drawing (G := G.graph.induce inner) inc edge full

end PlanarWL.Tutte
