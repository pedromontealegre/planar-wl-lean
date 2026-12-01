import PlanarWL.ContactSeparation
import Mathlib.Data.Finset.Sum

/-! El anillo exterior en la aplicación de Tutte del §3. La copia exterior
del ciclo se une al disco mediante un radio en cada vértice de frontera. -/

namespace PlanarWL.Tutte

variable {X I V : Type*}

def collarGraph (J : SimpleGraph X) (K : SimpleGraph I) (pin : I ↪ X) : SimpleGraph (X ⊕ I) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inr i, .inr j => K.Adj i j
    | .inl x, .inr i => x = pin i
    | .inr i, .inl x => x = pin i
  symm := by rintro (x | i) (y | j) h <;> first | exact h.symm | exact h
  loopless := by rintro (x | i) <;> first | exact J.loopless _ | exact K.loopless _

private theorem survives {I : Type*} [Fintype I] (F : Finset I) (small : F.card < Fintype.card I) :
    ∃ i, i ∉ F := by
  classical
  by_contra! all
  have le := Finset.card_le_card (show Finset.univ ⊆ F from fun i _ => all i)
  exact (not_le_of_gt small) (by simpa using le)

variable [Fintype X] [Fintype I]

/-- Argumento del prisma. Si cada superviviente del disco alcanza un clavo
después de dos borrados, el grafo con la copia exterior es 3-conexo. -/
theorem collar_three_connected (J : SimpleGraph X) (K : SimpleGraph I) (pin : I ↪ X)
    (size : 3 ≤ Fintype.card I) (rim : ∀ i j, K.Adj i j → J.Adj (pin i) (pin j))
    (cycle : ∀ F : Finset I, F.card ≤ 1 → (K.induce {i | i ∉ F}).Preconnected)
    (escape : ∀ D : Finset X, D.card ≤ 2 → ∀ x : {v // v ∉ D},
      ∃ (i : I) (hi : pin i ∉ D), (J.induce {v | v ∉ D}).Reachable x ⟨pin i,hi⟩) :
    ThreeConnected (collarGraph J K pin) := by
  classical
  refine ⟨?_,?_⟩
  · rw [Fintype.card_sum]
    have := Fintype.card_le_of_injective pin pin.injective
    omega
  intro D small
  let L := Finset.univ.filter (fun i => pin i ∈ D.toLeft)
  let R := D.toRight
  have lmem (i : I) : i ∈ L ↔ pin i ∈ D.toLeft := by simp [L]
  have lcard : L.card ≤ D.toLeft.card :=
    Finset.card_le_card_of_injOn pin (fun i hi => (lmem i).mp hi) pin.injective.injOn
  have budget : L.card + R.card ≤ 2 := (Nat.add_le_add_right lcard _).trans
    (Finset.card_toLeft_add_card_toRight.trans_le small)
  obtain ⟨r,alive⟩ := survives (L ∪ R) (by have := Finset.card_union_le L R; omega)
  have rl : r ∉ L := fun h => alive (Finset.mem_union_left _ h)
  have rr : r ∉ R := fun h => alive (Finset.mem_union_right _ h)
  let Z := (collarGraph J K pin).induce {v | v ∉ D}
  let left (x : {v // v ∉ D.toLeft}) : {v // v ∉ D} := ⟨Sum.inl x,x.property ∘ Finset.mem_toLeft.mpr⟩
  let right (i : {v // v ∉ R}) : {v // v ∉ D} := ⟨Sum.inr i,i.property ∘ Finset.mem_toRight.mpr⟩
  let inner (i : I) (hi : i ∉ L) := left ⟨pin i,hi ∘ (lmem i).mpr⟩
  let leftHom : (J.induce {v | v ∉ D.toLeft}) →g Z := ⟨left,fun h => h⟩
  let rimHom : (K.induce {i | i ∉ L}) →g Z :=
    ⟨fun t => inner t t.property,fun {u v} h => rim u v h⟩
  let outerHom : (K.induce {i | i ∉ R}) →g Z := ⟨right,fun h => h⟩
  have spoke (i : I) (li : i ∉ L) (ri : i ∉ R) : Z.Reachable (inner i li) (right ⟨i,ri⟩) :=
    SimpleGraph.Adj.reachable (show Z.Adj _ _ from (rfl : pin i = pin i))
  have reachInner (i : I) (li : i ∉ L) : Z.Reachable (inner i li) (inner r rl) := by
    by_cases few : L.card ≤ 1
    · exact ((cycle L few) ⟨i,li⟩ ⟨r,rl⟩).map rimHom
    · have empty : R = ∅ := Finset.card_eq_zero.mp (by omega)
      have ri : i ∉ R := by simp [empty]
      have path := ((cycle R (by simp [empty])) ⟨i,ri⟩ ⟨r,rr⟩).map outerHom
      exact (spoke i li ri).trans (path.trans (spoke r rl rr).symm)
  have reaches (x : {v // v ∉ D}) : Z.Reachable x (inner r rl) := by
    obtain ⟨x | i,off⟩ := x
    · let v : {v // v ∉ D.toLeft} := ⟨x,off ∘ Finset.mem_toLeft.mp⟩
      obtain ⟨i,hi,path⟩ := escape D.toLeft (Finset.card_toLeft_le.trans small) v
      exact (path.map leftHom).trans (reachInner i (hi ∘ (lmem i).mp))
    · have ri : i ∉ R := off ∘ Finset.mem_toRight.mp
      by_cases few : R.card ≤ 1
      · exact (((cycle R few) ⟨i,ri⟩ ⟨r,rr⟩).map outerHom).trans (spoke r rl rr).symm
      · have empty : L = ∅ := Finset.card_eq_zero.mp (by omega)
        have li : i ∉ L := by simp [empty]
        exact (spoke i li ri).symm.trans (reachInner i li)
  exact fun x y => (reaches x).trans (reaches y).symm

variable [Fintype V]

/-- En el disco de un ciclo, los vecinos de cualquier vértice interior
siguen en el disco. Un camino en G con a lo sumo dos vértices borrados
alcanza la frontera antes de poder salir del disco. -/
theorem escape_to_boundary_in_disk (G : SimpleGraph V) (three : ThreeConnected G) (D : Set V)
    (J : SimpleGraph D)
    (pin : I ↪ D) (size : 3 ≤ Fintype.card I)
    (neighbors : ∀ x : D, x ∉ Set.range pin → ∀ y, G.Adj x y → y ∈ D)
    (retained : ∀ x y : D, x ∉ Set.range pin → G.Adj x y → J.Adj x y)
    (F : Finset D) (small : F.card ≤ 2) (x : {v : D // v ∉ F}) :
    ∃ (i : I) (hi : pin i ∉ F), (J.induce {v | v ∉ F}).Reachable x ⟨pin i,hi⟩ := by
  classical
  let val : D ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let removed := F.map val
  have removed_size : removed.card ≤ 2 := by simpa [removed] using small
  have mem (v : D) : v.val ∈ removed ↔ v ∈ F := Finset.mem_map' val
  let lost := Finset.univ.filter fun i => pin i ∈ F
  have lostMem (i : I) : i ∈ lost ↔ pin i ∈ F := by simp [lost]
  have lostSize : lost.card ≤ F.card :=
    Finset.card_le_card_of_injOn pin (fun i hi => (lostMem i).mp hi) pin.injective.injOn
  obtain ⟨j,hj⟩ := survives lost (by omega)
  let X := {v : D // v ∉ F}
  let localGraph := J.induce {v | v ∉ F}
  let outer := G.induce {v | v ∉ removed}
  let start : {v // v ∉ removed} := ⟨x.val.val,x.property ∘ (mem x.val).mp⟩
  let dest : {v // v ∉ removed} := ⟨(pin j).val,hj ∘ (lostMem j).mpr ∘ (mem (pin j)).mp⟩
  let exitFound := ∃ (i : I) (hi : pin i ∉ F), localGraph.Reachable x ⟨pin i,hi⟩
  have track (y : {v // v ∉ removed}) (path : Relation.ReflTransGen outer.Adj start y) :
      exitFound ∨ ∃ v : X, v.val.val = y.val ∧ localGraph.Reachable x v := by
    induction path with
    | refl => exact Or.inr ⟨x,rfl,.refl _⟩
    | @tail a b _ adj ih =>
      rcases ih with done | ⟨v,whereV,reach⟩
      · exact Or.inl done
      by_cases onRim : v.val ∈ Set.range pin
      · obtain ⟨i,hi⟩ := onRim
        exact Or.inl ⟨i,hi ▸ v.property,by simpa only [hi] using reach⟩
      · have edge : G.Adj v.val.val b.val := whereV ▸ adj
        have inside := neighbors v.val onRim b.val edge
        let w : X := ⟨⟨b.val,inside⟩,b.property ∘ (mem ⟨b.val,inside⟩).mpr⟩
        exact Or.inr ⟨w,rfl,reach.trans (SimpleGraph.Adj.reachable
          (show localGraph.Adj v w from retained v.val w.val onRim edge))⟩
  have path := three.2 removed removed_size start dest
  rcases track dest ((outer.reachable_iff_reflTransGen _ _).mp path) with done | ⟨v,there,reach⟩
  · exact done
  · have eq : v.val = pin j := Subtype.ext there
    exact ⟨j,eq ▸ v.property,by simpa only [← eq] using reach⟩

theorem escape_to_boundary (G : SimpleGraph V) (three : ThreeConnected G) (D : Set V)
    (pin : I ↪ D) (size : 3 ≤ Fintype.card I)
    (neighbors : ∀ x : D, x ∉ Set.range pin → ∀ y, G.Adj x y → y ∈ D)
    (F : Finset D) (small : F.card ≤ 2) (x : {v : D // v ∉ F}) :
    ∃ (i : I) (hi : pin i ∉ F), ((G.induce D).induce {v | v ∉ F}).Reachable x ⟨pin i,hi⟩ :=
  escape_to_boundary_in_disk G three D (G.induce D) pin size neighbors (fun _ _ _ h => h) F small x

/-- Al borrar un vértice del ciclo queda el camino que empieza en su sucesor. -/
theorem cycle_delete_one {n : ℕ} [NeZero n] (size : 3 ≤ n) (K : SimpleGraph (ZMod n))
    (steps : ∀ i, K.Adj i (i+1)) (F : Finset (ZMod n)) (small : F.card ≤ 1) :
    (K.induce {i | i ∉ F}).Preconnected := by
  classical
  let R := K.induce {i | i ∉ F}
  have walk (a : ZMod n) (k : ℕ) (safe : ∀ j ≤ k, a + (j : ZMod n) ∉ F) :
      R.Reachable ⟨a,by simpa using safe 0 (Nat.zero_le _)⟩ ⟨a+k,safe k le_rfl⟩ := by
    induction k with
    | zero => simp only [Nat.cast_zero,add_zero]; exact .refl _
    | succ k ih =>
      apply (ih (fun j hj => safe j (Nat.le_succ_of_le hj))).trans
      apply SimpleGraph.Adj.reachable
      change K.Adj (a+↑k) (a+↑(k+1))
      simpa [Nat.cast_add,add_assoc] using steps (a+k)
  rcases F.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · subst F
    have fromZero (x : {v : ZMod n // v ∉ (∅ : Finset (ZMod n))}) :
        R.Reachable ⟨0,by simp⟩ x := by
      simpa only [zero_add,ZMod.natCast_zmod_val] using walk 0 x.val.val (by simp)
    exact fun x y => (fromZero x).symm.trans (fromZero y)
  · have only (i : ZMod n) : i ∈ F ↔ i = a := ⟨fun hi => Finset.card_le_one.mp small i hi a ha,fun h => h ▸ ha⟩
    have good (j : ℕ) (low : 0 < j) (high : j < n) : a+(j : ZMod n) ∉ F := by
      intro h
      have eq := (only _).mp h
      have zero : (j : ZMod n) = 0 := add_eq_left.mp eq
      have val := congrArg ZMod.val zero
      simp [ZMod.val_natCast_of_lt high] at val
      omega
    have one : a+1 ∉ F := by simpa using good 1 (by decide) (by omega)
    have fromNext (x : {v : ZMod n // v ∉ F}) : R.Reachable ⟨a+1,one⟩ x := by
      let d := (x.val-a).val
      have upper : d < n := ZMod.val_lt _
      have target : a+(d : ZMod n) = x.val := by dsimp [d]; rw [ZMod.natCast_zmod_val]; abel
      have low : d ≠ 0 := by
        intro h
        have eq : a = x.val := by simpa [h] using target
        exact x.property (eq ▸ ha)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero low
      have path := walk (a+1) k (fun j hj => by
        have safe := good (j+1) (by omega) (by omega)
        rwa [show a+1+(j : ZMod n) = a+((j+1 : ℕ) : ZMod n) by push_cast; abel])
      have endPoint : a+1+(k : ZMod n) = x.val := by
        rw [← target,hk,Nat.cast_succ]
        abel
      simpa only [endPoint] using path
    exact fun x y => (fromNext x).symm.trans (fromNext y)

/-- El grafo al que se aplica el teorema de Tutte en el artículo es
3-conexo a partir de la 3-conexión de G y la frontera cíclica del disco. -/
theorem cycle_collar_three_connected {n : ℕ} [NeZero n] (size : 3 ≤ n) (G : SimpleGraph V)
    (three : ThreeConnected G) (D : Set V) [Fintype D] (pin : ZMod n ↪ D) (K : SimpleGraph (ZMod n))
    (steps : ∀ i, K.Adj i (i+1)) (edges : ∀ i j, K.Adj i j → G.Adj (pin i).val (pin j).val)
    (neighbors : ∀ x : D, x ∉ Set.range pin → ∀ y, G.Adj x y → y ∈ D) :
    ThreeConnected (collarGraph (G.induce D) K pin) := by
  have card : 3 ≤ Fintype.card (ZMod n) := by simpa only [ZMod.card] using size
  exact collar_three_connected _ _ pin card edges (cycle_delete_one size K steps)
    (escape_to_boundary G three D pin card neighbors)

end PlanarWL.Tutte
