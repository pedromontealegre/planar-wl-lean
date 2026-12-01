import PlanarWL.EquatorOrder
import PlanarWL.PatchCycle
import PlanarWL.PoleDisks

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {m : ℕ} [NeZero m]
variable (o : Occurrence G (completeBipartiteGraph (Fin 2) (Fin m)))

omit [NeZero m] in
private theorem contacts_in_trace (x : {v // v ∉ Set.range o.vertex}) {i j : Fin m} (diff : i ≠ j)
    (hi : o.equatorial i ∈ contacts G.graph (patchSet G.graph (Set.range o.vertex) x))
    (hj : o.equatorial j ∈ contacts G.graph (patchSet G.graph (Set.range o.vertex) x)) :
    o.equatorTrace.Adj i j := by
  obtain ⟨_,u,⟨off,pu⟩,first⟩ := hi
  obtain ⟨_,v,⟨away,pv⟩,last⟩ := hj
  exact ⟨⟨.inr i,rfl⟩,⟨.inr j,rfl⟩,o.equatorial.injective.ne diff,
    Or.inr ⟨⟨u,off⟩,⟨v,away⟩,first.symm,pu.symm.trans pv,last⟩⟩

/-- La componente solo puede cargar dos clavos ecuatoriales consecutivos.
También se incluyen las filas unitarias de los clavos. -/
theorem Occurrence.equator_sector (exclude : ¬ HasK33ContactModel G.graph) (e : ZMod m ≃ Fin m)
    (nb : ∀ i j, o.equatorTrace.Adj j (e i) ↔ j = e (i-1) ∨ j = e (i+1)) (x : V) :
    ∃ i : ZMod m, ∀ j, 0 < boundaryWeights G (Set.range o.vertex) x (o.equatorial (e j)) →
      j = i ∨ j = i+1 := by
  classical
  let F := Set.range o.vertex
  by_cases on : x ∈ F
  · by_cases h : ∃ a, x = o.equatorial (e a)
    · obtain ⟨a,rfl⟩ := h
      refine ⟨a,fun j pos => Or.inl ?_⟩
      by_contra neq
      unfold boundaryWeights at pos
      rw [hitLimit_boundary_value G (· ∈ Set.range o.vertex) _ _ (Or.inl on)] at pos
      simp [indicator,Ne.symm neq] at pos
    · refine ⟨0,fun j pos => False.elim ?_⟩
      unfold boundaryWeights at pos
      rw [hitLimit_boundary_value G (· ∈ Set.range o.vertex) _ _ (Or.inl on)] at pos
      simp [indicator,show x ≠ o.equatorial (e j) from fun eq => h ⟨j,eq⟩] at pos
  let root : {v // v ∉ Set.range o.vertex} := ⟨x,on⟩
  let P := Finset.univ.filter fun j => o.equatorial j ∈ contacts G.graph (patchSet G.graph F root)
  have member (j : Fin m) : j ∈ P ↔ 0 < boundaryWeights G F x (o.equatorial j) := by
    simpa only [P,Finset.mem_filter,Finset.mem_univ,true_and] using (hit_pos_iff_patch_contact G root (o.equatorial j)).symm
  by_cases some : P.Nonempty
  · obtain ⟨a,ha⟩ := some
    by_cases second : ∃ b ∈ P, b ≠ a
    · obtain ⟨b,hb,ne⟩ := second
      have cover : P = {a,b} := (Finset.eq_of_subset_of_card_le (s := ({a,b} : Finset _))
        (t := P) (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) (by rw [Finset.card_pair ne.symm]; exact o.patch_equator_card_le exclude root)).symm
      let i := e.symm a
      have contact := contacts_in_trace o root ne (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
      have adj : o.equatorTrace.Adj b (e i) := by simpa [i] using contact
      have pins (j : ZMod m) (pos : 0 < boundaryWeights G F x (o.equatorial (e j))) : e j = a ∨ e j = b := by
        have h := (member (e j)).mpr pos
        simpa only [cover,Finset.mem_insert,Finset.mem_singleton] using h
      rcases (nb i b).mp adj with prev | next
      · refine ⟨i-1,fun j h => ?_⟩
        rcases pins j h with ja | jb
        · right; simpa [i] using congrArg e.symm ja
        · left; exact e.injective (jb.trans prev)
      · refine ⟨i,fun j h => ?_⟩
        rcases pins j h with ja | jb
        · left; simpa [i] using congrArg e.symm ja
        · right; exact e.injective (jb.trans next)
    · refine ⟨e.symm a,fun j h => Or.inl ?_⟩
      exact e.eq_symm_apply.mpr (by_contra fun ne => second ⟨e j,(member _).mpr h,ne⟩)
  · exact ⟨0,fun j h => (some ⟨_,(member _).mpr h⟩).elim⟩

omit [NeZero m] in
/-- Un cuadrángulo del esqueleto proporciona el disco de Tutte para
separar filas en una componente. El menor excluido separa componentes distintas. -/
theorem Occurrence.pole_rows (jordan : Tutte.PolygonJordan) (fary : Tutte.FaryWithChosenFace)
    (tutte : Tutte.RegularDiskTutte) (size : 3 ≤ m) (planar : Planar G.graph)
    (three : ThreeConnected G.graph) (exclude : ¬ HasK33ContactModel G.graph) :
    Function.Injective (boundaryWeights G (Set.range o.vertex)) := by
  classical
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ab : a ≠ b := fun eq => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val eq)
  let quad : Fin 4 → Fin 2 ⊕ Fin m := ![.inl 0,.inr a,.inl 1,.inr b]
  have inject : Function.Injective quad := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [quad]
  let c : ZMod 4 ↪ V := Function.Embedding.trans (⟨quad,inject⟩ : Fin 4 ↪ _) o.vertex
  have edges (i : ZMod 4) : G.graph.Adj (c i) (c (i+1)) := by
    have link : (completeBipartiteGraph (Fin 2) (Fin m)).Adj (quad i) (quad (i+(1:ZMod 4))) := by
      fin_cases i
      · change (completeBipartiteGraph (Fin 2) (Fin m)).Adj (.inl 0) (.inr a)
        simp [completeBipartiteGraph]
      · change (completeBipartiteGraph (Fin 2) (Fin m)).Adj (.inr a) (.inl 1)
        simp [completeBipartiteGraph]
      · change (completeBipartiteGraph (Fin 2) (Fin m)).Adj (.inl 1) (.inr b)
        simp [completeBipartiteGraph]
      · change (completeBipartiteGraph (Fin 2) (Fin m)).Adj (.inr b) (.inl 0)
        simp [completeBipartiteGraph]
    exact (show (skeleton G o.a o.b).Adj _ _ from o.iso.map_rel_iff.mpr link).1
  apply boundaryWeights_injective three exclude
  · intro x
    have missing : ∃ j, o.equatorial j ∉ contacts G.graph (patchSet G.graph (Set.range o.vertex) x) := by
      apply not_forall.mp
      intro every
      have count := o.patch_equator_card_le exclude x
      simp [every] at count
      omega
    obtain ⟨j,hj⟩ := missing
    exact ⟨o.equatorial j,⟨.inr j,rfl⟩,hj⟩
  · exact Tutte.patch_drawings_of_cycle jordan fary tutte planar three c (by decide) edges
      (fun _ ⟨i,h⟩ => ⟨quad i,h⟩)

end PlanarWL.Article
