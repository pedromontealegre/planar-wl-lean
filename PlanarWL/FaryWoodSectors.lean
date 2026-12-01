import PlanarWL.FaryWoodPlaneMap

/-! Inducción sobre los radios de un sector convexo. Al dividir por un
radio interior quedan dos sectores con estrictamente menos vecinos. -/

namespace PlanarWL.Tutte.Fary.Wood

open Set
open PolygonSeparation (Plane)
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {p : V → Plane}

private theorem InOpenSector.sub_left {s a b k x : Plane} (mid : InOpenSector s a b k)
    (within : InOpenSector s a k x) : InOpenSector s a b x := by
  obtain ⟨r,t,hr,ht,eq⟩ := mid
  obtain ⟨u,v,hu,hv,sub⟩ := within
  exact ⟨u+v*r,v*t,add_pos hu (mul_pos hv hr),mul_pos hv ht,by rw [sub,eq]; module⟩

private theorem InOpenSector.sub_right {s a b k x : Plane} (mid : InOpenSector s a b k)
    (within : InOpenSector s k b x) : InOpenSector s a b x := by
  obtain ⟨r,t,hr,ht,eq⟩ := mid
  obtain ⟨u,v,hu,hv,sub⟩ := within
  exact ⟨u*r,u*t+v,mul_pos hu hr,add_pos (mul_pos hu ht) hv,by rw [sub,eq]; module⟩

/-- Un sector positivo con extremos vecinos se descompone en las caras
triangulares consecutivas de la estrella central. -/
theorem sector_induction [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (s : V) (P : V → V → Prop)
    (base : ∀ i j, EmptyFace G p s i j → P i j)
    (join : ∀ i j k, G.Adj s k → InOpenSector (p s) (p i) (p j) (p k) → P i k → P k j → P i j)
    (i j : V) (si : G.Adj s i) (sj : G.Adj s j) (pos : 0<orient (p s) (p i) (p j)) : P i j := by
  classical
  letI := Fintype.ofFinite V
  let rays (a b : V) := Finset.univ.filter (fun k => G.Adj s k ∧ InOpenSector (p s) (p a) (p b) (p k))
  have mem (a b k : V) : k∈rays a b ↔ G.Adj s k ∧ InOpenSector (p s) (p a) (p b) (p k) := by simp [rays]
  generalize hn : (rays i j).card=n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases empty : ¬∃ k, k∈rays i j
    · exact base i j ((empty_face_iff_sector full gp si sj pos).mpr
        (fun k sk wk => empty ⟨k,(mem _ _ _).mpr ⟨sk,wk⟩⟩))
    obtain ⟨k,hk⟩ := not_not.mp empty
    obtain ⟨sk,mid⟩ := (mem _ _ _).mp hk
    have turns := (inOpenSector_iff_turns pos.ne').mp mid
    have left := (mul_pos_iff_of_pos_right pos).mp turns.1
    have right := (mul_pos_iff_of_pos_right pos).mp turns.2
    have smaller (a b : V) (sub : rays a b⊆rays i j) (miss : k∉rays a b) : (rays a b).card<n := by
      rw [←hn]; apply Finset.card_lt_card
      exact lt_of_le_of_ne sub (fun (e : rays a b = rays i j) => miss (by rw [e]; exact hk))
    have cutL := smaller i k (fun v hv => (mem _ _ _).mpr
      ⟨((mem _ _ _).mp hv).1,mid.sub_left ((mem _ _ _).mp hv).2⟩) (by
        intro hk
        have t := ((inOpenSector_iff_turns left.ne').mp ((mem _ _ _).mp hk).2).2
        rw [show orient (p s) (p k) (p k)=0 by unfold orient; ring,zero_mul] at t
        exact (lt_irrefl 0) t)
    have cutR := smaller k j (fun v hv => (mem _ _ _).mpr
      ⟨((mem _ _ _).mp hv).1,mid.sub_right ((mem _ _ _).mp hv).2⟩) (by
        intro hk
        have t := ((inOpenSector_iff_turns right.ne').mp ((mem _ _ _).mp hk).2).1
        rw [show orient (p s) (p k) (p k)=0 by unfold orient; ring,zero_mul] at t
        exact (lt_irrefl 0) t)
    exact join i j k sk mid (ih _ cutL i k si sk left rfl) (ih _ cutR k j sk sj right rfl)

/-- Las caras acotadas bastan para conectar cualquier par de vecinos
dentro del menor de sus dos sectores. -/
theorem connected_links_of_empty_faces [Finite V] (full : MaximalDrawing G p) (gp : GeneralPosition p)
    (T : TriangleFaces G) (bounded : ∀ i j k, EmptyFace G p i j k → T.Face i j k) :
    T.ConnectedLinks := by
  intro s f inv i j si sj
  by_cases eq : i=j
  · rw [eq]
  have same (a b : V) (sa : G.Adj s a) (sb : G.Adj s b) (pos : 0<orient (p s) (p a) (p b)) : f a=f b :=
    sector_induction full gp s (fun u v => f u=f v) (fun _ _ h => inv _ _ (bounded _ _ _ h))
      (fun _ _ _ _ _ x y => x.trans y) a b sa sb pos
  rcases lt_or_gt_of_ne (gp s i j si.ne sj.ne eq) with neg|pos
  · have rev : orient (p s) (p j) (p i) = -orient (p s) (p i) (p j) := by unfold orient; ring
    exact (same j i sj si (rev ▸ (neg_pos.mpr neg))).symm
  · exact same i j si sj pos

end
end PlanarWL.Tutte.Fary.Wood
