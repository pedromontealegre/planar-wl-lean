import PlanarWL.PlaneGram
import PlanarWL.Palette

/-! Extensión de un isomorfismo de las etiquetas estables de un conjunto
marcado cuando se han omitido a lo sumo dos vértices. -/

namespace PlanarWL
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

def markedSet (G : Graph V) (mark : StableColor → Prop) : Set V := {x | mark (profile G x x)}

private theorem same_mark (mark : StableColor → Prop) {x y : V} {u v : W}
    (h : profile G x y = profile H u v) : y ∈ markedSet G mark ↔ v ∈ markedSet H mark :=
  Iff.of_eq (congrArg mark (profile_right_endpoint h))

/-- Una fila basta para fijar todos los colores hacia el complemento. -/
private theorem reference_row {K : Type*} {Y : Set V} (nonempty : Y.Nonempty)
    (small : OmitsAtMostTwo Y) (table : V → V → K) :
    ∃ r : Y, ∀ (i : Y) (u v : V), u ∉ Y → v ∉ Y → table r u = table r v → table i u = table i v := by
  classical
  by_cases separates : ∃ (i : Y) (u v : V), u ∉ Y ∧ v ∉ Y ∧ table i u ≠ table i v
  · obtain ⟨r,u,v,hu,hv,diff⟩ := separates
    have ne : u ≠ v := fun eq => diff (eq ▸ rfl)
    have two (w : V) (hw : w ∉ Y) : u = w ∨ v = w :=
      (small u v w hu hv hw).resolve_left ne
    refine ⟨r,fun i j k hj hk eq => ?_⟩
    rcases two j hj with rfl | rfl <;> rcases two k hk with rfl | rfl <;> simp_all
  · obtain ⟨r,hr⟩ := nonempty
    exact ⟨⟨r,hr⟩,fun i u v hu hv _ => by_contra fun h => separates ⟨i,u,v,hu,hv,h⟩⟩

/-- En el subconjunto marcado se preservan los colores originales de todas
las parejas y la imagen de cualquier vértice prescrito. -/
def LiftsMarked (G : Graph V) (H : Graph W) (mark : StableColor → Prop) : Prop :=
  ∀ (z : markedSet G mark) (w : markedSet H mark), profile G z z = profile H w w →
    ∃ e : markedSet G mark ≃ markedSet H mark, e z = w ∧
      ∀ i j : markedSet G mark, profile G i j = profile H (e i) (e j)

theorem extend_marked_two {mark : StableColor → Prop} (small : OmitsAtMostTwo (markedSet G mark))
    (inside : LiftsMarked G H mark) : LiftsOrbits G H := by
  classical
  intro z w diag
  let Y := markedSet G mark
  let T := markedSet H mark
  by_cases nonempty : Y.Nonempty
  · obtain ⟨r,basis⟩ := reference_row nonempty small (profile G)
    obtain ⟨k,hk,pair,fixz⟩ : ∃ k : Y ≃ T,
        (∀ i j : Y, profile G i j = profile H (k i) (k j)) ∧
        profile G r z = profile H (k r) w ∧ (∀ hz : z ∈ Y, (k ⟨z,hz⟩).val = w) := by
      by_cases hz : z ∈ Y
      · have hw : w ∈ T := (same_mark mark diag).mp hz
        obtain ⟨k,ez,hk⟩ := inside ⟨z,hz⟩ ⟨w,hw⟩ diag
        refine ⟨k,hk,?_,fun _ => congrArg Subtype.val ez⟩
        simpa only [ez] using hk r ⟨z,hz⟩
      · obtain ⟨f,hf⟩ := match_witnesses diag
        have rr : f r ∈ T := (same_mark mark (hf r).1).mp r.property
        obtain ⟨k,er,hk⟩ := inside r ⟨f r,rr⟩ (profile_right_endpoint (hf r).1)
        refine ⟨k,hk,?_,fun h => (hz h).elim⟩
        rw [show (k r).val = f r from congrArg Subtype.val er]
        exact (hf r).2
    obtain ⟨f,fz,hf⟩ := match_witnesses_at (hk r r) pair (profile_reverse pair)
    have member (v) : v ∈ Y ↔ f v ∈ T := same_mark mark (hf v).1
    let ext := f.subtypeEquiv (p := fun v => v ∉ Y) (q := fun i => i ∉ T) (fun v => (member v).not)
    let e := (Equiv.sumCompl (· ∈ Y)).symm.trans
      ((Equiv.sumCongr k ext).trans (Equiv.sumCompl (· ∈ T)))
    have onY (v : V) (hv : v ∈ Y) : e v = (k ⟨v,hv⟩).val := by
      simp [e,Equiv.sumCompl_apply_symm_of_pos _ _ hv]
    have outside (v : V) (hv : v ∉ Y) : e v = f v := by
      simp [e,Equiv.sumCompl_apply_symm_of_neg _ _ hv,ext]
    have ez : e z = w := by
      by_cases hz : z ∈ Y
      · exact (onY z hz).trans (fixz hz)
      · exact (outside z hz).trans fz
    have known (i : V) (hi : i ∈ Y) : Column G H e i := by
      intro v
      rw [onY i hi]
      by_cases hv : v ∈ Y
      · rw [onY v hv]
        exact hk ⟨v,hv⟩ ⟨i,hi⟩
      · rw [outside v hv]
        obtain ⟨g,hg⟩ := match_witnesses (hk r ⟨i,hi⟩)
        obtain ⟨j,hj⟩ := g.surjective (f v)
        obtain ⟨left,right⟩ := hg j
        rw [hj] at left right
        have hj' : j ∉ Y := fun h => hv ((member v).mpr ((same_mark mark left).mp h))
        have eq := basis ⟨i,hi⟩ v j hv hj' ((hf v).1.trans left.symm)
        exact (profile_reverse eq).trans right
    exact ⟨isoOfProfiles e (complete_columns small nonempty known),ez⟩
  · exact orbit_of_two_columns (a := z) (b := z)
      (fun x y v _ _ _ => small x y v (fun h => nonempty ⟨x,h⟩)
        (fun h => nonempty ⟨y,h⟩) (fun h => nonempty ⟨v,h⟩)) diag

private noncomputable def pairTable (G : Graph V) (Y : Set V) (code : StableColor → ℕ) : Graph Y :=
  ⟨⊤,fun x => code (profile G x x),fun x y => code (profile G x y)⟩

private theorem table_refines (code : StableColor → ℕ) (mark : StableColor → Prop)
    {x y : markedSet G mark} {u v : markedSet H mark} (h : profile G x y = profile H u v) :
    profile (pairTable G (markedSet G mark) code) x y = profile (pairTable H (markedSet H mark) code) u v := by
  funext n
  change two _ n x y = two _ n u v
  induction n generalizing x y u v with
  | zero =>
    have diag : x = y ↔ u = v := by simpa only [Subtype.ext_iff] using profile_diagonal h
    simp only [two,atom,pairTable,Graph.edge,SimpleGraph.top_adj,ne_eq,diag,
      profile_right_endpoint h,profile_right_endpoint (profile_reverse h),h,profile_reverse h]
    by_cases uv : u = v <;> simp [uv]
  | succ n ih =>
    obtain ⟨f,hf⟩ := match_witnesses h
    let e := f.subtypeEquiv (p := (· ∈ markedSet G mark)) (q := (· ∈ markedSet H mark))
      (fun i => same_mark mark (hf i).1)
    exact Prod.ext (ih h) (bag_congr e fun i => Prod.ext (ih (hf i).1) (ih (hf i).2))

private theorem table_code {code : StableColor → ℕ} {Y : Set V} {T : Set W}
    {x y : Y} {u v : T} (h : profile (pairTable G Y code) x y = profile (pairTable H T code) u v) :
    code (profile G x y) = code (profile H u v) := by
  by_cases xy : x = y
  · obtain rfl := xy
    obtain rfl := (profile_diagonal h).mp rfl
    exact congrArg Atom.source (profile_atom h)
  · have uv := (profile_diagonal h).not.mp xy
    have edge := congrArg Atom.edge (profile_atom h)
    change (pairTable G Y code).edge x y = (pairTable H T code).edge u v at edge
    simpa [Graph.edge,pairTable,xy,uv] using (show _ from congrArg (Option.map Prod.fst) edge)

/-- El Gram solo está definido en el subconjunto marcado. Se exige que sus
entradas sean funciones de las etiquetas globales de las parejas. -/
def HasPlaneAfterTwo (G : Graph V) : Prop :=
  ∃ (mark : StableColor → Prop), OmitsAtMostTwo (markedSet G mark) ∧
    ∃ p : markedSet G mark → Fin 2 → ℝ, Function.Injective p ∧
    ∀ i j k l : markedSet G mark, profile G i j = profile G k l → gram p i j = gram p k l

theorem orbits_of_plane_after_two (flat : HasPlaneAfterTwo G) : LiftsOrbits G H := by
  classical
  obtain ⟨mark,small,p,inj,coherent⟩ := flat
  let Y := markedSet G mark
  let T := markedSet H mark
  obtain ⟨code,decodes⟩ := exists_profile_code G H
  have cmG := source_in_palette G H
  have cmH := target_in_palette G H
  have tableGram : Agrees (pairTable G Y code) (pairTable G Y code) (gram p) (gram p) := by
    intro i j k l h
    exact coherent i j k l (decodes (cmG i j) (cmG k l) (table_code h))
  apply extend_marked_two small
  intro z w diag
  obtain ⟨f,ef⟩ := orbit_of_plane_gram p inj tableGram (table_refines code mark diag)
  refine ⟨f.bij,ef,fun i j => decodes (cmG i j) (cmH (f.bij i) (f.bij j)) ?_⟩
  exact table_code (funext fun n => f.two n i j)

end PlanarWL
