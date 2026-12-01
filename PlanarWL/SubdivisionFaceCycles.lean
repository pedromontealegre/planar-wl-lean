import PlanarWL.SubdivisionDisks
import PlanarWL.OriginalFaces

/-! Un ciclo simple en el grafo de incidencia de un multigrafo alterna esquinas
y marcas de arista. Cada marca del ciclo obliga a recorrer sus dos incidencias,
incluso cuando dos marcas tienen los mismos extremos. -/

namespace PlanarWL.Tutte

open Set Article
open scoped Classical
variable {B E : Type} {K : SimpleGraph (B ⊕ E)}

/-- Las dos partes del grafo de incidencia son independientes. -/
structure SubdivisionParts (K : SimpleGraph (B ⊕ E)) : Prop where
  corners : ∀ a b : B, ¬K.Adj (.inl a) (.inl b)
  marks : ∀ e f : E, ¬K.Adj (.inr e) (.inr f)
  ends : ∀ e : E, ∃ a b : B, a ≠ b ∧ ∀ v, K.Adj (.inr e) (.inl v) ↔ v = a ∨ v = b

namespace SubdivisionParts

private def isCorner : B ⊕ E → Bool
  | .inl _ => true
  | .inr _ => false

private theorem alternate (P : SubdivisionParts K) {x y} (h : K.Adj x y) :
    isCorner x = !isCorner y := by
  cases x with
  | inl a => cases y with
    | inl b => exact (P.corners a b h).elim
    | inr _ => rfl
  | inr e => cases y with
    | inl _ => rfl
    | inr f => exact (P.marks e f h).elim

/-- Supresión de las marcas de un ciclo, conservando la pertenencia de
cada vértice al contorno. El ciclo puede empezar en cualquiera de las partes. -/
theorem boundary_of_cycle (P : SubdivisionParts K) (c : FacetCycle K) :
    ∃ f : SubdivisionBoundary K, ∀ x, f.OnRim x ↔ x ∈ range c.corner := by
  classical
  obtain ⟨s,hs⟩ : ∃ s, isCorner (c.corner s) = true := by
    have step := P.alternate (c.step 0)
    cases h : isCorner (c.corner 0) with
    | true => exact ⟨0,h⟩
    | false =>
      refine ⟨0+1,?_⟩
      cases h' : isCorner (c.corner (0+1)) <;> simp_all
  let atSlot (k : ℕ) := c.corner (s + k)
  have step (k : ℕ) : K.Adj (atSlot k) (atSlot (k+1)) := by
    simpa [atSlot,add_assoc] using c.step (s + k)
  have even (k : ℕ) : isCorner (atSlot (2*k)) = true := by
    induction k with
    | zero => simpa [atSlot] using hs
    | succ k ih =>
      have h := P.alternate (step (2*k))
      have h' := P.alternate (step (2*k+1))
      rw [show 2*(k+1)=2*k+1+1 by omega]
      cases a : isCorner (atSlot (2*k+1)) <;> cases b : isCorner (atSlot (2*k+1+1)) <;> simp_all
  have odd (k : ℕ) : isCorner (atSlot (2*k+1)) = false := by
    have h := P.alternate (step (2*k))
    cases a : isCorner (atSlot (2*k+1)) <;> simp_all
  let n := c.length/2
  have double : c.length = 2*n := by
    by_contra different
    have eq : 2*n+1 = c.length := by dsimp [n] at *; omega
    have h := odd n
    rw [eq] at h
    simp [atSlot,hs] at h
  have two : 2 ≤ n := by have := c.size; omega
  letI : NeZero n := ⟨by omega⟩
  have left (i : ZMod n) : ∃ a : B, atSlot (2*i.val)=.inl a := by
    have h := even i.val
    cases eq : atSlot (2*i.val) <;> simp_all [isCorner]
  have right (i : ZMod n) : ∃ e : E, atSlot (2*i.val+1)=.inr e := by
    have h := odd i.val
    cases eq : atSlot (2*i.val+1) <;> simp_all [isCorner]
  choose a ha using left
  choose e he using right
  have inj {k l : ℕ} (hk : k<c.length) (hl : l<c.length) (eq : atSlot k = atSlot l) : k=l := by
    have castEq := add_left_cancel (c.corner.injective eq)
    simpa [ZMod.val_natCast_of_lt hk,ZMod.val_natCast_of_lt hl] using congrArg ZMod.val castEq
  have bound (i : ZMod n) : 2*i.val+1<c.length := by have := i.val_lt; omega
  let corner : ZMod n ↪ B := ⟨a,by
    intro i j eq
    have d := inj (by have := bound i; omega : 2*i.val<c.length)
      (by have := bound j; omega : 2*j.val<c.length) ((ha i).trans (eq ▸ (ha j).symm))
    apply ZMod.val_injective; omega⟩
  let middle : ZMod n ↪ E := ⟨e,by
    intro i j eq
    have d := inj (bound i) (bound j) ((he i).trans (eq ▸ (he j).symm))
    apply ZMod.val_injective; omega⟩
  have wrap (i : ZMod n) : atSlot (2*i.val+1+1)=atSlot (2*(i+1).val) := by
    rw [ZMod.val_add,ZMod.val_one'' (by omega : n≠1)]
    by_cases lt : i.val+1<n
    · rw [Nat.mod_eq_of_lt lt,show 2*i.val+1+1=2*(i.val+1) by omega]
    · have last : i.val+1=n := by have := i.val_lt; omega
      rw [last,Nat.mod_self,show 2*i.val+1+1=c.length by omega]
      simp [atSlot]
  let f : SubdivisionBoundary K := ⟨n,two,corner,middle,fun i => by
    have h := (step (2*i.val)).symm
    have h' := step (2*i.val+1)
    rw [ha,he] at h
    rw [he,wrap,ha] at h'
    exact ⟨h,h'⟩⟩
  refine ⟨f,fun x => ⟨?_,?_⟩⟩
  · cases x with
    | inl x => rintro ⟨i,rfl⟩; exact ⟨_,ha i⟩
    | inr x => rintro ⟨i,rfl⟩; exact ⟨_,he i⟩
  · rintro ⟨j,rfl⟩
    let k := (j-s).val
    have jk : atSlot k=c.corner j := by simp [atSlot,k]
    have low : k/2<n := by have := (j-s).val_lt; dsimp [k]; omega
    let i : ZMod n := (k/2 : ℕ)
    have iv : i.val=k/2 := ZMod.val_natCast_of_lt low
    by_cases parity : k%2=0
    · rw [←jk,show k=2*i.val by omega,ha]
      exact ⟨i,rfl⟩
    · rw [←jk,show k=2*i.val+1 by omega,he]
      exact ⟨i,rfl⟩

/-- Las dos incidencias adyacentes a una marca agotan todas sus aristas. -/
theorem neighbors_on_cycle (P : SubdivisionParts K) (c : FacetCycle K)
    {i : ZMod c.length} {e : E} (mark : c.corner i = .inr e)
    {v : B ⊕ E} (edge : K.Adj (.inr e) v) :
    v = c.corner (i-1) ∨ v = c.corner (i+1) := by
  have d := c.corner.injective.ne (prev_ne_next c.size i)
  have l := (c.step (i-1)).symm
  rw [sub_add_cancel,mark] at l
  have r := c.step i
  rw [mark] at r
  obtain ⟨a,b,_,ends⟩ := P.ends e
  have both {y} (ey : K.Adj (.inr e) y) : y = .inl a ∨ y = .inl b := by
    cases y with
    | inr f => exact (P.marks e f ey).elim
    | inl x => exact ((ends x).mp ey).imp (congrArg Sum.inl) (congrArg Sum.inl)
  rcases both l with hl|hl <;> rcases both r with hr|hr <;> rcases both edge with hv|hv <;> simp_all

theorem incident_segment (P : SubdivisionParts K) (c : FacetCycle K)
    (p : B ⊕ E → ℝ × ℝ) {e : E} (on : Sum.inr e ∈ range c.corner) {v}
    (edge : K.Adj (.inr e) v) : segment ℝ (p (.inr e)) (p v) ⊆ boundaryTrace p c.corner := by
  obtain ⟨i,hi⟩ := on
  rcases P.neighbors_on_cycle c hi edge with rfl|rfl
  · rw [←hi,segment_symm]
    simpa only [sub_add_cancel,boundaryTrace] using
      subset_iUnion (fun j => segment ℝ (p (c.corner j)) (p (c.corner (j+1)))) (i-1)
  · rw [←hi]
    exact subset_iUnion (fun j => segment ℝ (p (c.corner j)) (p (c.corner (j+1)))) i

/-- Las marcas que aparecen en el contorno determinan toda la traza
geométrica, sin elegir una orientación ni un vértice inicial. -/
theorem trace_eq (P : SubdivisionParts K) (c d : FacetCycle K) (p : B ⊕ E → ℝ × ℝ)
    (same : ∀ e : E, Sum.inr e ∈ range c.corner ↔ Sum.inr e ∈ range d.corner) :
    boundaryTrace p c.corner = boundaryTrace p d.corner := by
  have sub (u v : FacetCycle K) (inc : ∀ e : E, Sum.inr e ∈ range u.corner → Sum.inr e ∈ range v.corner) :
      boundaryTrace p u.corner ⊆ boundaryTrace p v.corner := by
    intro z hz
    obtain ⟨i,h⟩ := mem_iUnion.mp hz
    have step := u.step i
    cases a : u.corner i <;> cases b : u.corner (i+1) <;> rw [a,b] at step h
    · exact (P.corners _ _ step).elim
    · exact P.incident_segment v p (inc _ ⟨_,b⟩) step.symm (by rwa [segment_symm])
    · exact P.incident_segment v p (inc _ ⟨_,a⟩) step h
    · exact (P.marks _ _ step).elim
  exact Subset.antisymm (sub c d (fun e => (same e).mp)) (sub d c (fun e => (same e).mpr))

/-- En el grafo simple subdividido se cuentan por separado las dos
aristas de cada marca del multigrafo original. -/
theorem card_edges [Fintype B] [Fintype E] (P : SubdivisionParts K) :
    Fintype.card K.edgeSet = 2 * Fintype.card E := by
  classical
  choose a b ne ends using P.ends
  let edge (i : Bool × E) : K.edgeSet :=
    ⟨s(.inr i.2,.inl (if i.1 then b i.2 else a i.2)),by
      cases i with | mk flag e => cases flag <;> simp [ends]⟩
  apply (Fintype.card_congr (Equiv.ofBijective edge ?_)).symm.trans
  · simp
  constructor
  · rintro ⟨i,e⟩ ⟨j,f⟩ h
    have eq := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases eq with eq|eq
    · have ef : e=f := Sum.inr.inj eq.1
      subst f
      cases i <;> cases j <;> simp_all [(ne e).symm]
    · cases eq.1
  · rintro ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hit (e : E) (v : B) (ev : K.Adj (.inr e) (.inl v)) :
          ∃ i, edge i = ⟨s(.inr e,.inl v),ev⟩ := by
        rcases (ends e v).mp ev with rfl|rfl
        · exact ⟨(false,e),rfl⟩
        · exact ⟨(true,e),rfl⟩
      cases x with
      | inl v => cases y with
        | inl w => exact (P.corners v w h).elim
        | inr e => obtain ⟨i,eq⟩ := hit e v (K.symm h); exact ⟨i,Subtype.ext ((congrArg Subtype.val eq).trans (Sym2.eq_swap))⟩
      | inr e => cases y with
        | inl v => exact hit e v h
        | inr f => exact (P.marks e f h).elim

end SubdivisionParts
end PlanarWL.Tutte
