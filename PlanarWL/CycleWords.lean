import PlanarWL.SpacePropagation

/-! Palabras de un ciclo de aristas visibles en los colores estables.
Una letra fija la palabra hasta la reflexión en su posición. Una
discrepancia de pareja intercambia sus dos etiquetas al reflejar. -/

namespace PlanarWL

variable {V W : Type*} [Fintype V] [Fintype W] {G : Graph V} {H : Graph W}

structure VisibleCycle (G : Graph V) (r : StableColor → Prop) (c : ℤ → V) : Prop where
  distinct : ∀ i, c (i-1) ≠ c (i+1)
  neighbors : ∀ i v, r (profile G v (c i)) ↔ v = c (i-1) ∨ v = c (i+1)

theorem VisibleCycle.columns {c r} (cycle : VisibleCycle G r c) {e : V ≃ W}
    (zero : Column G H e (c 0)) (one : Column G H e (c 1)) (i : ℤ) : Column G H e (c i) := by
  have walk (j : ℤ) : Column G H e (c j) ∧ Column G H e (c (j+1)) := by
    induction j using Int.induction_on with
    | hz => exact ⟨zero,one⟩
    | hp n ih =>
      have before : Column G H e (c (((n:ℤ)+1)-1)) := by simpa using ih.1
      exact ⟨ih.2,next_column r (cycle.distinct _) (cycle.neighbors _) before ih.2⟩
    | hn n ih =>
      have prev := next_column r (cycle.distinct (-(n:ℤ))).symm
        (fun z => (cycle.neighbors _ z).trans or_comm) ih.2 ih.1
      exact ⟨prev,by simpa only [sub_add_cancel] using ih.1⟩
  exact (walk i).1

/-- En un ciclo visible que recorre todo el grafo, un color de pareja
permite prescribir simultáneamente las dos imágenes del isomorfismo. -/
theorem VisibleCycle.iso_at_pair {c r} (cycle : VisibleCycle G r c) (onto : Function.Surjective c)
    {a b : V} {u v : W} (pair : profile G a b = profile H u v) :
    ∃ f : Iso G H, f.bij a = u ∧ f.bij b = v := by
  obtain ⟨i,hi⟩ := onto a
  let p (j : ℤ) := c (i+j)
  have start : p 0 = a := by simpa [p] using hi
  have shifted : VisibleCycle G r p := by
    constructor
    · intro j
      simpa [p,add_sub_assoc,add_assoc] using cycle.distinct (i+j)
    · intro j x
      simpa [p,add_sub_assoc,add_assoc] using cycle.neighbors (i+j) x
  let q := p 1
  obtain ⟨g,hg⟩ := match_witnesses pair
  obtain ⟨e,eb,he⟩ := match_witnesses_at (hg q).1 pair (profile_reverse (hg q).2)
  have ea : e a = u := ((profile_diagonal (he a).1).mp rfl).symm
  have eq : e q = g q := (profile_diagonal (he q).2).mp rfl
  have col₀ : Column G H e (p 0) := by
    rw [start]
    intro x
    rw [ea]
    exact profile_reverse (he x).1
  have col₁ : Column G H e (p 1) := by
    intro x
    change profile G x q = profile H (e x) (e q)
    rw [eq]
    exact (he x).2
  have all (x y : V) : profile G x y = profile H (e x) (e y) := by
    obtain ⟨j,rfl⟩ := onto y
    simpa [p] using shifted.columns col₀ col₁ (j-i) x
  exact ⟨isoOfProfiles e all,ea,eb⟩

noncomputable def cycleWord (G : Graph V) (c : ℤ → V) (x : V) : ℤ → StableColor := fun i => profile G x (c i)

def reflectWord {K : Type*} (i : ℤ) (u : ℤ → K) : ℤ → K := fun j => u (2*i-j)

theorem reflectWord_involutive {K : Type*} (i : ℤ) : Function.Involutive (reflectWord (K := K) i) := by
  intro w
  funext j
  simp only [reflectWord,sub_sub_cancel]

private def NeighborsAgree {K : Type*} (u v : ℤ → K) : Prop := ∀ i j, u i = v j →
  (u (i-1) = v (j-1) ∧ u (i+1) = v (j+1)) ∨ (u (i-1) = v (j+1) ∧ u (i+1) = v (j-1))

private theorem neighbors_agree {r c} (cycle : VisibleCycle G r c) (x y : V) :
    NeighborsAgree (cycleWord G c x) (cycleWord G c y) := by
  intro i j equal
  obtain ⟨f,hf⟩ := match_witnesses equal
  have maps (v) (h : v = c (i-1) ∨ v = c (i+1)) : f v = c (j-1) ∨ f v = c (j+1) := by
    apply (cycle.neighbors j _).mp
    rw [← (hf v).2]
    exact (cycle.neighbors i _).mpr h
  rcases maps _ (Or.inl rfl) with lo | lo <;> rcases maps _ (Or.inr rfl) with hi | hi
  · exact (cycle.distinct i (f.injective (lo.trans hi.symm))).elim
  · exact Or.inl ⟨(hf _).1.trans (congrArg (profile G y) lo),(hf _).1.trans (congrArg (profile G y) hi)⟩
  · exact Or.inr ⟨(hf _).1.trans (congrArg (profile G y) lo),(hf _).1.trans (congrArg (profile G y) hi)⟩
  · exact (cycle.distinct i (f.injective (lo.trans hi.symm))).elim

private theorem extend_words {K : Type*} {u v : ℤ → K} (adj : NeighborsAgree u v) {a b : ℤ}
    (first : u a = v b) (next : u (a+1) = v (b+1)) : ∀ t : ℤ, u (a+t) = v (b+t) := by
  have walk (t : ℤ) : u (a+t) = v (b+t) ∧ u (a+t+1) = v (b+t+1) := by
    induction t using Int.induction_on with
    | hz => simpa using And.intro first next
    | hp n ih =>
      obtain ⟨one,two⟩ := ih
      have around := adj _ _ two
      simp only [add_sub_cancel_right] at around
      have three := around.elim And.right (fun ⟨l,r⟩ => r.trans (one.symm.trans l))
      simpa only [add_assoc] using And.intro two three
    | hn n ih =>
      obtain ⟨one,two⟩ := ih
      have around := adj _ _ one
      have prev := around.elim And.left (fun ⟨l,r⟩ => l.trans (two.symm.trans r))
      simpa only [← add_sub_assoc,sub_add_cancel] using And.intro prev one
  exact fun t => (walk t).1

private theorem NeighborsAgree.reflect {K : Type*} {u v : ℤ → K} (adj : NeighborsAgree u v) (i : ℤ) :
    NeighborsAgree u (reflectWord i v) := by
  intro k l h
  have swap := adj k (2*i-l) h
  simpa only [reflectWord,show 2*i-(l-1) = 2*i-l+1 by omega,show 2*i-(l+1) = 2*i-l-1 by omega,or_comm]
    using swap

/-- El color de una pareja en el ciclo determina su desplazamiento
desde el segundo vértice hasta el primero salvo cambio de orientación. -/
theorem VisibleCycle.offsets {r c} (cycle : VisibleCycle G r c) {i j k l : ℤ}
    (h : profile G (c i) (c j) = profile G (c k) (c l)) : c (l+(i-j)) = c k ∨ c (l-(i-j)) = c k := by
  let u := cycleWord G c (c i)
  let v := cycleWord G c (c k)
  have adj : NeighborsAgree u v := neighbors_agree cycle _ _
  rcases adj j l h with direct | opposite
  · have d := extend_words adj h direct.2 (i-j)
    rw [show j+(i-j)=i by omega] at d
    exact Or.inl (((profile_diagonal d).mp rfl).symm)
  · have first : u j = reflectWord l v l := by simpa only [reflectWord,show 2*l-l=l by omega] using h
    have next : u (j+1) = reflectWord l v (l+1) := by
      simpa only [reflectWord,show 2*l-(l+1)=l-1 by omega] using opposite.2
    have d := extend_words (adj.reflect l) first next (i-j)
    simp only [reflectWord,show j+(i-j)=i by omega,show 2*l-(l+(i-j))=l-(i-j) by omega] at d
    exact Or.inr (((profile_diagonal d).mp rfl).symm)

/-- La letra en una posición identifica la palabra orientada salvo el
reflejo que fija esa misma posición, incluso si faltan palabras reflejadas. -/
theorem word_fiber {r c} (cycle : VisibleCycle G r c) {x y : V} {i : ℤ}
    (letter : profile G x (c i) = profile G y (c i)) :
    cycleWord G c x = cycleWord G c y ∨ cycleWord G c x = reflectWord i (cycleWord G c y) := by
  let u := cycleWord G c x
  let v := cycleWord G c y
  have adj : NeighborsAgree u v := neighbors_agree cycle x y
  rcases adj i i letter with direct | opposite
  · left
    funext j
    simpa [u,v] using extend_words adj letter direct.2 (j-i)
  · right
    let w := reflectWord i v
    have reversed : NeighborsAgree u w := adj.reflect i
    have at_i : u i = w i := by simpa [w,reflectWord,show 2*i-i = i by omega] using letter
    have after : u (i+1) = w (i+1) := by
      simpa [w,reflectWord,show 2*i-(i+1) = i-1 by omega] using opposite.2
    funext j
    simpa [u,v,w] using extend_words reversed at_i after (j-i)

private theorem switch {I K L : Type*} (word : I → K) (inj : Function.Injective word)
    (s : K → K) (inv : Function.Involutive s) (k : I ≃ I) (p q : I → L)
    (pair : ∀ x, p x = q (k x)) (moves : ∀ x, word (k x) = word x ∨ word (k x) = s (word x))
    {x : I} (diff : p x ≠ q x) : ∃ y, word y = s (word x) ∧ p x = q y ∧ p y = q x := by
  have ne : k x ≠ x := fun h => diff ((pair x).trans (congrArg q h))
  have step := (moves x).resolve_left (fun h => ne (inj h))
  have back := (moves (k x)).resolve_left (fun h => ne (k.injective (inj h)))
  rw [step,inv] at back
  exact ⟨k x,step,pair x,(pair _).trans (congrArg q (inj back))⟩

theorem reflect_discrepancy {r c} (cycle : VisibleCycle G r c) (inj : Function.Injective (cycleWord G c))
    {e : V ≃ W} (i : ℤ) (col : Column G H e (c i)) {L : Type*} (tag : StableColor → L)
    {x y : V} (diff : tag (profile G x y) ≠ tag (profile H (e x) (e y))) :
    (∃ v, cycleWord G c v = reflectWord i (cycleWord G c y) ∧
      tag (profile G x y) = tag (profile H (e x) (e v)) ∧ tag (profile G x v) = tag (profile H (e x) (e y))) ∧
    (∃ u, cycleWord G c u = reflectWord i (cycleWord G c x) ∧
      tag (profile G x y) = tag (profile H (e u) (e y)) ∧ tag (profile G u y) = tag (profile H (e x) (e y))) := by
  constructor
  · obtain ⟨f,hf⟩ := match_witnesses (col x)
    let k := f.trans e.symm
    have ek (t) : e (k t) = f t := e.apply_symm_apply _
    apply switch _ inj _ (reflectWord_involutive i) k _ _ _ _ diff
    · intro t
      exact congrArg tag ((hf t).1.trans (by rw [ek]))
    · intro t
      exact word_fiber cycle (((col (k t)).trans (by rw [ek])).trans (hf t).2.symm)
  · obtain ⟨f,hf⟩ := match_witnesses (profile_reverse (col y))
    let k := f.trans e.symm
    have ek (t) : e (k t) = f t := e.apply_symm_apply _
    apply switch _ inj _ (reflectWord_involutive i) k _ _ _ _ diff
    · intro t
      exact congrArg tag ((hf t).2.trans (by rw [ek]))
    · intro t
      exact word_fiber cycle (((col (k t)).trans (by rw [ek])).trans (profile_reverse (hf t).1).symm)

end PlanarWL
