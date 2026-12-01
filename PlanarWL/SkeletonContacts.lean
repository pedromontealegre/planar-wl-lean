import PlanarWL.ContactSeparation
import PlanarWL.TwoExceptions

/-! Contactos entre clavos en las dos familias infinitas del §5 y en los
poliedros del §6. Los testigos interiores de un contacto evitan todo el esqueleto. -/

namespace PlanarWL

variable {V W : Type*}

def SkeletonContact (K : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (K.Adj a b ∨ ∃ u v : {x // x ∉ S},
    K.Adj a u ∧ (K.induce Sᶜ).Reachable u v ∧ K.Adj v b)

theorem SkeletonContact.symm {K : SimpleGraph V} {S : Set V} {a b : V}
    (h : SkeletonContact K S a b) : SkeletonContact K S b a := by
  obtain ⟨ha,hb,ne,adj | ⟨u,v,first,path,last⟩⟩ := h
  · exact ⟨hb,ha,ne.symm,Or.inl adj.symm⟩
  · exact ⟨hb,ha,ne.symm,Or.inr ⟨v,u,last.symm,path.symm,first.symm⟩⟩

private noncomputable def contactAdj (K : SimpleGraph V) : Matrix V V ℕ := by
  classical
  exact fun x y => if K.Adj x y then 1 else 0

private noncomputable def offSkeleton (K : SimpleGraph V) (S : Set V) : Matrix V V ℕ := by
  classical
  exact fun x y => if x ∉ S ∧ K.Adj x y then 1 else 0

variable [Fintype V] [Fintype W]

private theorem positive_mul {A B : Matrix V V ℕ} {x y : V} :
    0 < (A*B) x y ↔ ∃ z, 0 < A x z ∧ 0 < B z y := by
  rw [Matrix.mul_apply]
  constructor
  · intro pos
    by_contra! none
    apply (not_le_of_gt pos) (Finset.sum_nonpos ?_)
    intro z _
    by_cases h : A x z = 0
    · simp [h]
    · simp [(Nat.le_zero.mp (none z (Nat.pos_of_ne_zero h)))]
  · rintro ⟨z,ha,hb⟩
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,Finset.mem_univ _,Nat.mul_pos ha hb⟩

private theorem hitWalk_power [DecidableEq V] (K : SimpleGraph V) (S : Set V) {b x : V} (hb : b ∈ S) :
    HitWalk K (· ∈ S) b x ↔ ∃ n : ℕ, 0 < (offSkeleton K S ^ n) x b := by
  classical
  constructor
  · intro walk
    induction walk with
    | finish => exact ⟨0,by simp [Matrix.one_apply]⟩
    | @step x y hx adj _ ih =>
      obtain ⟨n,prior⟩ := ih
      refine ⟨n+1,?_⟩
      rw [pow_succ',positive_mul]
      exact ⟨y,by simp [offSkeleton,hx,adj],prior⟩
  · rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero =>
      by_cases eq : x = b
      · subst x; exact .finish hb
      · simp [Matrix.one_apply,eq] at hn
    | succ n ih =>
      rw [pow_succ',positive_mul] at hn
      obtain ⟨y,edge,prior⟩ := hn
      have h : x ∉ S ∧ K.Adj x y := by by_contra no; simp [offSkeleton,no] at edge
      exact .step h.1 h.2 (ih prior)

/-- Un contacto de clavos distintos se detecta por alguna entrada positiva
de A (D_complemento A)^n, incluida la arista directa para n = 0. -/
theorem skeletonContact_by_powers [DecidableEq V] (K : SimpleGraph V) (S : Set V) {a b : V} :
    SkeletonContact K S a b ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      ∃ n : ℕ, 0 < (contactAdj K * offSkeleton K S ^ n) a b := by
  classical
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro _
  constructor
  · rintro (adj | ⟨u,v,first,path,last⟩)
    · exact ⟨0,by simp [contactAdj,adj]⟩
    · have walk := (hitWalk_iff_contact u.property).mpr ⟨hb,v,path,last⟩
      obtain ⟨n,hn⟩ := (hitWalk_power K S hb).mp walk
      exact ⟨n,positive_mul.mpr ⟨u,by simp [contactAdj,first],hn⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨x,adj,pos⟩ := positive_mul.mp h
    have first : K.Adj a x := by by_contra no; simp [contactAdj,no] at adj
    have walk := (hitWalk_power K S hb).mpr ⟨n,pos⟩
    by_cases hx : x ∈ S
    · cases walk with
      | finish => exact Or.inl first
      | step off _ _ => exact (off hx).elim
    · obtain ⟨_,v,path,last⟩ := (hitWalk_iff_contact hx).mp walk
      exact Or.inr ⟨⟨x,hx⟩,v,first,path,last⟩

theorem skeletonContact_agrees (G : Graph V) (H : Graph W) (mark : StableColor → Prop) :
    Agrees G H (SkeletonContact G.graph (markedSet G mark)) (SkeletonContact H.graph (markedSet H mark)) := by
  classical
  have edges : Agrees G H (contactAdj G.graph) (contactAdj H.graph) := by
    intro x y u v h
    simp only [contactAdj,adj_of_atom (profile_atom h)]
  have restricted : Agrees G H (offSkeleton G.graph (markedSet G mark)) (offSkeleton H.graph (markedSet H mark)) := by
    intro x y u v h
    simp only [offSkeleton,markedSet,Set.mem_setOf_eq,adj_of_atom (profile_atom h),
      profile_right_endpoint (profile_reverse h)]
  intro x y u v h
  apply propext
  rw [skeletonContact_by_powers,skeletonContact_by_powers]
  simp only [markedSet,Set.mem_setOf_eq,profile_right_endpoint (profile_reverse h),
    profile_right_endpoint h,ne_eq,profile_diagonal h]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact exists_congr fun n => Iff.of_eq (congrArg (0 < ·) ((edges.mul (restricted.pow n)) h))

omit [Fintype V] in
/-- La traza en S-D conserva la conexión de G-D. Se llevan los tramos
entre dos visitas sucesivas a S a una arista de la traza. -/
theorem reachable_contact_trace (K : SimpleGraph V) (S D : Set V) (a b : {v : V // v ∈ S ∧ v ∉ D})
    (path : (K.induce Dᶜ).Reachable ⟨a.val,a.property.2⟩ ⟨b.val,b.property.2⟩) :
    Relation.ReflTransGen (fun i j : {v : V // v ∈ S ∧ v ∉ D} => SkeletonContact K S i.val j.val) a b := by
  let A := {v : V // v ∈ S ∧ v ∉ D}
  let J : SimpleGraph A := ⟨fun i j => SkeletonContact K S i j,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
  let start : {v // v ∉ D} := ⟨a.val,a.property.2⟩
  let dest : {v // v ∉ D} := ⟨b.val,b.property.2⟩
  have track (z : {v // v ∉ D}) (walk : Relation.ReflTransGen (K.induce Dᶜ).Adj start z) :
      (∀ hz : z.val ∈ S, J.Reachable a ⟨z,hz,z.property⟩) ∧
      (∀ hz : z.val ∉ S, ∃ i : A, J.Reachable a i ∧ ∃ u : {v // v ∉ S},
        K.Adj i u ∧ (K.induce Sᶜ).Reachable u ⟨z,hz⟩) := by
    induction walk with
    | refl => exact ⟨fun _ => .refl _,fun off => (off a.property.1).elim⟩
    | @tail v w _ edge ih =>
      constructor
      · intro hw
        let t : A := ⟨w,hw,w.property⟩
        by_cases hv : v.val ∈ S
        · have link : J.Adj (⟨v,hv,v.property⟩ : A) t :=
            ⟨hv,hw,SimpleGraph.Adj.ne (show K.Adj v w from edge),Or.inl edge⟩
          exact (ih.1 hv).trans link.reachable
        · obtain ⟨i,reached,u,first,path⟩ := ih.2 hv
          by_cases eq : i.val = w.val
          · change J.Reachable a t
            rw [← show i = t from Subtype.ext eq]
            exact reached
          · have contact : J.Adj i t := ⟨i.property.1,hw,eq,Or.inr ⟨u,⟨v,hv⟩,first,path,edge⟩⟩
            exact reached.trans contact.reachable
      · intro hw
        by_cases hv : v.val ∈ S
        · exact ⟨⟨v,hv,v.property⟩,ih.1 hv,⟨w,hw⟩,edge,.refl _⟩
        · obtain ⟨i,reached,u,first,path⟩ := ih.2 hv
          exact ⟨i,reached,u,first,path.trans (SimpleGraph.Adj.reachable
            (show (K.induce Sᶜ).Adj ⟨v,hv⟩ ⟨w,hw⟩ from edge))⟩
  exact (J.reachable_iff_reflTransGen _ _).mp
    ((track dest (((K.induce Dᶜ).reachable_iff_reflTransGen _ _).mp path)).1 b.property.1)

omit [Fintype V] in
theorem preconnected_contact_trace (K : SimpleGraph V) (S D : Set V)
    (connected : (K.induce Dᶜ).Preconnected) :
    let A := {v : V // v ∈ S ∧ v ∉ D}
    let J : SimpleGraph A := ⟨fun i j => SkeletonContact K S i j,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
    J.Preconnected := by
  let A := {v : V // v ∈ S ∧ v ∉ D}
  let J : SimpleGraph A := ⟨fun i j => SkeletonContact K S i j,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
  exact fun a b => (J.reachable_iff_reflTransGen _ _).mpr (reachable_contact_trace K S D a b (connected _ _))

/-- Un grafo conexo con tres o más vértices tiene un vértice de grado al menos dos. -/
theorem exists_degree_two_le (K : SimpleGraph V) [DecidableRel K.Adj]
    (size : 3 ≤ Fintype.card V) (connected : K.Connected) : ∃ i, 2 ≤ K.degree i := by
  classical
  by_contra! small
  obtain ⟨a⟩ := connected.nonempty
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,edge⟩ : ∃ b, K.Adj a b := by
    obtain ⟨w,ne⟩ := exists_ne a
    obtain ⟨walk⟩ := connected.preconnected a w
    cases walk with
    | nil => exact (ne rfl).elim
    | cons adj _ => exact ⟨_,adj⟩
  have only {v x y : V} (vx : K.Adj v x) (vy : K.Adj v y) : x = y :=
    Finset.card_le_one.mp (show (K.neighborFinset v).card ≤ 1 by have := small v; simp only [SimpleGraph.card_neighborFinset_eq_degree]; omega)
      x ((K.mem_neighborFinset _ _).mpr vx) y ((K.mem_neighborFinset _ _).mpr vy)
  have pair (z) (path : Relation.ReflTransGen K.Adj a z) : z = a ∨ z = b := by
    induction path with
    | refl => exact Or.inl rfl
    | @tail i j _ adj ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (only adj edge)
      · exact Or.inl (only adj edge.symm)
  have covers : Finset.univ ⊆ ({a,b} : Finset V) := by
    intro z _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      pair z ((K.reachable_iff_reflTransGen _ _).mp (connected.preconnected a z))
  have bound := Finset.card_le_card covers
  rw [Finset.card_univ,Finset.card_pair edge.ne] at bound
  omega

/-- Un subgrafo conexo y regular de un ciclo, sobre sus mismos tres o más
vértices, utiliza todas sus aristas. Este es el paso de los intermedios de K₂,m. -/
theorem trace_eq_of_regular_subcycle (K C : SimpleGraph V) [DecidableRel K.Adj] [DecidableRel C.Adj]
    (size : 3 ≤ Fintype.card V) (connected : K.Connected) (sub : K ≤ C)
    (regular : ∀ i j, K.degree i = K.degree j) (two : ∀ i, C.degree i = 2) : K = C := by
  classical
  obtain ⟨v,big⟩ := exists_degree_two_le K size connected
  apply le_antisymm sub
  intro x y h
  have smaller : K.neighborFinset x ⊆ C.neighborFinset x := fun z hz =>
    (C.mem_neighborFinset _ _).mpr (sub ((K.mem_neighborFinset _ _).mp hz))
  have same := Finset.eq_of_subset_of_card_le smaller (by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,two,regular x v] using big)
  exact (K.mem_neighborFinset _ _).mp (same ▸ (C.mem_neighborFinset _ _).mpr h)

end PlanarWL
