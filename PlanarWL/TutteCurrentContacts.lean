import PlanarWL.TutteSignedCurrent

/-! Tres componentes disjuntas y tres contactos comunes impiden que
una corriente con dos cargas elementales desaparezca en todo el borde. -/
namespace PlanarWL.Tutte
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {J : SimpleGraph X}

/-- Una carga elemental tiene soporte en un vértice o en una arista. -/
def SupportedOnEdge (J : SimpleGraph X) (P : Set X) : Prop :=
  ∃ a b, (a=b ∨ J.Adj a b) ∧ ∀ x ∈ P, x=a ∨ x=b

omit [Fintype X] in
theorem SupportedOnEdge.clique {P : Set X} (h : SupportedOnEdge J P)
    {x y : X} (hx : x∈P) (hy : y∈P) (ne : x≠y) : J.Adj x y := by
  obtain ⟨a,b,e,ends⟩ := h
  rcases ends x hx with rfl|rfl <;> rcases ends y hy with rfl|rfl
  · exact (ne rfl).elim
  · exact e.resolve_left ne
  · exact (e.resolve_left ne.symm).symm
  · exact (ne rfl).elim

private theorem too_few_contacts (three : ThreeConnected J) {P A : Set X} (nonempty : P.Nonempty)
    (small : SupportedOnEdge J A) (sub : contacts J P ⊆ A)
    {z : X} (outside : z ∉ P) (away : z ∉ contacts J P) : False := by
  classical
  obtain ⟨a,b,_,ends⟩ := small
  have big := three_contacts three nonempty outside away
  have cover : (contacts J P).toFinite.toFinset ⊆ {a,b} := by
    intro x hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using ends x (sub ((Set.Finite.mem_toFinset _).mp hx))
  have le := Finset.card_le_card cover
  have two : ({a,b}:Finset X).card ≤ 2 := by
    by_cases eq : a=b <;> simp [eq]
  omega

def AdjacentTo (J : SimpleGraph X) (x : X) (P : Set X) := ∃ y ∈ P, J.Adj x y

private theorem contacts_of_neutral_component (three : ThreeConnected J) {P M : Set X}
    (separate : Disjoint P M) (cp : (J.induce P).Connected) (cm : (J.induce M).Connected)
    (neighbors : ∀ x ∉ P, x ∉ M → (AdjacentTo J x P ↔ AdjacentTo J x M))
    {z : X} (zp : z ∉ P) (zm : z ∉ M) (far : ¬AdjacentTo J z P) : HasK33ContactModel J := by
  classical
  let T : Set X := {x | x ∉ P ∧ x ∉ M ∧ AdjacentTo J x P}
  let root : {x // x ∉ T} := ⟨z,fun h => far h.2.2⟩
  let C := patchSet J T root
  have neutral (v : {x // x ∉ T}) (path : (J.induce Tᶜ).Reachable root v) : v.val ∉ P ∧ v.val ∉ M := by
    have walk {t : {x // x ∉ T}} (h : Relation.ReflTransGen (J.induce Tᶜ).Adj root t) :
        t.val ∉ P ∧ t.val ∉ M := by
      induction h with
      | refl => exact ⟨zp,zm⟩
      | @tail a b _ e ih =>
        have edge : J.Adj a.val b.val := e
        have avoid : ¬AdjacentTo J a.val P := fun near => a.property ⟨ih.1,ih.2,near⟩
        exact ⟨fun hb => avoid ⟨_,hb,edge⟩,fun hb => avoid ((neighbors _ ih.1 ih.2).mpr ⟨_,hb,edge⟩)⟩
    exact walk ((SimpleGraph.reachable_iff_reflTransGen ..).mp path)
  have independent {x} (hx : x ∈ C) : x ∉ P ∧ x ∉ M := by
    obtain ⟨off,path⟩ := hx
    exact neutral ⟨x,off⟩ path
  have sub : contacts J C ⊆ T := patch_contacts_subset root
  obtain ⟨v⟩ := cp.nonempty
  have big := three_contacts three (A:=C) ⟨z,root.property,.refl _⟩
    (fun h => (independent h).1 v.property) (fun h => (sub h).1 v.property)
  refine ⟨P,M,C,(contacts J C).toFinite.toFinset,cp,cm,patchSet_connected root,separate,
    Set.disjoint_left.mpr (fun _ h k => (independent k).1 h),
    Set.disjoint_left.mpr (fun _ h k => (independent k).2 h),big,?_⟩
  intro t ht
  have hc := (Set.Finite.mem_toFinset _).mp ht
  obtain ⟨offP,offM,near⟩ := sub hc
  obtain ⟨a,pa,ta⟩ := near
  obtain ⟨b,mb,tb⟩ := (neighbors _ offP offM).mp ⟨a,pa,ta⟩
  exact ⟨⟨offP,a,pa,ta.symm⟩,⟨offM,b,mb,tb.symm⟩,hc⟩

/-- Si hay una zona de corriente cero sin vecinos de ninguno de los dos
signos, la 3-conexidad fuerza un modelo del menor K₃,₃. -/
theorem contact_model_of_signed_current (three : ThreeConnected J) (P M A B : Set X)
    (dis : Disjoint P M) (live : P.Nonempty ∨ M.Nonempty)
    (apos : SupportedOnEdge J A) (bneg : SupportedOnEdge J B)
    (cp : (J.induce P).Preconnected) (cm : (J.induce M).Preconnected)
    (source : P.Nonempty → (P ∩ A).Nonempty) (sink : M.Nonempty → (M ∩ B).Nonempty)
    (fromP : ∀ x ∉ P, x ∉ M → AdjacentTo J x P → AdjacentTo J x M ∨ x∈B)
    (fromM : ∀ x ∉ P, x ∉ M → AdjacentTo J x M → AdjacentTo J x P ∨ x∈A)
    {z : X} (zp : z ∉ P) (zm : z ∉ M) (farP : ¬AdjacentTo J z P) (farM : ¬AdjacentTo J z M) :
    HasK33ContactModel J := by
  classical
  have both {U V S : Set X} (one : U.Nonempty) (small : SupportedOnEdge J S)
      (step : ∀ x ∉ U, x ∉ V → AdjacentTo J x U → AdjacentTo J x V ∨ x∈S)
      (off : z∉U) (far : ¬AdjacentTo J z U) : V.Nonempty := by
    by_contra empty
    apply too_few_contacts three one small (z:=z) ?_ off (fun ⟨_,y,hy,e⟩ => far ⟨y,hy,e.symm⟩)
    rintro x ⟨out,y,hy,e⟩
    exact (step x out (fun hv => empty ⟨x,hv⟩) ⟨y,hy,e.symm⟩).resolve_left (fun ⟨v,hv,_⟩ => empty ⟨v,hv⟩)
  have mtop : M.Nonempty → P.Nonempty := fun h => both h apos (fun x xm xp => fromM x xp xm) zm farM
  have pne := live.elim id mtop
  have mne := both pne bneg fromP zp farP
  obtain ⟨a,pa,sa⟩ := source pne
  obtain ⟨b,mb,sb⟩ := sink mne
  refine contacts_of_neutral_component three dis ((J.induce P).connected_iff.mpr ?_) ((J.induce M).connected_iff.mpr ?_) ?_ zp zm farP
  · exact ⟨cp,⟨⟨a,pa⟩⟩⟩
  · exact ⟨cm,⟨⟨b,mb⟩⟩⟩
  · intro x xp xm
    exact ⟨fun h => (fromP x xp xm h).elim id (fun hx => ⟨b,mb,bneg.clique hx sb (fun e => xm (e ▸ mb))⟩),
      fun h => (fromM x xp xm h).elim id (fun hx => ⟨a,pa,apos.clique hx sa (fun e => xp (e ▸ pa))⟩)⟩

theorem GroundedNetwork.Current.negative_source {N : GroundedNetwork J} {s f : X → ℝ} (bal : N.Current s f)
    {x} (zero : f x=0) (near : AdjacentTo J x {y | 0<f y}) :
    AdjacentTo J x {y | f y<0} ∨ s x<0 := by
  classical
  by_contra! bad
  obtain ⟨y,hy,xy⟩ := near
  have all (v) : 0≤f v*N.weight v x := by
    by_cases e : J.Adj v x
    · exact mul_nonneg (le_of_not_gt fun h => bad.1 ⟨v,h,e.symm⟩) (N.nonneg ..)
    · simp [le_antisymm (not_lt.mp (mt (N.positive v x).mp e)) (N.nonneg ..)]
  have gt := Finset.sum_pos' (fun v _ => all v) ⟨y,Finset.mem_univ _,mul_pos hy ((N.positive y x).2 xy.symm)⟩
  exact (not_lt_of_ge bad.2) (by linarith only [bal x,zero,gt])

end
end PlanarWL.Tutte
