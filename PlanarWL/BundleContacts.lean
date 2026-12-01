import PlanarWL.CornerRelation
import PlanarWL.PoleContacts

/-! Contactos exteriores de los haces dobles. En las secciones 5 y 6
la primera salida del haz tras borrar sus extremos da un contacto.
La coherencia traslada su existencia a todo intermedio. -/

namespace PlanarWL.Article

open scoped Classical
open PolyhedralPins Matrix
variable {B V : Type} [Fintype V] {G : Graph V} {K : SimpleGraph B} {k : ℕ}
variable (o : Occurrence G (subdivision K k)) (marks : o.matchesSubdivision o.marks)

def Occurrence.midVertex (w : K.edgeSet × Fin k) := o.vertex (.inr w)

include marks

theorem Occurrence.middle_at (w : K.edgeSet × Fin k) : o.marks.middle (profile G (o.midVertex w) (o.midVertex w)) :=
  (marks.2.1 _).mpr ⟨w,rfl⟩

theorem Occurrence.middle_off_corner (i : B) : ¬ o.marks.middle (profile G (o.corners i) (o.corners i)) := by
  rintro h
  obtain ⟨w,eq⟩ := (marks.2.1 _).mp h
  exact Sum.noConfusion (o.vertex.injective eq)

/-- La matriz de coeficientes de los clavos fija cada esquina de cualquier subdivisión. -/
theorem Occurrence.coefficients_at_corner (double : Bool) (t : ℝ) (i : B) (v : V) :
    coefficients G o.marks double t (o.corners i) v = indicator (o.corners i = v) := by
  classical
  have on : o.marks.corner (profile G (o.corners i) (o.corners i)) := (marks.1 _).mpr ⟨i,rfl⟩
  have off := o.middle_off_corner marks i
  have zero (u : V) : incidence G o.marks (o.corners i) u = 0 := by simp [incidence,indicator,off]
  have q (u : V) : (normalizeRows (outsideBundle G o.marks) * initial G o.marks) (o.corners i) u = 0 := by
    simp [Matrix.mul_apply,normalizeRows,outsideBundle,indicator,off]
  have diag : cornerDiag G o.marks (o.corners i) v = indicator (o.corners i = v) := by
    unfold cornerDiag
    by_cases eq : o.corners i = v
    · subst v; simp [on,indicator]
    · simp [eq,indicator]
  cases double <;> simp [coefficients,Matrix.sub_apply,zero,q,diag]

omit marks in
theorem Occurrence.mid_off (w : K.edgeSet × Fin k) (i : B) : o.midVertex w ≠ o.corners i :=
  fun eq => Sum.noConfusion (o.vertex.injective eq)

theorem Occurrence.subdivision_support : markedSet G o.marks.skeleton = Set.range o.vertex := by
  ext v
  change o.marks.corner _ ∨ o.marks.middle _ ↔ _
  rw [marks.1,marks.2.1]
  constructor
  · rintro (⟨i,h⟩ | ⟨w,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr w,h⟩
  · rintro ⟨i | w,h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨w,h⟩

theorem Occurrence.subdivision_fiber (u v : K.edgeSet × Fin k) :
    profile G (o.midVertex u) (o.midVertex u) = profile G (o.midVertex v) (o.midVertex v) := by
  let a := u.1.val.out.1
  let b := v.1.val.out.1
  have ha := Sym2.out_fst_mem u.1.val
  have hb := Sym2.out_fst_mem v.1.val
  have c := oriented_incidence_color o.marks.middle (o.middle_at marks u) (o.middle_off_corner marks b)
    ((marks.2.2 u a).mpr ha) ((marks.2.2 v b).mpr hb)
  exact profile_right_endpoint (profile_reverse c)

theorem Occurrence.incidence_ends (w : K.edgeSet × Fin k) {a b : B} (ends : w.1.val = s(a,b)) (z : V) :
    incidence G o.marks (o.midVertex w) z = indicator (z = o.corners a ∨ z = o.corners b) := by
  classical
  unfold incidence
  apply congrArg indicator
  apply propext
  rw [and_iff_right (o.middle_at marks w)]
  constructor
  · rintro ⟨h,inc⟩
    obtain ⟨i,rfl⟩ := (marks.1 _).mp h
    have member := (marks.2.2 w i).mp inc
    rw [ends,Sym2.mem_iff] at member
    exact member.imp (congrArg o.corners) (congrArg o.corners)
  · rintro (rfl | rfl)
    · exact ⟨(marks.1 _).mpr ⟨a,rfl⟩,(marks.2.2 w a).mpr (ends ▸ Sym2.mem_mk_left ..)⟩
    · exact ⟨(marks.1 _).mpr ⟨b,rfl⟩,(marks.2.2 w b).mpr (ends ▸ Sym2.mem_mk_right ..)⟩

private theorem bundle_product (w : K.edgeSet × Fin k) {a b : B} (ends : w.1.val = s(a,b)) (z : V) :
    let I := incidence G o.marks
    (I * Iᵀ) (o.midVertex w) z = I z (o.corners a) + I z (o.corners b) := by
  have ab := (show K.Adj a b from (show s(a,b) ∈ K.edgeSet from ends ▸ w.1.property)).ne
  let I := incidence G o.marks
  change (∑ v, I (o.midVertex w) v * I z v) = _
  rw [← Finset.sum_subset (Finset.subset_univ ({o.corners a,o.corners b} : Finset V)),Finset.sum_pair (o.corners.injective.ne ab)]
  · simp [I,o.incidence_ends marks w ends,indicator]
  · intro v _ away
    have h : ¬ (v = o.corners a ∨ v = o.corners b) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using away
    simp [I,o.incidence_ends marks w ends,indicator,h]

theorem Occurrence.same_bundle_iff (u v : K.edgeSet × Fin k) :
    let I := incidence G o.marks
    (I * Iᵀ) (o.midVertex u) (o.midVertex v) = 2 ↔ u.1 = v.1 := by
  obtain ⟨a,b,hab⟩ : ∃ a b, u.1.val = s(a,b) := Sym2.inductionOn u.1.val fun a b => ⟨a,b,rfl⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, v.1.val = s(i,j) := Sym2.inductionOn v.1.val fun i j => ⟨i,j,rfl⟩
  have ab := (show K.Adj a b from (show s(a,b) ∈ K.edgeSet from hab ▸ u.1.property)).ne
  dsimp only
  rw [bundle_product o marks u hab,o.incidence_ends marks v hij,o.incidence_ends marks v hij]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro eq
    have both : (a=i ∨ a=j) ∧ (b=i ∨ b=j) := by
      by_cases h : a=i ∨ a=j <;> by_cases g : b=i ∨ b=j <;> simp_all [indicator]
    exact Subtype.ext (Sym2.eq_of_ne_mem ab (hab ▸ Sym2.mem_mk_left ..) (hab ▸ Sym2.mem_mk_right ..)
      (hij ▸ Sym2.mem_iff.mpr both.1) (hij ▸ Sym2.mem_iff.mpr both.2))
  · intro same
    have eq := (congrArg Subtype.val same).trans hij
    have both : a ∈ s(i,j) ∧ b ∈ s(i,j) := ⟨eq ▸ hab.symm ▸ Sym2.mem_mk_left ..,eq ▸ hab.symm ▸ Sym2.mem_mk_right ..⟩
    norm_num [indicator,Sym2.mem_iff.mp both.1,Sym2.mem_iff.mp both.2]

variable [Fintype B]

/-- Tras borrar a y b, la traza sigue conexa. En un camino hasta una
tercera esquina tiene que haber una arista que salga del conjunto de gemelos. -/
theorem Occurrence.outsideBundle_positive (size : 3 ≤ Fintype.card B) (three : ThreeConnected G.graph)
    (w : K.edgeSet × Fin k) : 0 < ∑ z, outsideBundle G o.marks (o.midVertex w) z := by
  classical
  obtain ⟨a,b,ends⟩ : ∃ a b, w.1.val = s(a,b) := Sym2.inductionOn w.1.val fun a b => ⟨a,b,rfl⟩
  have ab := (show K.Adj a b from (show s(a,b) ∈ K.edgeSet from ends ▸ w.1.property)).ne
  obtain ⟨c,hc⟩ : ∃ c : B, c ∉ ({a,b} : Finset B) := by
    apply not_forall.mp
    intro h
    have bound := Finset.card_le_card (show (Finset.univ : Finset B) ⊆ {a,b} from fun z _ => h z)
    rw [Finset.card_univ,Finset.card_pair ab] at bound
    omega
  let F := markedSet G o.marks.skeleton
  let D : Finset V := {o.corners a,o.corners b}
  let A := {z : V // z ∈ F ∧ z ∉ D}
  let J : SimpleGraph A := ⟨fun x y => SkeletonContact G.graph F x y,fun _ _ h => h.symm,fun _ h => h.2.2.1 rfl⟩
  have con : J.Preconnected := preconnected_contact_trace G.graph F (↑D)
    (three.2 D (by simp [D,o.corners.injective.ne ab]))
  let start : A := ⟨o.midVertex w,Or.inr (o.middle_at marks _),by simp [D,o.mid_off]⟩
  let finish : A := ⟨o.corners c,Or.inl ((marks.1 _).mpr ⟨c,rfl⟩),by simpa [D] using hc⟩
  let bundle (x : A) := ∃ v : K.edgeSet × Fin k, v.1 = w.1 ∧ o.midVertex v = x.val
  have first : bundle start := ⟨w,rfl,rfl⟩
  have last : ¬ bundle finish := fun ⟨v,_,eq⟩ => o.mid_off v c eq
  obtain ⟨x,y,hx,hy,link⟩ : ∃ x y : A, bundle x ∧ ¬ bundle y ∧ J.Adj x y := by
    apply Classical.byContradiction
    intro noExit
    have keep {z : A} (path : Relation.ReflTransGen J.Adj start z) : bundle z := by
      induction path with
      | refl => exact first
      | tail _ edge ih => exact Classical.byContradiction fun off => noExit ⟨_,_,ih,off,edge⟩
    exact last (keep ((J.reachable_iff_reflTransGen _ _).mp (con start finish)))
  obtain ⟨u,same,xu⟩ := hx
  have contact : SkeletonContact G.graph F (o.midVertex u) y := xu ▸ link
  have outside : ¬ (y.val = o.corners a ∨ y.val = o.corners b) := by simpa [D] using y.property.2
  let I := incidence G o.marks
  have val : I (o.midVertex u) y = 0 := by
    rw [show I _ _ = _ from o.incidence_ends marks u ((congrArg Subtype.val same).trans ends) y]
    simp [indicator,outside]
  have diff : (I * Iᵀ) (o.midVertex u) y ≠ 2 := by
    obtain ⟨i | v,h⟩ := (o.subdivision_support marks ▸ y.property.1 : y.val ∈ Set.range o.vertex)
    · change o.corners i = y.val at h
      rw [← h,bundle_product o marks u ((congrArg Subtype.val same).trans ends)]
      simp [I,incidence,indicator,o.middle_off_corner marks i]
    · change o.midVertex v = y.val at h
      rw [← h]
      exact fun eq => hy ⟨v,((o.same_bundle_iff marks u v).mp eq).symm.trans same,h⟩
  have pos := outsideBundle_row_pos (o.middle_at marks u) contact val diff
  obtain ⟨p,hp⟩ := match_witnesses (o.subdivision_fiber marks u w)
  have coherent := outsideBundle_agrees G G o.marks
  have equal := Fintype.sum_equiv p _ _ (fun z => coherent (hp z).1)
  exact equal ▸ pos

theorem Occurrence.outsideBundle_normalized (size : 3 ≤ Fintype.card B) (three : ThreeConnected G.graph)
    (w : K.edgeSet × Fin k) : ∑ z, normalizeRows (outsideBundle G o.marks) (o.midVertex w) z = 1 :=
  normalizeRows_unit (o.outsideBundle_positive marks size three w)

end PlanarWL.Article
