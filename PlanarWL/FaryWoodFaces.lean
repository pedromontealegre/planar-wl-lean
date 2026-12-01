import PlanarWL.FaryWoodSplit

/-! Contracción de las caras triangulares orientadas de Wood. Cada arista
dirigida tiene una tercera esquina única a su izquierda. Al contraer una
arista se eliminan sus dos caras incidentes. Las restantes conservan sus
tres esquinas y determinan las caras del cociente simple. -/

namespace PlanarWL.Tutte.Fary.Wood

/-- Incidencias orientadas de una triangulación. Las rotaciones de una
terna describen la misma cara. Se permiten las dos orientaciones del
mismo triángulo para el caso base de tres vértices. -/
structure TriangleFaces {V : Type*} (G : SimpleGraph V) where
  Face : V → V → V → Prop
  side : ∀ {a b c}, Face a b c → G.Adj a b
  cycle : ∀ {a b c}, Face a b c → Face b c a
  incident : ∀ {a b}, G.Adj a b → ∃! c, Face a b c

namespace TriangleFaces

variable {V X : Type*} {H : SimpleGraph V} {G : SimpleGraph (X ⊕ Bool)}

theorem unique (T : TriangleFaces H) {a b c d} (h : T.Face a b c) (k : T.Face a b d) : c=d :=
  (T.incident (T.side h)).unique h k

theorem distinct (T : TriangleFaces H) {a b c} (h : T.Face a b c) : a≠b ∧ b≠c ∧ c≠a :=
  ⟨(T.side h).ne,(T.side (T.cycle h)).ne,(T.side (T.cycle (T.cycle h))).ne⟩

/-- Las dos caras incidentes contienen todos los vecinos comunes. -/
structure LinkCondition (T : TriangleFaces G) (u v : X) : Prop where
  distinct : u ≠ v
  left : T.Face (.inr false) (.inr true) (.inl u)
  right : T.Face (.inr true) (.inr false) (.inl v)
  common : ∀ i, G.Adj (.inr false) (.inl i) → G.Adj (.inr true) (.inl i) → i=u ∨ i=v

/-- Una cara sobrevive si sus tres imágenes son distintas. -/
def Projected (T : TriangleFaces G) (a b c : Option X) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ∃ i j k, T.Face i j k ∧ collapse i=a ∧ collapse j=b ∧ collapse k=c

private theorem projected_cycle {T : TriangleFaces G} {a b c} (h : T.Projected a b c) : T.Projected b c a := by
  obtain ⟨ab,bc,ca,i,j,k,f,hi,hj,hk⟩ := h
  exact ⟨bc,ca,ab,j,k,i,T.cycle f,hj,hk,hi⟩

theorem ordinary_lift {z : X ⊕ Bool} {i : X} (eq : collapse z=some i) : z=.inl i := by
  cases z <;> simp_all [collapse]

private theorem center_lift {z : X ⊕ Bool} (eq : collapse z=none) : ∃ b : Bool, z=.inr b := by
  cases z <;> simp_all [collapse]

private theorem from_face (T : TriangleFaces G) {a b c} (f : T.Face a b c)
    (ab : collapse a ≠ collapse b) (bc : collapse b ≠ collapse c) (ca : collapse c ≠ collapse a) :
    T.Projected (collapse a) (collapse b) (collapse c) := ⟨ab,bc,ca,_,_,_,f,rfl,rfl,rfl⟩

theorem ordinary_edge {a b : X} (e : (contractGraph G).Adj (some a) (some b)) :
    G.Adj (.inl a) (.inl b) := by
  obtain ⟨_,i,j,edge,hi,hj⟩ := e
  simpa only [ordinary_lift hi,ordinary_lift hj] using edge

theorem center_edge {i : X} (e : (contractGraph G).Adj none (some i)) :
    ∃ b : Bool, G.Adj (.inr b) (.inl i) := by
  obtain ⟨_,j,k,edge,hj,hk⟩ := e
  obtain ⟨b,rfl⟩ := center_lift hj
  exact ⟨b,ordinary_lift hk ▸ edge⟩

theorem third_off_center (T : TriangleFaces G) {b : Bool} {i : X} {k : X ⊕ Bool}
    (f : T.Face (.inr b) (.inl i) k) (no : ¬ T.Face (.inr b) (.inl i) (.inr (!b))) :
    ∃ j : X, k=.inl j := by
  rcases k with j|a
  · exact ⟨j,rfl⟩
  · cases a <;> cases b <;> first | exact False.elim (no f) | exact False.elim ((T.distinct f).2.2 rfl)

private theorem entering (T : TriangleFaces G) {u v : X} (h : T.LinkCondition u v) (i : X)
    (e : (contractGraph G).Adj none (some i)) :
    ∃! c, T.Projected none (some i) c := by
  obtain ⟨b,edge⟩ := center_edge e
  have lift (s : Bool) (es : G.Adj (.inr s) (.inl i)) (keep : ¬ T.Face (.inr s) (.inl i) (.inr (!s)))
      (other : ∀ j : X, ¬ T.Face (.inr (!s)) (.inl i) (.inl j)) : ∃! c, T.Projected none (some i) c := by
    obtain ⟨k,f,_⟩ := T.incident es
    obtain ⟨j,rfl⟩ := third_off_center T f keep
    have ij : i ≠ j := fun eq => (T.distinct f).2.1 (congrArg Sum.inl eq)
    refine ⟨some j,T.from_face f (by simp [collapse]) (by simpa [collapse] using ij) (by simp [collapse]),?_⟩
    rintro c ⟨_,_,ne,x,y,z,g,hx,hy,hz⟩
    obtain ⟨t,rfl⟩ := center_lift hx
    have ey := ordinary_lift hy
    subst y
    rcases z with a|k
    · by_cases ts : t=s
      · subst t; exact hz.symm.trans (congrArg (fun w : X ⊕ Bool => collapse w) (T.unique g f))
      · have t' : t = !s := by cases t <;> cases s <;> simp_all
        exact False.elim (other a (t' ▸ g))
    · exact False.elim (ne hz.symm)
  have leftBad : T.Face (.inr false) (.inl v) (.inr true) := T.cycle h.right
  have rightBad : T.Face (.inr true) (.inl u) (.inr false) := T.cycle h.left
  by_cases iu : i=u
  · subst i
    apply lift false (T.side (T.cycle (T.cycle h.left))).symm
    · intro f
      exact h.distinct (Sum.inl.inj (T.unique (T.cycle (T.cycle f)) h.right))
    · intro j f
      exact Sum.inl_ne_inr (T.unique f rightBad)
  by_cases iv : i=v
  · subst i
    apply lift true (T.side (T.cycle (T.cycle h.right))).symm
    · intro f
      exact h.distinct (Sum.inl.inj (T.unique h.left (T.cycle (T.cycle f))))
    · intro j f
      exact Sum.inl_ne_inr (T.unique f leftBad)
  have only : ¬G.Adj (.inr (!b)) (.inl i) := by
    intro both
    have equal : i=u ∨ i=v := by cases b <;> first | exact h.common i edge both | exact h.common i both edge
    exact equal.elim iu iv
  apply lift b edge
  · intro f; exact only (T.side (T.cycle f)).symm
  · intro j f; exact only (T.side f)

/-- Invertir la orientación permite tratar la llegada al centro con el
mismo cálculo que la salida. -/
def reverse (T : TriangleFaces H) : TriangleFaces H where
  Face a b c := T.Face b a c
  side h := (T.side h).symm
  cycle h := T.cycle (T.cycle h)
  incident e := T.incident e.symm

private theorem reverse_projected (T : TriangleFaces G) {a b c} :
    T.reverse.Projected a b c ↔ T.Projected b a c := by
  constructor <;> rintro ⟨ab,bc,ca,i,j,k,f,hi,hj,hk⟩ <;>
    exact ⟨ab.symm,ca.symm,bc.symm,j,i,k,f,hj,hi,hk⟩

/-- Contracción de Wood en el mapa triangular. La unicidad de la cara
a la izquierda de cada arista dirigida se conserva en el grafo simple. -/
def contract (T : TriangleFaces G) {u v : X} (h : T.LinkCondition u v) : TriangleFaces (contractGraph G) where
  Face := T.Projected
  side := by
    rintro a b c ⟨ab,_,_,i,j,k,f,hi,hj,_⟩
    exact ⟨ab,i,j,T.side f,hi,hj⟩
  cycle := projected_cycle
  incident := by
    intro a b e
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (e.ne rfl)
      | some i => exact entering T h i e
    | some i =>
      cases b with
      | none =>
        have rev : T.reverse.LinkCondition v u := ⟨h.distinct.symm,h.right,h.left,fun i l r => (h.common i l r).symm⟩
        obtain ⟨k,f,only⟩ := entering T.reverse rev i e.symm
        exact ⟨k,(reverse_projected T).mp f,fun j g => only j ((reverse_projected T).mpr g)⟩
      | some j =>
        obtain ⟨k,f,_⟩ := T.incident (ordinary_edge e)
        have jk : some j ≠ collapse k := fun eq => (T.distinct f).2.1 (ordinary_lift eq.symm).symm
        have ki : collapse k ≠ some i := fun eq => (T.distinct f).2.2 (ordinary_lift eq)
        refine ⟨collapse k,T.from_face f e.ne jk ki,?_⟩
        rintro c ⟨_,_,_,a,b,z,g,ha,hb,hz⟩
        have ea := ordinary_lift ha
        have eb := ordinary_lift hb
        subst a; subst b
        exact hz.symm.trans (congrArg collapse (T.unique g f))

end TriangleFaces
end PlanarWL.Tutte.Fary.Wood
