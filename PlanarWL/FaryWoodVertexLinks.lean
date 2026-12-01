import PlanarWL.FaryWoodFaces
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Las caras orientadas inducen una permutación de los vecinos de cada
vértice. Al contraer se suprime una entrada en cada una de las dos listas
y se empalman por los vecinos comunes. La conectividad de cada enlace se
expresa por constancia de funciones a lo largo de sus caras. -/

namespace PlanarWL.Tutte.Fary.Wood.TriangleFaces

open Set Function
noncomputable section
variable {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph (X ⊕ Bool)}

private def next (T : TriangleFaces G) (s : V) (i : G.neighborSet s) : G.neighborSet s :=
  let f := (T.incident i.property).choose_spec.1
  ⟨_,(T.side (T.cycle (T.cycle f))).symm⟩

private theorem next_face (T : TriangleFaces G) (s : V) (i : G.neighborSet s) :
    T.Face s i (next T s i) := (T.incident i.property).choose_spec.1

def rotation (T : TriangleFaces G) (s : V) : Equiv.Perm (G.neighborSet s) where
  toFun := next T s
  invFun := next T.reverse s
  left_inv i := Subtype.ext (T.reverse.unique (next_face _ _ _) (T.cycle (T.cycle (next_face T s i))))
  right_inv i := Subtype.ext (T.unique (next_face _ _ _) (T.cycle (next_face T.reverse s i)))

theorem rotation_face (T : TriangleFaces G) (s : V) (i : G.neighborSet s) :
    T.Face s i (T.rotation s i) := next_face T s i

/-- Una sola vuelta de caras alrededor de cada vértice. -/
def ConnectedLinks (T : TriangleFaces G) : Prop :=
  ∀ s (f : V → ℤ), (∀ i j, T.Face s i j → f i=f j) →
    ∀ i j, G.Adj s i → G.Adj s j → f i=f j

private theorem on_neighbors (T : TriangleFaces G) (links : T.ConnectedLinks) (s : V)
    (f : G.neighborSet s → ℤ) (inv : ∀ i, f i=f (T.rotation s i)) (i j : G.neighborSet s) : f i=f j := by
  classical
  let g (v : V) := if e : G.Adj s v then f ⟨v,e⟩ else 0
  have value (v : G.neighborSet s) : g v=f v := by simp only [g,dif_pos (show G.Adj s v from v.property)]
  have equal := links s g (fun a b face => by
    let A : G.neighborSet s := ⟨a,T.side face⟩
    let B : G.neighborSet s := ⟨b,(T.side (T.cycle (T.cycle face))).symm⟩
    have eq : T.rotation s A = B := Subtype.ext (T.unique (T.rotation_face s A) face)
    exact (value A).trans ((inv A).trans (eq ▸ (value B).symm))) _ _ i.property j.property
  exact (value i).symm.trans (equal.trans (value j))

/-- Al borrar un punto de un ciclo finito, las igualdades en las aristas
restantes identifican también los valores del sucesor y del predecesor. -/
private theorem skip_point {I : Type*} [Finite I] (e : Equiv.Perm I) (r : I) (f : I → ℤ)
    (h : ∀ i, i≠r → e i≠r → f i=f (e i)) : f (e r)=f (e.symm r) := by
  classical
  letI := Fintype.ofFinite I
  by_cases fixed : e r=r
  · have prev : e.symm r=r := e.symm_apply_eq.mpr fixed.symm
    rw [fixed,prev]
  let b := e.symm r
  have br : b ≠ r := fun eq => fixed (e.symm_apply_eq.mp eq).symm
  have changeAt (i : I) : f (e i)-f i =
      (if i=r then f (e r)-f r else 0) + (if i=b then f r-f b else 0) := by
    by_cases ir : i=r
    · subst i; simp [br.symm]
    by_cases ib : i=b
    · subst i; simp [b,ir]
    have er : e i≠r := fun eq => ib (e.apply_eq_iff_eq_symm_apply.mp eq)
    simp [ir,ib,h i ir er]
  have sum : (∑ i, (f (e i)-f i)) = 0 := by
    rw [Finset.sum_sub_distrib,Fintype.sum_equiv e (fun i => f (e i)) f (fun _ => rfl),sub_self]
  rw [Finset.sum_congr rfl (fun x _ => changeAt x),Finset.sum_add_distrib] at sum
  simp at sum
  change f (e r) = f b; omega

/-- Al quitar una dirección de un enlace conexo, la cadena abierta
de los demás vecinos queda conexa. -/
theorem link_without_vertex [Finite V] (T : TriangleFaces G) (links : T.ConnectedLinks) {s r : V}
    (sr : G.Adj s r) (f : V → ℤ) (inv : ∀ i j, T.Face s i j → i≠r → j≠r → f i=f j)
    {i j : V} (si : G.Adj s i) (sj : G.Adj s j) (ir : i≠r) (jr : j≠r) : f i=f j := by
  classical
  let e := T.rotation s
  let k : G.neighborSet s := ⟨r,sr⟩
  let g (x : G.neighborSet s) := f x
  have same (x : G.neighborSet s) (xk : x≠k) (nk : e x≠k) : g x=g (e x) :=
    inv _ _ (T.rotation_face s x) (fun eq => xk (Subtype.ext eq)) (fun eq => nk (Subtype.ext eq))
  have bridge := skip_point e k g same
  let fix (x : G.neighborSet s) := if x=k then g (e k) else g x
  have step (x : G.neighborSet s) : fix x=fix (e x) := by
    by_cases xk : x=k
    · subst x; simp [fix]
    by_cases nk : e x=k
    · have eq := e.apply_eq_iff_eq_symm_apply.mp nk
      simp only [fix,if_neg xk,if_pos nk]; exact eq ▸ bridge.symm
    · simpa [fix,xk,nk] using same x xk nk
  have all := on_neighbors T links s fix step ⟨i,si⟩ ⟨j,sj⟩
  simpa [fix,k,g,ir,jr] using all

private theorem lift_at {i : X} {j : Option X} (edge : (contractGraph H).Adj (some i) j) :
    ∃ x, H.Adj (.inl i) x ∧ collapse x=j := by
  obtain ⟨_,x,y,e,hx,hy⟩ := edge
  have eq : x=.inl i := by cases x <;> simp_all [collapse]
  exact ⟨y,eq ▸ e,hy⟩

/-- Los enlaces del grafo contraído siguen siendo conexos. -/
theorem contract_links [Finite X] (T : TriangleFaces H) {u v : X} (cond : T.LinkCondition u v)
    (links : T.ConnectedLinks) : (T.contract cond).ConnectedLinks := by
  intro s f same i j si sj
  cases s with
  | some a =>
    obtain ⟨x,e,hx⟩ := lift_at si
    obtain ⟨y,d,hy⟩ := lift_at sj
    rw [←hx,←hy]
    apply links (.inl a) (f ∘ collapse) _ x y e d
    intro l r face
    by_cases lr : collapse l=collapse r
    · exact congrArg f lr
    have away {z : X ⊕ Bool} (nz : Sum.inl a≠z) : some a ≠ collapse z := by
      rcases z with z|z <;> simp_all [collapse]
    have ds := T.distinct face
    exact same _ _ ⟨away ds.1,lr,(away ds.2.2.symm).symm,_,_,_,face,rfl,rfl,rfl⟩
  | none =>
    have both (b : Bool) : H.Adj (.inr b) (.inl u) := by
      cases b
      · exact (T.side (T.cycle (T.cycle cond.left))).symm
      · exact T.side (T.cycle cond.left)
    have all (b : Bool) (z : X) (edge : H.Adj (.inr b) (.inl z)) : f (some z)=f (some u) := by
      have adj : H.Adj (.inr b) (.inr (!b)) := by cases b <;> first | exact T.side cond.left | exact (T.side cond.left).symm
      apply T.link_without_vertex links adj (f ∘ collapse) _ edge (both b) (by simp) (by simp)
      intro l r face ln rn
      have ds := T.distinct face
      have ord {w : X ⊕ Bool} (bw : Sum.inr b≠w) (other : w≠.inr (!b)) : ∃ i, w=.inl i := by
        rcases w with w|(_|_) <;> cases b <;> simp_all
      obtain ⟨l,rfl⟩ := ord ds.1 ln
      obtain ⟨r,rfl⟩ := ord ds.2.2.symm rn
      exact same _ _ ⟨by simp [collapse],by simpa [collapse] using ds.2.1,by simp [collapse],_,_,_,face,rfl,rfl,rfl⟩
    have lift {z : Option X} (e : (contractGraph H).Adj none z) : f z=f (some u) := by
      cases z with
      | none => exact False.elim (e.ne rfl)
      | some x =>
        obtain ⟨_,a,b,ab,ha,hb⟩ := e
        have eb : b=.inl x := by cases b <;> simp_all only [collapse,Option.some.injEq,Sum.inl.injEq,reduceCtorEq]
        subst b
        cases a with
        | inl _ => cases ha
        | inr s => exact all s x ab
    exact (lift si).trans (lift sj).symm

/-- Enumeración de los vecinos por vueltas sucesivas, con longitud
igual al período mínimo e índices sin repeticiones. -/
theorem link_cycle [Finite V] (T : TriangleFaces G) (links : T.ConnectedLinks) {s t : V} (st : G.Adj s t) :
    ∃ n : ℕ, ∃ _hn : NeZero n, ∃ c : ZMod n ↪ V,
      (∀ x, G.Adj s x ↔ x ∈ range c) ∧ ∀ i, T.Face s (c i) (c (i+1)) := by
  classical
  let e := T.rotation s
  let start : G.neighborSet s := ⟨t,st⟩
  let n := minimalPeriod e start
  have npos : 0<n := minimalPeriod_pos_of_mem_periodicPts (e.injective.mem_periodicPts start)
  letI : NeZero n := ⟨npos.ne'⟩
  let c (i : ZMod n) : G.neighborSet s := e^[i.val] start
  have inj : Injective c := fun i j eq => ZMod.val_injective n
    (iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j) eq)
  have step (i : ZMod n) : c (i+1)=e (c i) := by
    have val : (i+1).val=(i.val+1)%n := by
      rw [←show ((i.val+1 : ℕ) : ZMod n)=i+1 by simp,ZMod.val_natCast]
    change e^[(i+1).val] start=_
    rw [val,iterate_mod_minimalPeriod_eq,iterate_succ_apply']
  have surj : Surjective c := by
    let f (y : G.neighborSet s) : ℤ := if y∈range c then 1 else 0
    have reach (i : G.neighborSet s) : e i ∈ range c ↔ i ∈ range c := by
      constructor
      · rintro ⟨j,eq⟩
        exact ⟨j-1,e.injective (by rw [←step,sub_add_cancel,eq])⟩
      · rintro ⟨j,rfl⟩; exact ⟨j+1,step j⟩
    intro x
    have value := on_neighbors T links s f (fun i => by change f i=f (e i); simp only [f,reach]) x (c 0)
    exact Classical.byContradiction (fun (no : x ∉ range c) => by
      simp only [f,if_neg no,if_pos (mem_range_self (0 : ZMod n))] at value; omega)
  refine ⟨n,inferInstance,⟨fun i => (c i).val,Subtype.val_injective.comp inj⟩,?_,?_⟩
  · intro x
    exact ⟨fun edge => by obtain ⟨i,h⟩ := surj ⟨x,edge⟩; exact ⟨i,congrArg Subtype.val h⟩,
      fun ⟨i,eq⟩ => eq ▸ (c i).property⟩
  · intro i
    change T.Face s (c i) (c (i+1))
    rw [step]; exact T.rotation_face s _

end
end PlanarWL.Tutte.Fary.Wood.TriangleFaces
