import PlanarWL.RingFacialSide
import PlanarWL.FacialPaths

/-! No alternación de las clases de contacto en las caras del anillo.
La única separación topológica usada aquí se enuncia para caminos de un
grafo plano arbitrario en un disco. -/

namespace PlanarWL.Article

open scoped Classical
variable {n : ℕ} [NeZero n]

theorem RingBoundaryMap.common_face_unique (m : RingBoundaryMap n) (size : 3 ≤ n)
    {f g : Fin (n+2)} {a b : ZMod n × Bool} (diff : a.1≠b.1)
    (fa : (m.face f).Uses a) (fb : (m.face f).Uses b) (ga : (m.face g).Uses a) (gb : (m.face g).Uses b) : f=g := by
  obtain ⟨face,mid,_,large,_,uses⟩ := m.number_sides size
  have long {f} (ha : (m.face f).Uses a) (hb : (m.face f).Uses b) : 3 ≤ (m.face f).length := by
    rcases (m.face f).lens_or_global size with ⟨_,i,only⟩|⟨h,_⟩
    · exact (diff (((only _).mp ha).trans ((only _).mp hb).symm)).elim
    · exact h.symm ▸ size
  obtain ⟨s,rfl⟩ := large f (long fa fb)
  obtain ⟨t,rfl⟩ := large g (long ga gb)
  obtain ⟨i,hi⟩ := (uses s a).mp fa
  obtain ⟨j,hj⟩ := (uses t a).mp ga
  exact congrArg face (congrArg Prod.fst (mid.injective (hi.trans hj.symm)))

variable {V : Type} [Fintype V] {G : Graph V}
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)} {size : 3 ≤ n}

/-- Se eliminan las ramas y los intermedios que están fuera del contorno.
Cada contacto se realiza en la cara única que contiene sus dos clavos. A la
inversa, las visitas sucesivas a clavos de un camino dan contactos. -/
noncomputable def RingRegions.incidence_of_disk_paths (r : RingRegions o size) (crossing : Tutte.AlternatingDiskPaths)
    (side : ∀ f (long : 3 ≤ (r.map.face f).length), r.IsFacialSide long) : RingFaceIncidence o size := by
  refine ⟨r,?_⟩
  intro f long lane index used a b c d ab bc cd ac bd
  let F := markedSet G o.marks.skeleton
  let pos := fun w : ZMod n × Bool => o.midVertex (ringLane size w)
  let D := F \ Set.range (fun i => pos (lane i))
  let S := Set.range o.vertex
  let R := r.region f
  let J := Tutte.regionGraph G.graph r.p D R
  have support : F=S := o.subdivision_support (ring_marks n size o)
  have particular (i) : lane i=(i,r.laneAt long i) := by
    have x := used i
    have form : lane i=(i,(lane i).2) := Prod.ext (index i) rfl
    rw [form] at x
    exact Prod.ext (index i) ((((r.map.face f).global long).2 i).unique x (r.usesLane long i))
  have enumerates {w} (hw : (r.map.face f).Uses w) : lane w.1=w := by
    obtain ⟨i,b⟩ := w
    exact (particular i).trans (Prod.ext rfl ((((r.map.face f).global long).2 i).unique (r.usesLane long i) hw))
  have alive (i) : pos (lane i) ∉ D := fun h => h.2 ⟨i,rfl⟩
  let pin (i) : {v // v ∉ D} := ⟨pos (lane i),alive i⟩
  have incl : D ⊆ S := fun _ h => support ▸ h.1
  have pathOfLink {u v} (link : r.bridge f u v) : J.Reachable (pin u.1) (pin v.1) := by
    have hu := enumerates link.2.1
    have hv := enumerates link.2.2.1
    let xu : {v // v ∉ D} := ⟨pos u,hu ▸ alive u.1⟩
    let xv : {v // v ∉ D} := ⟨pos v,hv ▸ alive v.1⟩
    have contact : SkeletonContact G.graph S (pos u) (pos v) := support ▸ link.1
    have possible : J.Reachable xu xv := by
      apply r.embedded.contact_within D incl xu.property xv.property (show ¬(subdivision (SimpleGraph.cycleGraph n) 2).Adj
        (.inr (ringLane size u)) (.inr (ringLane size v)) from id) contact
      intro z off one two
      obtain ⟨g,whereG⟩ := r.complete z off
      rw [whereG] at one two ⊢
      exact congrArg r.region (r.map.common_face_unique size link.2.2.2 ((r.atMiddle _ _).mp one)
        ((r.atMiddle _ _).mp two) link.2.1 link.2.2.1)
    exact (show pin u.1=xu from Subtype.ext (congrArg pos hu)).symm ▸
      (show pin v.1=xv from Subtype.ext (congrArg pos hv)).symm ▸ possible
  have drawPath {i j} (chain : Relation.ReflTransGen (r.bridge f) (lane i) (lane j)) : J.Reachable (pin i) (pin j) := by
    have lift {x y} (h : Relation.ReflTransGen (r.bridge f) x y) : J.Reachable (pin x.1) (pin y.1) := by
      induction h with
      | refl => exact .refl _
      | tail _ link ih => exact ih.trans (pathOfLink link)
    simpa only [index] using lift chain
  obtain ⟨z,off,_,same⟩ := side f long
  let rim := r.rim long
  let poly := r.p ∘ rim
  have polygon : Drawing (Tutte.polygonGraph (n*2)) poly := by
    apply Tutte.restrict_drawing rim _ r.draw
    rintro i j ⟨_,h|h⟩
    · exact h ▸ r.rim_edge long i
    · exact h ▸ (r.rim_edge long j).symm
  let slot (i) := (ringFaceSlots n).symm (true,i)
  have asc {i j : ZMod n} (ij : i.val<j.val) : (slot i).val<(slot j).val := by
    simp only [slot,ringFaceSlots_middle_val]; omega
  have atPin (i) : r.p (pin i)=poly (slot i) := by
    change r.p (pos (lane i))=r.p (r.rim long (slot i))
    rw [r.rim_middle,particular]
  have inside : ∀ x y, J.Adj x y → openSegment ℝ (r.p x.val) (r.p y.val) ⊆
      connectedComponentIn (Tutte.boundaryTrace poly id)ᶜ z := fun _ _ h => same ▸ h.2
  have outside : z ∉ Tutte.boundaryTrace poly id :=
    fun on => off (r.rim_trace_subset long on)
  have drawn : Drawing J (fun x => r.p x.val) :=
    Tutte.restrict_drawing (G := J) ⟨Subtype.val,Subtype.val_injective⟩ (fun h => h.1) r.draw
  have meets := crossing (by omega : 3 ≤ n*2) poly polygon z outside J _ drawn inside _ _ _ _
    (asc ab) (asc bc) (asc cd) _ _ _ _ (atPin a) (atPin b) (atPin c) (atPin d) (drawPath ac) (drawPath bd)
  let A := {v : V // v ∈ F ∧ v ∉ D}
  let entry (i) : A := ⟨pos (lane i),support.symm ▸ (show pos (lane i) ∈ S from ⟨_,rfl⟩),alive i⟩
  let project : J →g G.graph.induce Dᶜ := ⟨id,fun h => h.1⟩
  have trace := reachable_contact_trace G.graph F D (entry a) (entry b) (meets.map project)
  have name (x : A) : ∃ i, pos (lane i)=x.val := by
    by_contra none
    exact x.property.2 ⟨x.property.1,none⟩
  let pick (x : A) := (name x).choose
  have value (x : A) : pos (lane (pick x))=x.val := (name x).choose_spec
  have inject : Function.Injective pos := fun _ _ h => (ringLane size).injective (Sum.inr.inj (o.vertex.injective h))
  have canonical (i) : lane (pick (entry i))=lane i := inject (value _)
  have step (x y : A) (h : SkeletonContact G.graph F x.val y.val) : r.bridge f (lane (pick x)) (lane (pick y)) := by
    refine ⟨?_,used _,used _,?_⟩
    · change SkeletonContact G.graph F (pos (lane (pick x))) (pos (lane (pick y)))
      rwa [value,value]
    rw [index,index]
    exact fun eq => h.2.2.1 ((value x).symm.trans ((congrArg (fun i => pos (lane i)) eq).trans (value y)))
  simpa only [canonical] using trace.lift (fun x => lane (pick x)) (fun {x y} h => step x y h)

end PlanarWL.Article
