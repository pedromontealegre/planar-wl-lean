import PlanarWL.RingFaceCount
import PlanarWL.RingPlaneDisks
import PlanarWL.SkeletonRegions

/-! Recuperación de los contornos coherentes a partir de la asignación
geométrica de los puentes del esqueleto a las caras. -/

namespace PlanarWL.Article

open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]
variable {o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)}

noncomputable def ringLane (size : 3 ≤ n) : ZMod n × Bool ≃ (SimpleGraph.cycleGraph n).edgeSet × Fin 2 := by
  let f := (ZMod.finEquiv n).symm
  let edge (i : ZMod n) : (SimpleGraph.cycleGraph n).edgeSet := ⟨s(f i,f (i+1)),
    ((cycle_neighbors_mod size i (i+1)).mpr (Or.inr rfl)).symm⟩
  have inject : Function.Injective edge := by
    intro i j same
    have eq : s(f i,f (i+1)) = s(f j,f (j+1)) := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨h,k⟩
    · exact f.injective h
    · have a := f.injective h
      have b := f.injective k
      exact (prev_ne_next size j (by linear_combination a-b)).elim
  have surj : Function.Surjective edge := by
    intro e
    obtain ⟨a,b,h⟩ : ∃ a b, e.val = s(a,b) := Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
    have adj : (SimpleGraph.cycleGraph n).Adj a b := (show s(a,b) ∈ (SimpleGraph.cycleGraph n).edgeSet from h ▸ e.property)
    let x := f.symm a
    let y := f.symm b
    have next : y=x-1 ∨ y=x+1 := (cycle_neighbors_mod size x y).mp (by simpa [f,x,y] using adj.symm)
    rcases next with prev | next
    · refine ⟨y,Subtype.ext ?_⟩
      change s(f y,f (y+1))=e.val
      have back : y+1=x := by rw [prev,sub_add_cancel]
      simp [h,back,x,y,Sym2.eq_swap]
    · refine ⟨x,Subtype.ext ?_⟩
      change s(f x,f (x+1))=e.val
      simp [h,← next,x,y]
  exact (Equiv.ofBijective edge ⟨inject,surj⟩).prodCongr finTwoEquiv.symm

theorem ringLane_ends (size : 3 ≤ n) (u : ZMod n × Bool) :
    ((ringLane size u).1).val = s((ZMod.finEquiv n).symm u.1,(ZMod.finEquiv n).symm (u.1+1)) := rfl

theorem RingContours.lane_index {size : 3 ≤ n} (d : RingContours o) {s i a}
    (same : d.mid (s,i)=ringLane size a) : i=a.1 := by
  let f := (ZMod.finEquiv n).symm
  have e : s(f i,f (i+1)) = s(f a.1,f (a.1+1)) :=
    (d.endpoints s i).symm.trans ((congrArg (fun u : (SimpleGraph.cycleGraph n).edgeSet × Fin 2 => u.1.val) same).trans (ringLane_ends size a))
  rcases Sym2.eq_iff.mp e with ⟨h,_⟩|⟨h,k⟩
  · exact f.injective h
  · have x := f.injective h
    have y := f.injective k
    exact (prev_ne_next size a.1 (by linear_combination x-y)).elim

noncomputable abbrev ringTrace (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)) (p : V → ℝ × ℝ) :=
  Tutte.drawingTrace (subdivision (SimpleGraph.cycleGraph n) 2) (p ∘ o.vertex)

/-- La descomposición en caras de la traza rectilínea del esqueleto. Una
frontera indica exactamente las esquinas y los intermedios de su contorno. -/
structure RingRegions (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)) (size : 3 ≤ n) where
  map : RingBoundaryMap n
  p : V → ℝ × ℝ
  draw : Drawing G.graph p
  region : Fin (n+2) → Set (ℝ × ℝ)
  complete : ∀ z ∉ ringTrace o p, ∃ f, connectedComponentIn (ringTrace o p)ᶜ z = region f
  atMiddle : ∀ f a, p (o.midVertex (ringLane size a)) ∈ frontier (region f) ↔ (map.face f).Uses a
  atCorner : ∀ f i, p (o.ringCorner i) ∈ frontier (region f) ↔ i ∈ Set.range (map.face f).corners

theorem RingRegions.embedded {size : 3 ≤ n} (d : RingRegions o size) :
    Tutte.DrawnSkeleton G.graph (subdivision (SimpleGraph.cycleGraph n) 2) d.p o.vertex :=
  ⟨d.draw,fun h => (show (skeleton G o.a o.b).Adj _ _ from o.iso.map_rel_iff.mpr h).1⟩

def RingRegions.bridge {size : 3 ≤ n} (d : RingRegions o size) (f : Fin (n+2)) (a b : ZMod n × Bool) : Prop :=
  SkeletonContact G.graph (markedSet G o.marks.skeleton) (o.midVertex (ringLane size a)) (o.midVertex (ringLane size b)) ∧
  (d.map.face f).Uses a ∧ (d.map.face f).Uses b ∧ a.1 ≠ b.1

theorem RingRegions.captures {size : 3 ≤ n} (d : RingRegions o size) (a b : ZMod n × Bool) (ne : a.1 ≠ b.1) :
    (SkeletonContact G.graph (markedSet G o.marks.skeleton) (o.midVertex (ringLane size a)) (o.midVertex (ringLane size b)) ↔
      ∃ f, d.bridge f a b) := by
  refine ⟨fun h => ?_,fun ⟨_,h⟩ => h.1⟩
  have actual := h
  rw [o.subdivision_support (ring_marks n size o)] at actual
  have empty : ¬(subdivision (SimpleGraph.cycleGraph n) 2).Adj (.inr (ringLane size a)) (.inr (ringLane size b)) := id
  obtain ⟨z,off,one,two⟩ := d.embedded.contact_cofacial empty actual
  obtain ⟨f,reg⟩ := d.complete z off
  rw [reg] at one two
  exact ⟨f,h,(d.atMiddle f a).mp one,(d.atMiddle f b).mp two,ne⟩

theorem RingRegions.touches {size : 3 ≤ n} (d : RingRegions o size) {f a b} (h : d.bridge f a b) :
    (d.map.face f).Uses a ∧ (d.map.face f).Uses b := ⟨h.2.1,h.2.2.1⟩

theorem RingRegions.patchIn {size : 3 ≤ n} (d : RingRegions o size) (x : {v // v ∉ markedSet G o.marks.skeleton})
    {f : Fin (n+2)} (hf : connectedComponentIn (ringTrace o d.p)ᶜ (d.p x) = d.region f) :
    (∀ a, o.midVertex (ringLane size a) ∈ contacts G.graph (patchSet G.graph _ x) → (d.map.face f).Uses a) ∧
      ∀ i, o.ringCorner i ∈ contacts G.graph (patchSet G.graph _ x) → i ∈ Set.range (d.map.face f).corners := by
  have supports := o.subdivision_support (ring_marks n size o)
  refine ⟨fun a hit => (d.atMiddle f a).mp ?_,fun i hit => (d.atCorner f i).mp ?_⟩
  · rw [← hf]
    exact d.embedded.contact_of_range supports x (i := Sum.inr (ringLane size a)) hit
  · rw [← hf]
    exact d.embedded.contact_of_range supports x (i := Sum.inl ((ZMod.finEquiv n).symm i)) hit

theorem RingRegions.offTrace {size : 3 ≤ n} (d : RingRegions o size) (x : {v // v ∉ markedSet G o.marks.skeleton}) :
    d.p x ∉ ringTrace o d.p := d.embedded.off (by rw [← o.subdivision_support (ring_marks n size o)]; exact x.property)

theorem RingRegions.patch {size : 3 ≤ n} (d : RingRegions o size) (x : {v // v ∉ markedSet G o.marks.skeleton}) :
    ∃ f, (∀ a, o.midVertex (ringLane size a) ∈ contacts G.graph (patchSet G.graph _ x) → (d.map.face f).Uses a) ∧
      ∀ i, o.ringCorner i ∈ contacts G.graph (patchSet G.graph _ x) → i ∈ Set.range (d.map.face f).corners := by
  obtain ⟨f,hf⟩ := d.complete (d.p x) (d.offTrace x)
  exact ⟨f,d.patchIn x hf⟩

/-- No alternación de caminos de un mismo disco en las dos caras largas. -/
structure RingFaceIncidence (o : Occurrence G (subdivision (SimpleGraph.cycleGraph n) 2)) (size : 3 ≤ n)
    extends RingRegions o size where
  nonalternating : ∀ f, 3 ≤ (map.face f).length → ∀ lane : ZMod n → ZMod n × Bool,
    (∀ i, (lane i).1=i) → (∀ i, (map.face f).Uses (lane i)) →
    ∀ a b c d : ZMod n, a.val < b.val → b.val < c.val → c.val < d.val →
      Relation.ReflTransGen (toRingRegions.bridge f) (lane a) (lane c) → Relation.ReflTransGen (toRingRegions.bridge f) (lane b) (lane d) →
      Relation.ReflTransGen (toRingRegions.bridge f) (lane a) (lane b)

theorem RingFaceIncidence.contours {size : 3 ≤ n} (raw : RingFaceIncidence o size) :
    ∃ (d : RingContours o) (face : Bool ↪ Fin (n+2)), d.patch_faces ∧
      (∀ f, 3 ≤ (raw.map.face f).length ↔ ∃ s, face s=f) ∧
      ∀ s a, (raw.map.face (face s)).Uses a ↔ ∃ i, d.mid (s,i)=ringLane size a := by
  classical
  let m := ring_marks n size o
  obtain ⟨face,mid,long,exhaustive,index,uses⟩ := raw.map.number_sides size
  let L := ringLane size
  let label := mid.trans L
  let p (s : Bool) (i : ZMod n) := o.midVertex (label (s,i))
  have own (s : Bool) (i : ZMod n) : (raw.map.face (face s)).Uses (mid (s,i)) := (uses s _).mpr ⟨i,rfl⟩
  have owner {s t : Bool} {i : ZMod n} (h : (raw.map.face (face s)).Uses (mid (t,i))) : t=s := by
    obtain ⟨j,hj⟩ := (uses s _).mp h
    exact (congrArg Prod.fst (mid.injective hj)).symm
  have bundles (a b : ZMod n × Bool) : (L a).1=(L b).1 ↔ a.1=b.1 :=
    (Equiv.ofBijective _ _).injective.eq_iff
  have link {s t : Bool} {i j : ZMod n} (h : ringLink G o.marks (p s i) (p t j)) :
      s=t ∧ raw.bridge (face s) (mid (s,i)) (mid (t,j)) := by
    obtain ⟨contact,diff⟩ := (o.ring_link_iff m _ _).mp h
    have ne := mt (bundles (mid (s,i)) (mid (t,j))).mpr diff
    obtain ⟨f,hf⟩ := (raw.captures _ _ ne).mp contact
    obtain ⟨one,two⟩ := raw.touches hf
    rcases (raw.map.face f).lens_or_global size with ⟨_,k,all⟩|⟨eq,_⟩
    · exact (ne (((all _).mp one).trans ((all _).mp two).symm)).elim
    · obtain ⟨v,rfl⟩ := exhaustive f (by rw [eq]; exact size)
      obtain rfl := owner one
      exact ⟨(owner two).symm,hf⟩
  have forwards {s i x} (h : ringClass G o.marks (p s i) x) :
      ∃ j, p s j=x ∧ Relation.ReflTransGen (raw.bridge (face s)) (mid (s,i)) (mid (s,j)) := by
    induction h with
    | refl => exact ⟨i,rfl,.refl⟩
    | @tail x y _ step ih =>
      obtain ⟨j,rfl,path⟩ := ih
      obtain ⟨w,rfl⟩ := (m.2.1 _).mp step.1
      obtain ⟨⟨t,k⟩,rfl⟩ := label.surjective w
      obtain ⟨rfl,bridge⟩ := link (show ringLink G o.marks (p s j) (p t k) from step)
      exact ⟨k,rfl,path.tail bridge⟩
  have within {s i j} (h : ringClass G o.marks (p s i) (p s j)) :
      Relation.ReflTransGen (raw.bridge (face s)) (mid (s,i)) (mid (s,j)) := by
    obtain ⟨k,eq,path⟩ := forwards h
    obtain rfl := (congrArg Prod.snd (label.injective (Sum.inr.inj (o.vertex.injective eq))))
    exact path
  have backwards {s i z} (h : Relation.ReflTransGen (raw.bridge (face s)) (mid (s,i)) z) :
      ringClass G o.marks (p s i) (o.midVertex (L z)) := by
    induction h with
    | refl => exact .refl
    | @tail x y _ bridge prev =>
      by_cases same : x.1=y.1
      · obtain ⟨j,hj⟩ := (uses s x).mp (raw.touches bridge).1
        obtain ⟨k,hk⟩ := (uses s y).mp (raw.touches bridge).2
        have jk : j=k := (index s j).symm.trans ((congrArg Prod.fst hj).trans (same.trans ((congrArg Prod.fst hk).symm.trans (index s k))))
        exact ((hj.symm.trans ((congrArg (fun a => mid (s,a)) jk).trans hk)) ▸ prev)
      · have contact := (raw.captures x y same).mpr ⟨face s,bridge⟩
        exact prev.tail ((o.ring_link_iff m _ _).mpr ⟨contact,mt (bundles x y).mp same⟩)
  let d : RingContours o := {
    mid := label
    endpoints := fun s i => by change (L (mid (s,i))).1.val = _; rw [ringLane_ends,index]
    side := fun _ _ _ _ h => (link h).1
    noncrossing := fun s a b c d ab bc cd h k => backwards (raw.nonalternating (face s) (long s)
      (fun i => mid (s,i)) (index s) (own s) a b c d ab bc cd (within h) (within k)) }
  refine ⟨d,face,?_,fun f => ⟨exhaustive f,fun ⟨s,hs⟩ => hs ▸ long s⟩,?_⟩
  rotate_left
  · intro s a
    rw [uses]
    exact exists_congr fun i => (L.injective.eq_iff (a := mid (s,i)) (b := a)).symm
  intro x
  obtain ⟨f,hm,hc⟩ := raw.patch x
  rcases (raw.map.face f).lens_or_global size with ⟨_,k,all⟩|⟨eq,_⟩
  · exact Or.inr ⟨k,fun s i h => (index s i).symm.trans ((all _).mp (hm (mid (s,i)) h)),
      fun j h => (raw.map.face f).corner_of_lens all (hc j h)⟩
  · obtain ⟨s,rfl⟩ := exhaustive f (by rw [eq]; exact size)
    exact Or.inl ⟨s,fun t i h => owner (hm (mid (t,i)) h)⟩

/-- Corte de una cara larga en la numeración geométrica previa a los
colores. El borde enumera las esquinas y los intermedios de esa cara. -/
structure RingRegions.FaceCut {size : 3 ≤ n} (r : RingRegions o size) (f : Fin (n+2)) where
  disk : Tutte.PlanePatch G (markedSet G o.marks.skeleton)
  order : ZMod disk.length ≃ Bool × ZMod n
  corners : ∀ j i, order j=(false,i) → (disk.pin j).val=o.ringCorner i
  middles : ∀ j i, order j=(true,i) → ∃ b, (r.map.face f).Uses (i,b) ∧
    (disk.pin j).val=o.midVertex (ringLane size (i,b))
  step : ∀ j, ∃ i last, (order j = (false,ringEndpoint i last) ∧ order (j+1) = (true,i)) ∨
    (order (j+1) = (false,ringEndpoint i last) ∧ order j = (true,i))
  inside : ∀ x : {v // v ∉ markedSet G o.marks.skeleton}, r.p x ∈ r.region f → x.val ∈ disk.vertices

/-- La pertenencia a un disco deducida de los pesos concuerda con la cara
geométrica de la componente. Así el ensamblaje utiliza los discos extraídos
del encaje aunque las dos clases no se hayan nombrado de antemano. -/
theorem RingFaceIncidence.geometry {size : 3 ≤ n} (r : RingFaceIncidence o size)
    (euler : BipartiteMinorEdgeBound) (planar : Planar G.graph) (three : ThreeConnected G.graph)
    (exclude : ¬HasK33ContactModel G.graph)
    (cuts : ∀ f, 3 ≤ (r.map.face f).length → Nonempty (r.toRingRegions.FaceCut f)) :
    ∃ d : RingContours o, d.patch_faces ∧ ∀ s, Nonempty (d.FaceDisk s) := by
  obtain ⟨d,face,faces,large,enumerates⟩ := r.contours
  refine ⟨d,faces,fun s => ?_⟩
  obtain ⟨cut⟩ := cuts (face s) ((large _).mpr ⟨s,rfl⟩)
  refine ⟨⟨cut.disk,cut.order,?_,cut.step,?_⟩⟩
  · intro j
    obtain ⟨⟨k,i⟩,hj⟩ : ∃ w, cut.order j=w := ⟨_,rfl⟩
    rw [hj]
    cases k with
    | false => exact cut.corners j i hj
    | true =>
      obtain ⟨b,occ,h⟩ := cut.middles j i hj
      obtain ⟨l,hl⟩ := (enumerates s _).mp occ
      obtain rfl : l=i := d.lane_index hl
      exact h.trans (congrArg o.midVertex hl).symm
  · intro x hx
    have off : x ∉ markedSet G o.marks.skeleton := fun h => hx.2 (d.marked_on_lens size h)
    let v : {z // z ∉ markedSet G o.marks.skeleton} := ⟨x,off⟩
    obtain ⟨f,hf⟩ := r.complete (r.p v) (r.offTrace v)
    obtain ⟨hm,hc⟩ := r.patchIn v hf
    have on (u : Bool) (j : ZMod n) (hit : d.pin u j ∈ contacts G.graph (patchSet G.graph _ v)) :
        ∃ a, d.mid (u,j)=ringLane size a ∧ (r.map.face f).Uses a := by
      obtain ⟨a,ha⟩ := (ringLane size).surjective (d.mid (u,j))
      exact ⟨a,ha.symm,hm a (by rw [ha]; exact hit)⟩
    rcases (r.map.face f).lens_or_global size with ⟨_,i,all⟩|⟨len,_⟩
    · exfalso
      apply hx.2
      refine ⟨i,d.onLens_of_contacts size i v (fun u j hit => ?_) (fun j hit => (r.map.face f).corner_of_lens all (hc j hit))⟩
      obtain ⟨a,eq,uses⟩ := on u j hit
      exact (d.lane_index eq).trans ((all a).mp uses)
    · obtain ⟨t,rfl⟩ := (large f).mp (by rw [len]; exact size)
      obtain ⟨u,j,hit⟩ := d.patch_touches_middle euler planar three size faces exclude v
      obtain ⟨a,eq,uses⟩ := on u j hit
      obtain ⟨l,hl⟩ := (enumerates t a).mp uses
      have tu : t=u := congrArg Prod.fst (d.mid.injective (hl.trans eq.symm))
      have us : u=s := hx.1 u j ((hit_pos_iff_patch_contact G v _).mpr hit)
      obtain rfl := tu.trans us
      apply cut.inside v
      rw [← hf]
      exact mem_connectedComponentIn (r.offTrace v)

end PlanarWL.Article
