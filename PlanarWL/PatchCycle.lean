import PlanarWL.FacialCycle
import PlanarWL.HarmonicPlacement

/-! Tutte dentro de las componentes del complemento de un esqueleto. Las
coordenadas del dibujo de uno de sus ciclos son armónicas fuera del esqueleto. -/

namespace PlanarWL.Tutte

variable {V : Type} [Fintype V] {G : Graph V} {n : ℕ} [NeZero n]

/-- Cada componente de G − S admite una elección de valores en S cuya
extensión armónica la separa, en cuanto S contiene un ciclo simple. -/
theorem patch_drawings_of_cycle (jordan : PolygonJordan) (fary : FaryWithChosenFace)
    (tutte : RegularDiskTutte) (planar : Planar G.graph) (three : ThreeConnected G.graph)
    (c : ZMod n ↪ V) (size : 3 ≤ n) (edges : ∀ i, G.graph.Adj (c i) (c (i+1)))
    {S : Set V} (rim : Set.range c ⊆ S) :
    ∀ x : {v // v ∉ S}, ∃ pins : V → ℝ × ℝ, Function.Injective
      (fun v : patchSet G.graph S x => harmonicPlacement G S pins v.val) := by
  classical
  obtain ⟨p,draw⟩ := planar
  have pre := three.2 ∅ (by simp)
  rw [show {v : V | v ∉ (∅ : Finset V)} = Set.univ by ext v; simp] at pre
  have reaches (v : V) : ∃ u ∈ S, G.graph.Reachable v u :=
    ⟨c 0,rim ⟨0,rfl⟩,G.graph.induceUnivIso.preconnected_iff.mp pre _ _⟩
  let q := harmonicPolygon G c
  have coord (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) : (fun v => L (q v)) = harmonicPlacement G S (fun v => L (q v)) := by
    apply harmonicPlacement_unique G S _ reaches _ (fun _ _ => rfl)
    intro v off
    have eq := congrArg L (harmonicPolygon_mean G c v (fun h => off (rim h)))
    simpa only [map_sum,map_smul,smul_eq_mul] using eq
  have fixes (v : V) : harmonicPlacement G S q v = q v := by
    apply Prod.ext
    · simpa only [harmonicPlacement,Prod.fst_sum,Prod.smul_fst] using (congrFun (coord (LinearMap.fst ℝ ℝ ℝ)) v).symm
    · simpa only [harmonicPlacement,Prod.snd_sum,Prod.smul_snd] using (congrFun (coord (LinearMap.snd ℝ ℝ ℝ)) v).symm
  intro x
  let F := Set.range c
  let k := diskIndex G.graph F x
  let inc := G.graph.induceHomOfLE (show Sᶜ ⊆ Fᶜ from fun _ h e => h (rim e))
  have inner (v : patchSet G.graph S x) : v.val ∈ diskInterior G.graph F k := by
    obtain ⟨off,path⟩ := v.property
    let vx : {v // v ∉ S} := ⟨v,off⟩
    exact ⟨fun h => off (rim h),(diskIndex_iff_reachable (J := G.graph) (inc vx) (inc x)).mpr (path.symm.map inc.toHom)⟩
  have outer := cut_outer_of_jordan_fary jordan fary draw size (c := c) edges k
  have localDraw := component_drawing_of_tutte tutte G three c size k (facialDiskOfOuter edges outer)
  refine ⟨q,fun u v eq => Subtype.ext ?_⟩
  change harmonicPlacement G S q u.val = harmonicPlacement G S q v.val at eq
  rw [fixes,fixes] at eq
  exact congrArg (fun z : diskInterior G.graph F k => z.val) (localDraw.1 (a₁ := ⟨u,inner u⟩) (a₂ := ⟨v,inner v⟩) eq)

end PlanarWL.Tutte
