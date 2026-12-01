# Weisfeiler–Leman dimension two for planar graphs in Lean

The theorem `PlanarWL.Article.planarDimensionTwo` establishes that finite
simple planar graphs with uniform initial colors have Weisfeiler–Leman
dimension exactly **two**. If the stable 2-WL histogram of such a graph
agrees with that of any finite simple graph, the two graphs are isomorphic.
The theorem also covers empty and disconnected graphs.
[Dimension and identification theorems](PlanarWL/ArticleRelative.lean) ·
[Definitions of dimension and histogram](PlanarWL/Dimension.lean).

The hypothesis `Planar G` requires an injective straight-line drawing in
the plane: distinct edge interiors are disjoint, and no third vertex lies
in the interior of an edge. The Fáry–Wagner step from a drawing by curves
to this definition remains to be formalized.
[Definition of planarity](PlanarWL/Planarity.lean).

## Verify the proof

With Elan installed, run these commands from the repository root. The first
downloads precompiled mathlib artifacts. The Lean version is 4.19.0, and the
manifest pins the revisions of all nine dependencies.
[Lean version](lean-toolchain) · [Lake manifest](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Recheck.lean
```

`Audit.lean` checks that every library module was imported and traverses the
dependencies of its declarations. The transitive axioms of the two final
theorems are `propext`, `Classical.choice`, and `Quot.sound`.
`Recheck.lean` submits the compiled library terms to the Lean kernel again
in import order and checks that both theorems are reconstructed.
[Audit](Audit.lean) · [Kernel recheck](Recheck.lean).

## The fifteen results used in the proof

The numbering follows the proof's development. The final theorem is proved
using `planarDimensionTwo_of_published {}`. The structure represented by
`{}` has no fields. These modules prove the results that were used as
assumptions in intermediate stages.

| No. | Result | Lean source |
| ---: | --- | --- |
| 1 | Separation by a simple closed polygonal curve | [Polygonal Jordan theorem](PlanarWL/PolygonJordan.lean) |
| 2 | Choosing the outer face of a straight-line drawing | [Fáry theorem with prescribed face](PlanarWL/FaryWood.lean) |
| 3 | Barycentric drawing with a regular boundary | [Tutte theorem with regular boundary](PlanarWL/RegularTutte.lean) |
| 4 | Exclusion of K₃,₃ as a minor | [Contact branches](PlanarWL/ContactBranches.lean) |
| 5 | Reduction of identification to colored 3-connected pieces and their orbits | [Separators](PlanarWL/PairSeparatorTheorem.lean) · [Minors](PlanarWL/PlanarMinorClosure.lean) · [Reduction](PlanarWL/KieferReduction.lean) |
| 6 | Classification of the colored piece and type-III support | [Facial triple](PlanarWL/FacialTriple.lean) · [Catalogue](PlanarWL/OneColorClassification.lean) · [Type III](PlanarWL/TypeIIIClassification.lean) |
| 7 | Hessian of polar volume for the nine cores | [Izmestiev specialization](PlanarWL/IzmestievTheorem.lean) |
| 8 | Euler bound for a simple bipartite minor with at least three vertices | [Bipartite minors](PlanarWL/BipartiteMinorEuler.lean) |
| 9 | Barycentric drawing with a strictly convex boundary | [Tutte theorem for positive weights](PlanarWL/WeightedTutte.lean) · [Reduction to a disk](PlanarWL/TutteEmbedding.lean) |
| 10 | Euler formula, facial cycles, and face incidences of the subdivided drawing | [Facial cycles](PlanarWL/PlaneFacialCycles.lean) |
| 11 | Intersection of paths with alternating endpoints on the same side | [Paths in a disk](PlanarWL/AlternatingDiskPaths.lean) |
| 12 | Corners of a face of the subdivision lie on an exposed facet | [Supporting plane](PlanarWL/WhitneySubdivision.lean) |
| 13 | Merging faces when edges are deleted | [Dual contraction](PlanarWL/PlaneDualContraction.lean) |
| 14 | Distinct faces in a simple subdivision share at most two original corners | [Whitney intersections](PlanarWL/WhitneyIntersections.lean) |
| 15 | Facial map with cycles, facets, and incidences for the unsubdivided core | [Original facial map](PlanarWL/WhitneyOriginalMap.lean) |
