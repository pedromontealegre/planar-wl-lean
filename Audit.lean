import PlanarWL
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Auditoría reproducible de los términos que se importan con PlanarWL.
Se recorre la tabla de módulos del entorno para incluir los lemas privados
y los nombres dentro de espacios anidados. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (`PlanarWL |>.isPrefixOf ·)
  let auditFile ← IO.FS.realPath (← getFileName)
  let some root := auditFile.parent | throwError "Falta el directorio del proyecto Lean"
  let files := (← (root / "PlanarWL").walkDir).filter (·.extension == some "lean")
  let sources := files.push (root / "PlanarWL.lean")
  for source in sources do
    let name ← moduleNameOfFileName source (some root)
    unless modules.contains name do throwError "El módulo {name} quedó fuera de la auditoría"
  unless sources.size == modules.size do throwError "Los módulos importados y los fuentes difieren"
  let mut roots := #[]
  let mut logical := #[]
  let mut runtime := #[]
  let mut runtimeAxioms := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless `PlanarWL |>.isPrefixOf env.header.moduleNames[index.toNat]! do continue
    if info.isTheorem then roots := roots.push name
    if info.isUnsafe || info.isPartial then
      runtime := runtime.push name
      if let .axiomInfo _ := info then runtimeAxioms := runtimeAxioms + 1
    else
      if let .axiomInfo _ := info then throwError "Axioma propio del proyecto: {name}"
      logical := logical.push name
  for main in #[``PlanarWL.Article.planarDimensionTwo_of_article, ``PlanarWL.Article.iso_of_stableHistogram,
      ``PlanarWL.Article.planarDimensionTwo_relative, ``PlanarWL.Article.iso_of_stableHistogram_relative,
      ``PlanarWL.CutBlocks.identifies_of_reduced_step_finite, ``PlanarWL.DegreeTwo.branchCore_minor,
      ``PlanarWL.PairDetection.ThetaThree.planar, ``PlanarWL.PairDetection.ThetaThree.colors_distinct,
      ``PlanarWL.PairDetection.not_twoColorCycleRigidity, ``PlanarWL.PairDetection.closed_after_pair,
      ``PlanarWL.AdjacencySpectrum.top_simple, ``PlanarWL.AdjacencySpectrum.preconnected_of_closed_walks,
      ``PlanarWL.PairDetection.detects_separating_pair, ``PlanarWL.PairDetection.separator_vertices_stable,
      ``PlanarWL.terminal_family_from_pair, ``PlanarWL.identifies_from_triconnected_pieces,
      ``PlanarWL.Article.kiefer738Planar, ``PlanarWL.kieferPlanarReduction,
      ``PlanarWL.terminal_family_of_separating_pair, ``PlanarWL.identifies_of_minor_closed,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.EdgePatch.spherical, ``PlanarWL.Tutte.Fary.Wood.planar_contractGraph,
      ``PlanarWL.planarMinorClosure_of_contract, ``PlanarWL.planarMinorClosure, ``PlanarWL.Article.PublishedDiskResults.minorClosed,
      ``PlanarWL.Article.kiefer738Planar_of_structure, ``PlanarWL.Article.PublishedDiskResults.kiefer,
      ``PlanarWL.Article.skeleton_reachable_of_profile, ``PlanarWL.Article.skeleton_component_card,
      ``PlanarWL.Article.typeII_of_degree_two, ``PlanarWL.Article.typeII_of_two_faces, ``PlanarWL.Article.typeIII_of_degrees,
      ``PlanarWL.Tutte.facialPins_harmonicDrawing, ``PlanarWL.Article.kieferNeuenFacialTriple_of_barycentric,
      ``PlanarWL.Tutte.threeConnectedWeightedTutte, ``PlanarWL.Tutte.convexBarycentricEmbedding,
      ``PlanarWL.Tutte.DiskNetwork.nonzero_moment, ``PlanarWL.Tutte.StrictConvexRim.alternating_coefficients,
      ``PlanarWL.Article.planarDimensionTwo, ``PlanarWL.Article.iso_of_stableHistogram_of_planar,
      ``PlanarWL.Article.planarDimensionTwo_of_weightedTutte, ``PlanarWL.Article.iso_of_stableHistogram_of_weightedTutte,
      ``PlanarWL.Article.kieferNeuenComponentCatalogue, ``PlanarWL.Article.kieferNeuenTypeIII,
      ``PlanarWL.Article.oneColorMinimumDegreeCatalogue, ``PlanarWL.Article.componentCatalogue_of_minimum_degree,
      ``PlanarWL.Article.OneVertexColor.threeConnected, ``PlanarWL.Article.OneEdgeColor.threeConnected,
      ``PlanarWL.Article.BivalentSide.uniform_subdivision, ``PlanarWL.Article.icosahedron_of_degree_five,
      ``PlanarWL.Article.cubic_classification, ``PlanarWL.Article.quartic_classification,
      ``PlanarWL.Article.UniqueTriangles.rectified_solids, ``PlanarWL.Article.CubicSide.classification,
      ``PlanarWL.Article.FlagMap.iso_of_atlas, ``PlanarWL.Article.CubicSide.aux_planar,
      ``PlanarWL.Article.iso_of_stableHistogram_of_catalogue, ``PlanarWL.Article.kieferNeuenTypeIII_of_catalogue,
      ``PlanarWL.Article.kieferNeuenTypeIIIConnected_of_catalogue, ``PlanarWL.Article.typeIII_component_contacts,
      ``PlanarWL.Article.ComponentExterior.no_original, ``PlanarWL.Article.ComponentExterior.no_subdivided,
      ``PlanarWL.Article.ComponentExterior.no_poles, ``PlanarWL.Article.ComponentExterior.no_cycle,
      ``PlanarWL.Article.ComponentExterior.strand_contact, ``PlanarWL.Article.kieferNeuenTypeIII_of_components,
      ``PlanarWL.Article.component_preliminary_model, ``PlanarWL.Article.Occurrence.parallelMultiplicity_le_two,
      ``PlanarWL.Article.typeIII_cycle_multiplicity, ``PlanarWL.Article.typeIII_solid_multiplicity,
      ``PlanarWL.Article.typeIII_pole_size, ``PlanarWL.Article.no_double_rectified,
      ``PlanarWL.Article.PublishedDiskResults.facialTriple, ``PlanarWL.Article.exists_facial_cycle,
      ``PlanarWL.Article.starRoot_of_facial_triple,
      ``PlanarWL.Article.kieferNeuenClassification_of_published, ``PlanarWL.Article.PublishedDiskResults.kieferNeuen,
      ``PlanarWL.Article.TypeII.orbits_of_plane_theorems, ``PlanarWL.Article.cycleFaces_of_jordan_fary,
      ``PlanarWL.Tutte.polygonJordan_two_components, ``PlanarWL.Tutte.polygonJordan,
      ``PlanarWL.Tutte.Fary.exists_polygonalExterior, ``PlanarWL.Tutte.Fary.exists_subdivision_with_chosen_face,
      ``PlanarWL.Tutte.Fary.straighten_bend_of_empty_hull, ``PlanarWL.Tutte.Fary.faryWithChosenFace_of_occupied,
      ``PlanarWL.Tutte.Fary.Wood.exists_contractible_in_star, ``PlanarWL.Tutte.Fary.Wood.expand_from_rotation,
      ``PlanarWL.Tutte.Fary.Wood.expand_embedding,
      ``PlanarWL.Tutte.Fary.Wood.expand_away_from_face, ``PlanarWL.Tutte.Fary.Wood.outerCycle_of_expansion,
      ``PlanarWL.Tutte.Fary.Wood.exists_contractible_off_edge, ``PlanarWL.Tutte.Fary.Wood.expand_with_support,
      ``PlanarWL.Tutte.Fary.Wood.SupportingEdge.exterior,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.contract_links, ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.contract_spherical,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.exists_contraction, ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.expand_oriented,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.exists_oriented_placement, ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.exists_drawing,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.outerCycle_of_triangle, ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.outerCycle_of_disk,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.faryWithChosenFace_of_augmentation,
      ``PlanarWL.Tutte.Fary.Wood.exists_maximal_drawing, ``PlanarWL.Tutte.Fary.Wood.edge_of_empty_sector,
      ``PlanarWL.Tutte.Fary.Wood.general_position_with_chosen_face, ``PlanarWL.Tutte.Fary.Wood.prepare_chosen_face,
      ``PlanarWL.Tutte.Fary.Wood.fary_of_framed_triangulation, ``PlanarWL.Tutte.Fary.Wood.incident_empty_face,
      ``PlanarWL.Tutte.Fary.Wood.neighbor_in_halfplane, ``PlanarWL.Tutte.Fary.Wood.face_of_left_vertex,
      ``PlanarWL.Tutte.Fary.Wood.connected_links_of_empty_faces, ``PlanarWL.Tutte.Fary.Wood.spherical_of_empty_faces,
      ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.index_in_tile, ``PlanarWL.Tutte.Fary.Wood.TriangleFaces.extract_plane_disk,
      ``PlanarWL.Tutte.faryWithChosenFace, ``PlanarWL.Tutte.cut_outer_of_jordan_fary, ``PlanarWL.Tutte.internal_of_collar,
      ``PlanarWL.Tutte.regularRim_strictConvex, ``PlanarWL.Tutte.barycentricEmbedding_of_convex,
      ``PlanarWL.Tutte.collar_three_connected_of_internal, ``PlanarWL.Tutte.StrictConvexRim.center_coordinates,
      ``PlanarWL.Tutte.StrictConvexRim.homothetic_weights, ``PlanarWL.Tutte.StrictConvexRim.drawing,
      ``PlanarWL.Tutte.PolygonBand.exists_width,
      ``PlanarWL.Tutte.PolygonBand.covers_midpoint, ``PlanarWL.Tutte.PolygonBand.parallel_in_face,
      ``PlanarWL.Tutte.PolygonBand.drawing_with_collar, ``PlanarWL.Tutte.outerCycle_of_collar,
      ``PlanarWL.Tutte.collar_positive_equilibrium, ``PlanarWL.Tutte.PositiveEquilibrium.barycenter,
      ``PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected, ``PlanarWL.Article.PublishedDiskResults.convexTutte,
      ``PlanarWL.Article.PublishedDiskResults.tutte,
      ``PlanarWL.Tutte.degree_smul_of_transition, ``PlanarWL.Tutte.regularDiskTutte_of_barycentric,
      ``PlanarWL.Core.ConvexCertificate.checked, ``PlanarWL.Core.OrbitCertificate.checked,
      ``PlanarWL.Core.Solid.coreOrbits, ``PlanarWL.Core.Solid.polytopeModel, ``PlanarWL.Core.Solid.edges_of_convexHull,
      ``PlanarWL.Core.Solid.hessian_of_polarSymmetry, ``PlanarWL.Core.Solid.hessianData_of_izmestiev,
      ``PlanarWL.Sections.Bounds.hasFDerivAt_volume, ``PlanarWL.Sections.Bounds.contDiffAt_volume_one,
      ``PlanarWL.Core.PolarSections.volume_eq_width, ``PlanarWL.Core.PolarSections.face_eq_width,
      ``PlanarWL.Core.Solid.polarVolume_contDiffAt, ``PlanarWL.Core.Solid.polarVolume_nonedge_add,
      ``PlanarWL.Core.Solid.volumeHessian_symmetric, ``PlanarWL.Core.Solid.volumeHessian_nonedge,
      ``PlanarWL.Core.Solid.volumeHessian_radial, ``PlanarWL.Core.PolarRank.checked,
      ``PlanarWL.Core.PolarRank.corank, ``PlanarWL.Core.izmestievPolarVolume, ``PlanarWL.Article.PublishedDiskResults.izmestiev,
      ``PlanarWL.Core.Solid.ker_negativeVolumeHessian,
      ``PlanarWL.Article.Occurrence.cornerEdge_iff, ``PlanarWL.Article.cornerGram_of_polar_volume,
      ``PlanarWL.Article.cornerGram_on_candidate,
      ``PlanarWL.Article.planarDimensionTwo_of_patch_geometry,
      ``PlanarWL.Article.planarDimensionTwo_of_polyhedral_geometry, ``PlanarWL.Article.iso_of_stableHistogram_of_polyhedral_geometry,
      ``PlanarWL.Article.ring_drawings_of_plane_theorems, ``PlanarWL.Article.ring_face_incidence_of_plane,
      ``PlanarWL.Tutte.DrawnSkeleton.contact_within, ``PlanarWL.reachable_contact_trace,
      ``PlanarWL.Article.pole_drawings_of_plane_theorems, ``PlanarWL.Article.Occurrence.equator_order,
      ``PlanarWL.equatorial_weights_of_equal_projection, ``PlanarWL.Tutte.patch_drawings_of_cycle,
      ``PlanarWL.Article.Occurrence.outsideBundle_positive, ``PlanarWL.Article.RingBoundaryMap.number_sides,
      ``PlanarWL.Article.ring_delete_one, ``PlanarWL.Tutte.DrawnSkeleton.contact_cofacial,
      ``PlanarWL.Article.RingRegions.patchIn, ``PlanarWL.Article.RingFaceIncidence.geometry,
      ``PlanarWL.Tutte.region_after_side, ``PlanarWL.Article.RingRegions.faceCut_of_side,
      ``PlanarWL.Article.RingContours.has_link, ``PlanarWL.Article.RingContours.classes,
      ``PlanarWL.Article.RingContours.patch_touches_middle, ``PlanarWL.Article.RingContours.lens_separates,
      ``PlanarWL.Article.ringPolygon_strict, ``PlanarWL.Tutte.PlanePatch.drawing,
      ``PlanarWL.Article.RingContours.FaceDisk.injective, ``PlanarWL.Article.RingContours.injective_of_large_disks,
      ``PlanarWL.Core.Solid.cloud_injective_near, ``PlanarWL.Article.Occurrence.cloud_simple_midpoint,
      ``PlanarWL.Article.Occurrence.cloud_double_pin, ``PlanarWL.Article.Occurrence.double_lens,
      ``PlanarWL.Article.Occurrence.double_pin_off_axes,
      ``PlanarWL.Core.Solid.connect_flags, ``PlanarWL.Core.Solid.corner_dots_vary,
      ``PlanarWL.Article.Occurrence.simple_mid_stabilizer, ``PlanarWL.Article.Occurrence.simple_skeleton_columns,
      ``PlanarWL.Article.Occurrence.simple_patch_transport,
      ``PlanarWL.Article.Occurrence.simple_edge_independent, ``PlanarWL.Article.double_harmonic_rows,
      ``PlanarWL.Core.Solid.surviving_corners, ``PlanarWL.Article.lens_complement_preconnected,
      ``PlanarWL.Tutte.face_of_nonseparating_cycle, ``PlanarWL.Article.polyhedral_lens_face,
      ``PlanarWL.Article.double_face_map, ``PlanarWL.Article.double_contact_faces,
      ``PlanarWL.Tutte.SubdivisionFaceMap.disk, ``PlanarWL.Article.simple_face_of_double,
      ``PlanarWL.Article.double_face_exposed, ``PlanarWL.Article.face_pin_transverse, ``PlanarWL.Article.double_pins_avoid_axes,
      ``PlanarWL.Article.double_lens_of_common_edge, ``PlanarWL.Article.double_sides_intersection,
      ``PlanarWL.Article.double_lens_independent, ``PlanarWL.Article.double_separates_on_edge,
      ``PlanarWL.Article.double_mirror_eventually,
      ``PlanarWL.Article.subdivided_face_injective, ``PlanarWL.Article.midpoint_exposes_edge,
      ``PlanarWL.Article.centered_projection, ``PlanarWL.Article.separates_in_large_patch,
      ``PlanarWL.Article.double_gluing_cases, ``PlanarWL.Article.double_cloud_injective,
      ``PlanarWL.Article.single_cloud_injective, ``PlanarWL.Article.original_cloud_injective,
      ``PlanarWL.Article.positive_face_height, ``PlanarWL.Article.small_cloud_nonzero,
      ``PlanarWL.Article.ray_hits_original_face, ``PlanarWL.Article.polyhedral_row_alignment,
      ``PlanarWL.Article.fixed_direction_on_root_axis, ``PlanarWL.Article.contactCorners_three_or_edge,
      ``PlanarWL.Article.extra_on_mid_or_face_normal, ``PlanarWL.Article.polyhedral_pin_ray_cover,
      ``PlanarWL.Article.polyhedral_isometry_of_gram, ``PlanarWL.Article.polyhedral_row_rotates,
      ``PlanarWL.Article.rowRotations_nontrivial, ``PlanarWL.Article.polyhedral_arc_of_common_mirror,
      ``PlanarWL.Article.axis_prime_of_ring, ``PlanarWL.Article.row_half_turn_of_four,
      ``PlanarWL.Core.AxisData.checked_faces, ``PlanarWL.Core.AxisData.checked_mirrors, ``PlanarWL.Core.AxisData.checked_latitudes,
      ``PlanarWL.Article.ring_of_parallel, ``PlanarWL.Article.shared_of_mirror_table, ``PlanarWL.Article.listed_whitney_facet,
      ``PlanarWL.frameArc_of_two_axes_of_half, ``PlanarWL.Article.arc_of_four_corners, ``PlanarWL.Article.axial_arcs_of_original_map,
      ``PlanarWL.Article.polyhedral_axial_cases_of_published, ``PlanarWL.Article.planarDimensionTwo_of_published,
      ``PlanarWL.Article.iso_of_stableHistogram_of_published,
      ``PlanarWL.Article.polyhedral_cloud_injective, ``PlanarWL.Article.double_drawings_of_plane_theorems,
      ``PlanarWL.Article.polyhedral_rows_of_axial_cases, ``PlanarWL.Article.iso_of_stableHistogram_of_axial_cases,
      ``PlanarWL.Article.positive_on_face_pins, ``PlanarWL.Article.double_lens_of_face_corners,
      ``PlanarWL.Core.Solid.along_corner_paths, ``PlanarWL.Article.Occurrence.corner_stabilizer,
      ``PlanarWL.Article.Occurrence.corner_paths_transport,
      ``PlanarWL.Article.polyhedralDrawings_of_izmestiev,
      ``PlanarWL.one_does_not_identify_uncolored_planars,
      ``PlanarWL.Article.pointedRound_of_row, ``PlanarWL.Article.row_of_discreteAtRoot,
      ``PlanarWL.Article.TypeII.orbits, ``PlanarWL.hitLimit_unique_dirichletBlock, ``PlanarWL.row_linear_isometry,
      ``PlanarWL.Tutte.component_drawing_of_tutte, ``PlanarWL.Tutte.cutRegions, ``PlanarWL.Tutte.outer_of_unbounded_region,
      ``PlanarWL.contact_minor, ``PlanarWL.bipartiteNeighbors_univ,
      ``PlanarWL.Tutte.PlaneEuler.restore_edge, ``PlanarWL.Tutte.planeEulerFormula,
      ``PlanarWL.Tutte.PlaneEuler.degree_le_incident, ``PlanarWL.Tutte.PlaneEuler.face_degree,
      ``PlanarWL.Tutte.PolygonSeparation.frontier_eq_of_cycle_component, ``PlanarWL.Tutte.planeFacialCycleTheorem,
      ``PlanarWL.Tutte.SubdivisionParts.boundary_of_cycle, ``PlanarWL.Tutte.SubdivisionParts.trace_eq,
      ``PlanarWL.Tutte.two_faces_at_edge, ``PlanarWL.Tutte.planeSubdivisionFaces,
      ``PlanarWL.Article.PublishedDiskResults.facialCycles,
      ``PlanarWL.Tutte.DiskPaths.partIndex_change, ``PlanarWL.Tutte.DiskPaths.arcs_meet_at_ends,
      ``PlanarWL.Tutte.alternating_walks_meet, ``PlanarWL.Tutte.alternatingDiskPaths,
      ``PlanarWL.Article.PublishedDiskResults.alternatingPaths,
      ``PlanarWL.Article.Polytope.Skeleton.improving_neighbor, ``PlanarWL.Article.Polytope.Skeleton.superlevel,
      ``PlanarWL.Article.Polytope.Skeleton.incident_supports, ``PlanarWL.Article.Polytope.Support.cycle,
      ``PlanarWL.Article.Polytope.Support.drawing_face, ``PlanarWL.Article.whitneyPolyhedralFaces,
      ``PlanarWL.Article.PublishedDiskResults.whitney,
      ``PlanarWL.Tutte.DualDeletion.same_region_of_chain, ``PlanarWL.Tutte.planeDualDeletion,
      ``PlanarWL.Article.PublishedDiskResults.dualDeletion,
      ``PlanarWL.Article.Polytope.Support.intersection_corners, ``PlanarWL.Article.Polytope.Skeleton.region_at_halfedge,
      ``PlanarWL.Article.Polytope.Skeleton.region_support, ``PlanarWL.Article.whitneyFaceIntersections,
      ``PlanarWL.Article.PublishedDiskResults.facialIntersections,
      ``PlanarWL.Article.midpoint_subdivision, ``PlanarWL.Article.Polytope.Skeleton.original_face_map,
      ``PlanarWL.Article.whitneyOriginalFaces, ``PlanarWL.Article.PublishedDiskResults.originalFaces,
      ``PlanarWL.Article.midpoint_face_map, ``PlanarWL.Tutte.SubdivisionFaceMap.sum_lengths,
      ``PlanarWL.BipartiteEuler.four_le_face, ``PlanarWL.BipartiteEuler.of_two_connected,
      ``PlanarWL.BipartiteEuler.planar_edge_bound, ``PlanarWL.BipartiteEuler.card_edges,
      ``PlanarWL.bipartiteMinorEdgeBound_of_euler, ``PlanarWL.Article.PublishedDiskResults.bipartiteEuler,
      ``PlanarWL.forbidsK33_of_bipartiteMinorEdgeBound, ``PlanarWL.Article.PublishedDiskResults.excludesK33,
      ``PlanarWL.ring_block_fills_face,
      ``PlanarWL.Article.pole_marks, ``PlanarWL.Article.ring_marks, ``PlanarWL.Article.polyhedral_marks, ``PlanarWL.ringPins_midpoint,
      ``PlanarWL.PoleDisks.cases, ``PlanarWL.RingDisks.mirror, ``PlanarWL.Core.PolyhedralDisks.cases,
      ``PlanarWL.Core.Solid.volumeHessian_kernel, ``PlanarWL.Core.Solid.cornerGram_from_izmestiev, ``PlanarWL.Lens.independent_lens,
      ``PlanarWL.PolyhedralPins.transported_gram, ``PlanarWL.eventually_injective_patches,
      ``PlanarWL.planarDimensionTwo_of_remaining, ``PlanarWL.planarDimensionTwo_of_structure,
      ``PlanarWL.kieferReduction_of_structure, ``PlanarWL.twoTree_identified] do
    unless roots.contains main do
      throwError "El teorema {main} está ausente de la auditoría"
  let (_, result) := ((logical.forM CollectAxioms.collect).run env).run {}
  for name in result.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "Dependencia axiomática adicional: {name}"
  for name in runtime do
    if result.visited.contains name then throwError "Dependencia de ejecución en un término lógico: {name}"
  logInfo m!"Declaraciones de teorema comprobadas: {roots.size}. Axiomas: {result.axioms}"
  logInfo m!"{modules.size} módulos, {logical.size} declaraciones lógicas. Auxiliares de ejecución: {runtime.size}, con {runtimeAxioms} entradas axiomáticas."

example : PlanarWL.Tutte.PolygonJordan := PlanarWL.Tutte.polygonJordan

example : PlanarWL.Core.IzmestievPolarVolume := PlanarWL.Core.izmestievPolarVolume

example : PlanarWL.Tutte.Fary.StraightenOccupiedBend → PlanarWL.Tutte.FaryWithChosenFace :=
  PlanarWL.Tutte.Fary.faryWithChosenFace_of_occupied

example : PlanarWL.Tutte.FaryWithChosenFace := PlanarWL.Tutte.faryWithChosenFace

example : PlanarWL.Tutte.ThreeConnectedWeightedTutte → PlanarWL.Tutte.ConvexBarycentricEmbedding :=
  PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected

example : PlanarWL.Tutte.ThreeConnectedWeightedTutte → PlanarWL.Tutte.RegularDiskTutte :=
  fun tutte => PlanarWL.Tutte.regularDiskTutte_of_barycentric
    (PlanarWL.Tutte.barycentricEmbedding_of_convex (PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected tutte))

example : PlanarWL.Tutte.ConvexBarycentricEmbedding → PlanarWL.Tutte.BarycentricEmbedding :=
  PlanarWL.Tutte.barycentricEmbedding_of_convex

example : PlanarWL.Tutte.PlaneSubdivisionFaces := PlanarWL.Tutte.planeSubdivisionFaces

example : PlanarWL.Tutte.AlternatingDiskPaths := PlanarWL.Tutte.alternatingDiskPaths

example : PlanarWL.Article.WhitneyPolyhedralFaces := PlanarWL.Article.whitneyPolyhedralFaces

example : PlanarWL.Tutte.PlaneDualDeletion := PlanarWL.Tutte.planeDualDeletion

example : PlanarWL.Article.WhitneyFaceIntersections := PlanarWL.Article.whitneyFaceIntersections
example : PlanarWL.PlanarMinorClosure := PlanarWL.planarMinorClosure
example : PlanarWL.Article.WhitneyOriginalFaces := PlanarWL.Article.whitneyOriginalFaces

example : PlanarWL.PlanarMinorClosure → PlanarWL.BipartiteMinorEdgeBound :=
  fun minors => PlanarWL.bipartiteMinorEdgeBound_of_euler minors PlanarWL.Tutte.planeSubdivisionFaces

example : PlanarWL.BipartiteMinorEdgeBound → PlanarWL.ForbidsK33Minor :=
  PlanarWL.forbidsK33_of_bipartiteMinorEdgeBound

example : PlanarWL.TriconnectedPieces → PlanarWL.IdentifiesUncoloredPlanars PlanarWL.TwoEquivalent :=
  PlanarWL.Article.kiefer738Planar

example : PlanarWL.Tutte.BarycentricEmbedding → PlanarWL.Article.KieferNeuenFacialTriple :=
  PlanarWL.Article.kieferNeuenFacialTriple_of_barycentric

example : PlanarWL.Article.KieferNeuenComponentCatalogue → PlanarWL.Article.KieferNeuenTypeIII :=
  PlanarWL.Article.kieferNeuenTypeIII_of_catalogue

example : PlanarWL.Article.KieferNeuenComponentCatalogue → PlanarWL.Tutte.ThreeConnectedWeightedTutte →
    PlanarWL.Article.PublishedDiskResults := PlanarWL.Article.PublishedDiskResults.of_catalogue

example : PlanarWL.Article.KieferNeuenComponentCatalogue := PlanarWL.Article.kieferNeuenComponentCatalogue
example : PlanarWL.Article.KieferNeuenTypeIII := PlanarWL.Article.kieferNeuenTypeIII
/- Los cuerpos de la prueba de identificación deben alcanzar las demostraciones
de los quince resultados, incluso en los pasos que se obtienen por especialización. -/
run_cmd do
  let env ← getEnv
  let main := ``PlanarWL.Article.iso_of_stableHistogram_of_planar
  let mut pending := #[main]
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some index := env.getModuleIdxFor? name | continue
    unless `PlanarWL |>.isPrefixOf env.header.moduleNames[index.toNat]! do continue
    if let some body := (env.checked.get.find? name).bind (·.value? true) then
      pending := pending ++ body.getUsedConstants
  for needed in #[``PlanarWL.Tutte.polygonJordan, ``PlanarWL.Tutte.faryWithChosenFace,
      ``PlanarWL.Tutte.barycentricEmbedding_of_convex, ``PlanarWL.forbidsK33_of_bipartiteMinorEdgeBound,
      ``PlanarWL.Article.kiefer738Planar, ``PlanarWL.Article.kieferNeuenClassification_of_published,
      ``PlanarWL.Core.izmestievPolarVolume, ``PlanarWL.bipartiteMinorEdgeBound_of_euler,
      ``PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected, ``PlanarWL.Tutte.planeSubdivisionFaces,
      ``PlanarWL.Tutte.alternatingDiskPaths, ``PlanarWL.Article.whitneyPolyhedralFaces,
      ``PlanarWL.Tutte.planeDualDeletion, ``PlanarWL.Article.whitneyFaceIntersections, ``PlanarWL.Article.whitneyOriginalFaces,
      ``PlanarWL.planarMinorClosure, ``PlanarWL.PairDetection.detects_separating_pair,
      ``PlanarWL.Article.kieferNeuenFacialTriple_of_barycentric, ``PlanarWL.Article.oneColorMinimumDegreeCatalogue,
      ``PlanarWL.Tutte.threeConnectedWeightedTutte, ``PlanarWL.Tutte.DiskNetwork.nonzero_moment,
      ``PlanarWL.Tutte.StrictConvexRim.alternating_coefficients, ``PlanarWL.Tutte.no_alternation_in_collar,
      ``PlanarWL.Tutte.contact_model_of_signed_current, ``PlanarWL.Article.kieferNeuenComponentCatalogue] do
    unless visited.contains needed do throwError "Falta la dependencia {needed} en la identificación planar"
  let (_, result) := ((CollectAxioms.collect main).run env).run {}
  for premise in #[``PlanarWL.PairDetection.TwoColorCycleRigidity, ``PlanarWL.RemainingPieces,
      ``PlanarWL.Tutte.Fary.StraightenOccupiedBend] do
    if result.visited.contains premise then throwError "La identificación depende de {premise}"
  unless (getStructureInfo env ``PlanarWL.Article.PublishedDiskResults).fieldNames.isEmpty do
    throwError "PublishedDiskResults vuelve a pedir un resultado"
  let localDeps := result.visited.toList.filter fun n =>
    (env.getModuleIdxFor? n).any fun i => `PlanarWL |>.isPrefixOf env.header.moduleNames[i.toNat]!
  let theorems := localDeps.countP fun n => (env.checked.get.find? n).any ConstantInfo.isTheorem
  logInfo m!"La identificación alcanza {localDeps.length} declaraciones propias, incluidos {theorems} teoremas, al recorrer tipos y cuerpos."

example : PlanarWL.Tutte.ThreeConnectedWeightedTutte := PlanarWL.Tutte.threeConnectedWeightedTutte
example : PlanarWL.Tutte.ConvexBarycentricEmbedding := PlanarWL.Tutte.convexBarycentricEmbedding
example : PlanarWL.Article.PublishedDiskResults := {}
example (h : PlanarWL.Tutte.ThreeConnectedWeightedTutte) : PlanarWL.UncoloredPlanarDimensionTwo :=
  PlanarWL.Article.planarDimensionTwo_of_weightedTutte (tutte := h)
example : PlanarWL.UncoloredPlanarDimensionTwo := PlanarWL.Article.planarDimensionTwo
example {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (planar : PlanarWL.Planar G)
    (hist : PlanarWL.stableHistogram (PlanarWL.uncolored G) = PlanarWL.stableHistogram (PlanarWL.uncolored H)) :
    Nonempty (G ≃g H) := PlanarWL.Article.iso_of_stableHistogram_of_planar G H planar hist

open PlanarWL in
/-- Aplicación con el dibujo y las rondas finitas como datos de entrada. -/
example {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V → ℝ × ℝ) (inj : Function.Injective p)
    (clear : ∀ u v x, G.Adj u v → x ≠ u → x ≠ v → p x ∉ openSegment ℝ (p u) (p v))
    (edges : ∀ u v x y, G.Adj u v → G.Adj x y → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) →
      Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p x) (p y)))
    (same : ∀ t, bag (fun z : V × V => two (uncolored G) t z.1 z.2) =
      bag (fun z : W × W => two (uncolored H) t z.1 z.2)) : Nonempty (G ≃g H) :=
  Article.iso_of_stableHistogram_of_planar G H ⟨p, inj, clear, edges⟩
    ((twoEquivalent_iff_stableHistogram _ _).mp same)

section
open PlanarWL
variable {V W : Type} [Fintype V] [Fintype W] (G : Graph V) (H : Graph W)

/-- En una comparación finita hay una ronda a partir de la cual el histograma
de esa ronda decide exactamente la igualdad de los histogramas de perfiles. -/
example : ∃ r : ℕ, ∀ t ≥ r,
    (bag (fun p : V × V => two G t p.1 p.2) = bag (fun p : W × W => two H t p.1 p.2)) ↔
    stableHistogram G = stableHistogram H := by
  obtain ⟨r, distinguish⟩ := exists_comparison_round G H
  refine ⟨r, fun t le => ⟨?_, fun h => ((twoEquivalent_iff_stableHistogram G H).mpr h) t⟩⟩
  intro hist
  obtain ⟨e, he⟩ := (bag_eq_iff _ _).mp hist
  exact (twoEquivalent_iff_stableHistogram G H).mp (twoEquivalent_iff.mpr
    ⟨e, fun p => distinguish p (e p) (two_truncate le (he p))⟩)

/-- Criterio de parada con nombres comunes. Si ningún par de entradas
con el mismo color se separa en la ronda siguiente, ya se puede comparar. -/
example (r : ℕ) (stable : ∀ a b c d, two G r a b = two H r c d →
    two G (r+1) a b = two H (r+1) c d) :
    (bag (fun p : V × V => two G r p.1 p.2) = bag (fun p : W × W => two H r p.1 p.2)) ↔
    stableHistogram G = stableHistogram H := by
  have persists (t : ℕ) : ∀ a b c d, two G r a b = two H r c d → two G t a b = two H t c d := by
    induction t with
    | zero => exact fun _ _ _ _ h => two_truncate (Nat.zero_le r) h
    | succ t ih =>
      intro a b c d h
      obtain ⟨f, hf⟩ := (bag_eq_iff _ _).mp (congrArg Prod.snd (stable a b c d h))
      exact Prod.ext (ih a b c d h) (bag_congr f fun z =>
        Prod.ext (ih _ _ _ _ (congrArg Prod.fst (hf z))) (ih _ _ _ _ (congrArg Prod.snd (hf z))))
  refine ⟨?_, fun h => ((twoEquivalent_iff_stableHistogram G H).mpr h) r⟩
  intro hist
  obtain ⟨e, he⟩ := (bag_eq_iff _ _).mp hist
  exact (twoEquivalent_iff_stableHistogram G H).mp fun t =>
    bag_congr e fun p => persists t _ _ _ _ (he p)
end

example : PlanarWL.Tutte.ThreeConnectedWeightedTutte → PlanarWL.UncoloredPlanarDimensionTwo :=
  PlanarWL.Article.planarDimensionTwo_of_weightedTutte

example : PlanarWL.PairDetection.TwoColorCycleRigidity → PlanarWL.PlanarMinorClosure →
    PlanarWL.TriconnectedPieces → PlanarWL.IdentifiesUncoloredPlanars PlanarWL.TwoEquivalent :=
  PlanarWL.Article.kiefer738Planar_of_structure

example : PlanarWL.Article.KieferNeuenFacialTriple → PlanarWL.Article.KieferNeuenTypeIII →
    PlanarWL.Article.KieferNeuenClassification :=
  fun triple shapes =>
    PlanarWL.Article.kieferNeuenClassification_of_published triple PlanarWL.Tutte.planeSubdivisionFaces shapes

example (tutte : PlanarWL.Tutte.BarycentricEmbedding)
    (excludesK33 : PlanarWL.ForbidsK33Minor) : PlanarWL.Article.PlaneTheorems :=
  ⟨tutte, excludesK33⟩

/-- La entrada pública acepta la bibliografía y los datos de las dos
entradas que compara el enunciado principal del artículo. -/
example (books : PlanarWL.Article.PublishedDiskResults) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (planar : PlanarWL.Planar G)
    (histogram : PlanarWL.stableHistogram (PlanarWL.uncolored G) = PlanarWL.stableHistogram (PlanarWL.uncolored H)) :
    Nonempty (G ≃g H) :=
  PlanarWL.Article.iso_of_stableHistogram_of_published books G H planar histogram

example (books : PlanarWL.Article.PublishedDiskResults) : PlanarWL.UncoloredPlanarDimensionTwo :=
  PlanarWL.Article.planarDimensionTwo_of_published books

#check PlanarWL.Article.planarDimensionTwo_of_article
#check PlanarWL.Article.iso_of_stableHistogram
#check PlanarWL.Article.TypeII.orbits_of_plane_theorems
#check PlanarWL.Core.Solid.polytopeModel
#check PlanarWL.Article.cornerGram_of_polar_volume
#check PlanarWL.Article.cornerGram_on_candidate
#print PlanarWL.Core.IzmestievPolarVolume
namespace PlaneLensAudit
open PlanarWL PlanarWL.Tutte
open scoped Classical
private def slot : Fin 2 ⊕ Fin 2 → ZMod 4
  | .inl b => if b=0 then 0 else 2
  | .inr e => if e=0 then 1 else 3

private def label : (Fin 2 ⊕ Fin 2) ↪ ZMod 4 := ⟨slot,by
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> decide⟩

private def K := (polygonGraph 4).comap label

private theorem incidence (a e : Fin 2) : K.Adj (.inl a) (.inr e) := by
  change label _ ≠ label _ ∧ (_ = _ + 1 ∨ _ = _ + 1)
  fin_cases a <;> fin_cases e <;> decide

private noncomputable def pos : Fin 2 ⊕ Fin 2 → ℝ × ℝ := fun x => Complex.equivRealProdLm (ZMod.stdAddChar (label x))

private theorem square_drawing : Drawing K pos := restrict_drawing label (fun {_ _} h => h)
  ((regularRim_strictConvex (n:=4) (by decide)).drawing (by decide))

/-- Dos esquinas y dos marcas distintas con los mismos extremos, dibujadas
en los vértices alternados de un cuadrado. Ambas regiones tienen longitud dos. -/
private theorem square_lens : ∃ m, m=2 ∧ ∃ M : SubdivisionFaceMap K pos m, ∀ f, (M.face f).length=2 := by
  classical
  have left (a b : Fin 2) : ¬K.Adj (.inl a) (.inl b) := by
    change ¬(label _ ≠ label _ ∧ (_ = _ + 1 ∨ _ = _ + 1))
    fin_cases a <;> fin_cases b <;> decide
  have right (e f : Fin 2) : ¬K.Adj (.inr e) (.inr f) := by
    change ¬(label _ ≠ label _ ∧ (_ = _ + 1 ∨ _ = _ + 1))
    fin_cases e <;> fin_cases f <;> decide
  have ends (e : Fin 2) : ∃ a b : Fin 2, a≠b ∧ ∀ v, K.Adj (.inr e) (.inl v) ↔ v=a ∨ v=b := by
    refine ⟨0,1,by decide,fun v => ⟨fun _ => ?_,fun _ => (incidence v e).symm⟩⟩
    fin_cases v <;> decide
  have connected (D : Finset (Fin 2 ⊕ Fin 2)) (small : D.card≤1) : (K.induce {v | v∉D}).Preconnected := by
    have live (i : Fin 2 ↪ (Fin 2 ⊕ Fin 2)) : ∃ j, i j∉D := by
      by_contra! h
      exact (by decide : (0 : Fin 2) ≠ 1) (i.injective (Finset.card_le_one.mp small _ (h 0) _ (h 1)))
    obtain ⟨a,ha⟩ := live Function.Embedding.inl
    obtain ⟨e,he⟩ := live Function.Embedding.inr
    let J := K.induce {v | v∉D}
    let base : {v | v∉D} := ⟨Sum.inl a,ha⟩
    let mid : {v | v∉D} := ⟨Sum.inr e,he⟩
    have reach (x : {v | v∉D}) : J.Reachable base x := by
      obtain ⟨b|f,h⟩ := x
      · exact (show J.Adj base mid from incidence a e).reachable.trans (show J.Adj mid ⟨.inl b,h⟩ from (incidence b e).symm).reachable
      · exact (show J.Adj base ⟨.inr f,h⟩ from incidence a f).reachable
    exact fun x y => (reach x).symm.trans (reach y)
  obtain ⟨m,count,⟨M⟩⟩ := planeSubdivisionFaces K pos square_drawing left right ends (by decide) connected
  refine ⟨m,by simpa using count,M,fun f => ?_⟩
  have upper := Fintype.card_le_of_injective _ (M.face f).corner.injective
  simp only [ZMod.card,Fintype.card_fin] at upper
  exact le_antisymm upper (M.face f).two

private def firstMark : Fin 1 ↪ Fin 2 := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
private def remainingPath := K.comap (Sum.map id firstMark)

/-- Borrar uno de los dos caminos de la lente cuadrada fusiona la cara
interior y la exterior. El otro camino conserva sus dos semiaristas. -/
example : ∃ M : SubdivisionFaceMap K pos 2, M.region 0 ≠ M.region 1 ∧
    ∀ z ∈ M.region 0, ∀ w ∈ M.region 1,
      let trace := drawingTrace remainingPath (pos ∘ Sum.map id firstMark)
      connectedComponentIn traceᶜ z = connectedComponentIn traceᶜ w := by
  obtain ⟨_,rfl,M,_⟩ := square_lens
  refine ⟨M,M.region_injective.ne (by decide),?_⟩
  intro z hz w hw
  have all : (Finset.univ.filter fun i => (M.face i).OnRim (.inr 1)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [M.twice]
    decide
  have incident (i : Fin 2) : (M.face i).OnRim (.inr 1) := by
    have member : i ∈ Finset.univ.filter (fun k => (M.face k).OnRim (.inr 1)) := by simp [all]
    exact (Finset.mem_filter.mp member).2
  have gone : (1 : Fin 2) ∉ Set.range firstMark := by
    rintro ⟨f,h⟩
    exact (by decide : (0 : Fin 2) ≠ 1) h
  exact DualDeletion.same_region_of_chain (keep := firstMark) (J := remainingPath) M square_drawing
    (fun _ _ => Iff.rfl) hz hw (.single ⟨1,gone,incident 0,incident 1⟩)

end PlaneLensAudit

namespace DiskPathAudit

open PlanarWL PlanarWL.Tutte

/-- En un cuadrilátero dibujado, una cuerda directa entre 0 y 2 obliga a
un paseo de 1 a 3 en el mismo lado a visitar uno de los extremos de la cuerda. -/
example {X : Type} [Fintype X] {J : SimpleGraph X} {p : X → ℝ × ℝ} (draw : Drawing J p)
    {u : ZMod 4 → ℝ × ℝ} (rim : Drawing (polygonGraph 4) u) {z : ℝ × ℝ} (off : z ∉ boundaryTrace u id)
    {a b c d : X} (pa : p a = u 0) (pb : p b = u 1) (pc : p c = u 2) (pd : p d = u 3)
    (edge : J.Adj a c) (inside : openSegment ℝ (p a) (p c) ⊆ connectedComponentIn (boundaryTrace u id)ᶜ z)
    (walk : J.Walk b d) (sameSide : DiskPaths.WalkInRegion p walk (connectedComponentIn (boundaryTrace u id)ᶜ z)) :
    a ∈ walk.support ∨ c ∈ walk.support := by
  let chord : J.Walk a c := .cons edge .nil
  have within : DiskPaths.WalkInRegion p chord (connectedComponentIn (boundaryTrace u id)ᶜ z) := by
    intro h hh
    change h < 1 at hh
    obtain rfl : h = 0 := by omega
    exact inside
  obtain ⟨x,hx,hit⟩ := alternating_walks_meet (by decide) rim off draw
    (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) pa pb pc pd chord walk within sameSide
  have ends : x = a ∨ x = c := by simpa [chord] using hx
  rcases ends with rfl|rfl
  · exact Or.inl hit
  · exact Or.inr hit

end DiskPathAudit

namespace CubeFaceAudit

open PlanarWL PlanarWL.Article PlanarWL.Article.Polytope PlanarWL.Core PlanarWL.Tutte Matrix Set
open scoped Classical

private abbrev CubeNode := Node Solid.cube.graph
private abbrev trace (q : CubeNode → ℝ × ℝ) := drawingTrace (subdivision Solid.cube.graph 1) q

private theorem square_region {q : CubeNode → ℝ × ℝ} (draw : Drawing (subdivision Solid.cube.graph 1) q)
    (n : Vec) (C : Finset (Fin 8)) (large : 3 ≤ C.card)
    (score : ∀ v, Solid.cube.vertexMatrix v ⬝ᵥ n = if v ∈ C then 1 else -1) :
    ∃ z ∉ trace q, ∀ v, q (.inl v) ∈ frontier (connectedComponentIn (trace q)ᶜ z) ↔ v ∈ C := by
  let F : Support Solid.cube.vertexMatrix := ⟨n,fun v => by rw [score]; split <;> norm_num⟩
  have corners (v : Fin 8) : v ∈ F.corners ↔ v ∈ C := by
    change Solid.cube.vertexMatrix v ⬝ᵥ n = 1 ↔ _
    by_cases h : v ∈ C <;> norm_num [score,h]
  have same : F.corners = (↑C : Set (Fin 8)) := Set.ext corners
  have card : Fintype.card F.corners = C.card :=
    (Fintype.card_congr (Equiv.setCongr same)).trans (Fintype.card_coe C)
  obtain ⟨z,off,rim,_⟩ := F.drawing_face ⟨Solid.cube.polytopeModel.vertices,Solid.cube.polytopeModel.edges⟩
    (by omega) draw
  exact ⟨z,off,fun v => (rim v).trans (corners v)⟩

/-- Las cuatro esquinas con primera coordenada −1 delimitan una región
en cualquier dibujo de la subdivisión simple del cubo. -/
private theorem left_face {q : CubeNode → ℝ × ℝ} (draw : Drawing (subdivision Solid.cube.graph 1) q) :
    ∃ z ∉ trace q, ∀ v : Fin 8, q (.inl v) ∈ frontier (connectedComponentIn (trace q)ᶜ z) ↔ v.val < 4 := by
  let C : Finset (Fin 8) := {0,1,2,3}
  have inC (v : Fin 8) : v ∈ C ↔ v.val < 4 := by fin_cases v <;> decide
  obtain ⟨z,off,rim⟩ := square_region draw ![-1,0,0] C (by decide) (by
    intro v
    simp only [inC]
    fin_cases v <;> norm_num [Solid.vertexMatrix, coordinateMatrix, Solid.coords, point, eval,
      dotProduct, Fin.sum_univ_three, show (![-1,0,0] : Vec) 2 = 0 from rfl])
  exact ⟨z,off,fun v => (rim v).trans (inC v)⟩

/-- En el cubo, las caras de primera o segunda coordenada −1 son distintas.
Sus fronteras tienen exactamente las esquinas 0 y 1 en común. -/
example {q : CubeNode → ℝ × ℝ} (draw : Drawing (subdivision Solid.cube.graph 1) q) :
    ∃ z ∉ trace q, ∃ w ∉ trace q,
      connectedComponentIn (trace q)ᶜ z ≠ connectedComponentIn (trace q)ᶜ w ∧
      ∀ v : Fin 8, q (.inl v) ∈ frontier (connectedComponentIn (trace q)ᶜ z) ∩
        frontier (connectedComponentIn (trace q)ᶜ w) ↔ v = 0 ∨ v = 1 := by
  let D : Finset (Fin 8) := {0,1,4,5}
  have inD (v : Fin 8) : v ∈ D ↔ v.val % 4 < 2 := by fin_cases v <;> decide
  obtain ⟨z,hz,left⟩ := left_face draw
  obtain ⟨w,hw,right⟩ := square_region draw ![0,-1,0] D (by decide) (by
    intro v
    simp only [inD]
    fin_cases v <;> norm_num [Solid.vertexMatrix, coordinateMatrix, Solid.coords, point, eval,
      dotProduct, Fin.sum_univ_three, show (![0,-1,0] : Vec) 2 = 0 from rfl])
  have distinct : connectedComponentIn (trace q)ᶜ z ≠ connectedComponentIn (trace q)ᶜ w := by
    intro eq
    have on := (left 2).mpr (by decide)
    rw [eq] at on
    exact (by decide : (2 : Fin 8) ∉ D) ((right 2).mp on)
  have ends (v : Fin 8) (h : v = 0 ∨ v = 1) : q (.inl v) ∈
      frontier (connectedComponentIn (trace q)ᶜ z) ∩ frontier (connectedComponentIn (trace q)ᶜ w) := by
    rcases h with rfl|rfl <;> exact ⟨(left _).mpr (by decide),(right _).mpr (by decide)⟩
  have model := Solid.cube.polytopeModel
  have onlyEnds := whitneyFaceIntersections Solid.cube.graph Solid.cube.vertexMatrix model.origin model.vertices
    model.edges q draw z hz w hw distinct 0 1 (by decide) (ends 0 (Or.inl rfl)) (ends 1 (Or.inr rfl))
  exact ⟨z,hz,w,hw,distinct,fun v => ⟨onlyEnds v,ends v⟩⟩

/-- En cualquier dibujo plano del cubo original hay seis regiones distintas.
Una de ellas tiene por esquinas exactamente los vértices 0, 1, 2 y 3. -/
example {q : Fin 8 → ℝ × ℝ} (draw : Drawing Solid.cube.graph q) :
    ∃ M : OriginalFaceMap Solid.cube.graph Solid.cube.vertexMatrix q 6,
      Function.Injective M.region ∧ ∃ i, ∀ v : Fin 8, v ∈ range (M.face i).corner ↔ v.val < 4 := by
  classical
  let P : Skeleton Solid.cube.graph Solid.cube.vertexMatrix :=
    ⟨Solid.cube.polytopeModel.vertices,Solid.cube.polytopeModel.edges⟩
  obtain ⟨m,count,M,distinct⟩ := P.original_face_map Solid.cube.polytopeModel.origin draw
  have degree (v : Fin 8) : Solid.cube.graph.degree v = 3 := by
    have neighbors : Solid.cube.graph.neighborFinset v = Solid.cube.neighbors v :=
      Finset.ext (Solid.cube.graph.mem_neighborFinset v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree,neighbors]
    fin_cases v <;> decide
  have sum := Solid.cube.graph.sum_degrees_eq_twice_card_edges
  simp only [degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    SimpleGraph.edgeFinset_card] at sum
  change 8 * 3 = 2 * Fintype.card Solid.cube.graph.edgeSet at sum
  change m + 8 = Fintype.card Solid.cube.graph.edgeSet + 2 at count
  obtain rfl : m = 6 := by omega
  obtain ⟨p,subdraw,original,same⟩ := midpoint_subdivision draw
  obtain ⟨z,off,corners⟩ := left_face subdraw
  change z ∉ drawingTrace (subdivision Solid.cube.graph 1) p at off
  rw [same] at off
  obtain ⟨i,eq⟩ := M.complete z off
  refine ⟨M,distinct,i,fun v => ?_⟩
  rw [←M.boundary,←eq,←same,←original v]
  exact corners v

end CubeFaceAudit

#print axioms PlanarWL.Core.Solid.polarVolume_contDiffAt
#print axioms PlanarWL.Core.izmestievPolarVolume
#check PlanarWL.Tutte.polygonJordan_two_components
#print axioms PlanarWL.Tutte.planeEulerFormula
#print axioms PlanarWL.Tutte.planeFacialCycleTheorem
#print axioms PlanarWL.Tutte.planeSubdivisionFaces
#print axioms PlanarWL.Tutte.alternating_walks_meet
#print axioms PlanarWL.Tutte.alternatingDiskPaths
#print axioms PlanarWL.Article.whitneyPolyhedralFaces
#print axioms PlanarWL.Tutte.planeDualDeletion
#print axioms PlanarWL.Tutte.DualDeletion.same_region_of_chain
#print axioms PlanarWL.Article.whitneyFaceIntersections
#print axioms PlanarWL.Article.whitneyOriginalFaces
#print axioms PlanarWL.planarMinorClosure
#print axioms PlanarWL.Tutte.polygonJordan
#print axioms PlanarWL.Tutte.faryWithChosenFace
#check PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected
#print axioms PlanarWL.Tutte.convexBarycentricEmbedding_of_threeConnected
#check PlanarWL.Tutte.barycentricEmbedding_of_convex
#print axioms PlanarWL.Tutte.barycentricEmbedding_of_convex
#check PlanarWL.bipartiteMinorEdgeBound_of_euler
#print axioms PlanarWL.bipartiteMinorEdgeBound_of_euler
#check PlanarWL.forbidsK33_of_bipartiteMinorEdgeBound
#print axioms PlanarWL.forbidsK33_of_bipartiteMinorEdgeBound
#print axioms PlanarWL.PairDetection.ThetaThree.planar
#print axioms PlanarWL.PairDetection.not_twoColorCycleRigidity
#print axioms PlanarWL.PairDetection.detects_separating_pair
#print axioms PlanarWL.AdjacencySpectrum.preconnected_of_closed_walks
#check PlanarWL.Article.kiefer738Planar
#print axioms PlanarWL.Article.kiefer738Planar
#check PlanarWL.identifies_of_minor_closed
#print axioms PlanarWL.identifies_of_minor_closed
#check PlanarWL.Article.kiefer738Planar_of_structure
#print axioms PlanarWL.Article.kiefer738Planar_of_structure
#print axioms PlanarWL.Article.typeII_of_degree_two
#print axioms PlanarWL.Article.typeII_of_two_faces
#print axioms PlanarWL.Article.kieferNeuenTypeIIIConnected_of_catalogue
#print axioms PlanarWL.Article.kieferNeuenTypeIII_of_catalogue
#print axioms PlanarWL.Article.kieferNeuenFacialTriple_of_barycentric
#print axioms PlanarWL.Article.starRoot_of_facial_triple
#print axioms PlanarWL.Article.kieferNeuenClassification_of_published
#print PlanarWL.Article.PlaneTheorems
#print PlanarWL.Article.PublishedResults
#check PlanarWL.Article.planarDimensionTwo_relative
#check PlanarWL.Article.iso_of_stableHistogram_relative
#check PlanarWL.Article.pole_drawings_of_plane_theorems
#check PlanarWL.Article.planarDimensionTwo_of_patch_geometry
#check PlanarWL.Article.planarDimensionTwo_of_polyhedral_geometry
#check PlanarWL.Article.iso_of_stableHistogram_of_polyhedral_geometry
#print PlanarWL.Article.PublishedDiskResults
#print PlanarWL.Article.RingPatchGeometry
#print PlanarWL.Article.PolyhedralPatchGeometry
#print PlanarWL.Article.PolyhedralRowGeometry
#print PlanarWL.Article.PolyhedralAxialCases
#check PlanarWL.Article.iso_of_stableHistogram_of_axial_cases
#check PlanarWL.Article.polyhedral_axial_cases_of_published
#check PlanarWL.Article.planarDimensionTwo_of_published
#check PlanarWL.Article.iso_of_stableHistogram_of_published
#print axioms PlanarWL.Article.iso_of_stableHistogram_of_catalogue
#print axioms PlanarWL.Article.kieferNeuenComponentCatalogue
#print axioms PlanarWL.Article.kieferNeuenTypeIII
#print axioms PlanarWL.Tutte.threeConnectedWeightedTutte
#print axioms PlanarWL.Article.planarDimensionTwo
#print axioms PlanarWL.Article.iso_of_stableHistogram_of_planar
#print axioms PlanarWL.Article.iso_of_stableHistogram_of_weightedTutte
#print axioms PlanarWL.Article.iso_of_stableHistogram_of_published
#check PlanarWL.one_does_not_identify_uncolored_planars
#check PlanarWL.one_does_not_identify_planars
#check PlanarWL.planarDimensionTwo_of_remaining
#check PlanarWL.twoTree_identified
#check PlanarWL.kieferReduction_of_structure
#check PlanarWL.planarDimensionTwo_of_structure
