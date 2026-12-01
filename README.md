# Dimensión Weisfeiler–Leman 2 de los grafos planares en Lean

El teorema `PlanarWL.Article.planarDimensionTwo` demuestra que la dimensión
Weisfeiler–Leman de los grafos simples planares finitos con colores iniciales
uniformes es exactamente **2**. Si el histograma estable de 2-WL de uno de
estos grafos coincide con el de cualquier grafo simple finito, los dos son
isomorfos. El teorema se aplica también a grafos vacíos y desconexos.
[Teorema de dimensión e identificación](PlanarWL/ArticleRelative.lean#L438-L447) ·
[Definición de dimensión y de histograma](PlanarWL/Dimension.lean).

La hipótesis `Planar G` pide que exista un dibujo inyectivo en el plano
con aristas rectas, interiores de aristas distintas disjuntos y ningún tercer
vértice en el interior de una arista. Si se parte de un dibujo por curvas,
el paso de Fáry–Wagner a esta definición queda por formalizar.
[Definición de planaridad](PlanarWL/Planarity.lean#L14-L22).

## Verificar la demostración

Con Elan instalado, ejecuta estos comandos desde la raíz de esta copia.
El primero descarga los objetos precompilados de mathlib. La versión de
Lean es 4.19.0 y el manifiesto fija las revisiones de las nueve dependencias.
[Versión de Lean](lean-toolchain) · [Manifiesto de Lake](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Recheck.lean
```

`Audit.lean` comprueba que se hayan importado todos los módulos de la biblioteca
y recorre las dependencias de sus declaraciones. Para los dos teoremas finales,
los axiomas transitivos son `propext`, `Classical.choice` y `Quot.sound`.
`Recheck.lean` envía de nuevo al núcleo de Lean los términos compilados de la
biblioteca, en orden de importación, y comprueba que se reconstruyen ambos teoremas.
[Auditoría](Audit.lean) · [Comprobación por el núcleo](Recheck.lean).

## Los quince resultados de la demostración

La numeración corresponde al desarrollo de la prueba. El teorema final se
demuestra mediante `planarDimensionTwo_of_published {}`. La estructura que
representa `{}` tiene cero campos. Estos módulos demuestran los resultados
que se usaban como hipótesis en las etapas intermedias.

| N.º | Resultado | Fuente Lean |
| ---: | --- | --- |
| 1 | Separación por una poligonal simple cerrada | [Jordan poligonal](PlanarWL/PolygonJordan.lean) |
| 2 | Elección de la cara exterior de un dibujo rectilíneo | [Fáry con cara prescrita](PlanarWL/FaryWood.lean) |
| 3 | Dibujo baricéntrico con frontera regular | [Tutte con frontera regular](PlanarWL/RegularTutte.lean) |
| 4 | Exclusión de K₃,₃ como menor | [Ramas de contacto](PlanarWL/ContactBranches.lean) |
| 5 | Reducción de la identificación a piezas 3-conexas coloreadas y sus órbitas | [Separadores](PlanarWL/PairSeparatorTheorem.lean) · [Menores](PlanarWL/PlanarMinorClosure.lean) · [Reducción](PlanarWL/KieferReduction.lean) |
| 6 | Clasificación de la pieza coloreada y del soporte de tipo III | [Terna facial](PlanarWL/FacialTriple.lean) · [Catálogo](PlanarWL/OneColorClassification.lean) · [Tipo III](PlanarWL/TypeIIIClassification.lean) |
| 7 | Hessiano del volumen polar para los nueve núcleos | [Especialización de Izmestiev](PlanarWL/IzmestievTheorem.lean) |
| 8 | Cota de Euler para un menor bipartito simple de al menos tres vértices | [Menores bipartitos](PlanarWL/BipartiteMinorEuler.lean) |
| 9 | Dibujo baricéntrico con frontera estrictamente convexa | [Tutte para pesos positivos](PlanarWL/WeightedTutte.lean) · [Reducción al disco](PlanarWL/TutteEmbedding.lean) |
| 10 | Fórmula de Euler, ciclos e incidencias de caras del dibujo subdividido | [Ciclos faciales](PlanarWL/PlaneFacialCycles.lean) |
| 11 | Intersección de caminos con extremos alternados en el mismo lado | [Caminos en un disco](PlanarWL/AlternatingDiskPaths.lean) |
| 12 | Las esquinas de una cara de la subdivisión pertenecen a una faceta expuesta | [Plano soporte](PlanarWL/WhitneySubdivision.lean) |
| 13 | Fusión de caras al borrar aristas | [Contracción en el dual](PlanarWL/PlaneDualContraction.lean) |
| 14 | Dos caras distintas en la subdivisión simple comparten a lo sumo dos esquinas originales | [Intersecciones de Whitney](PlanarWL/WhitneyIntersections.lean) |
| 15 | Existencia del mapa facial con ciclos, facetas e incidencias del núcleo sin subdividir | [Mapa facial original](PlanarWL/WhitneyOriginalMap.lean) |
