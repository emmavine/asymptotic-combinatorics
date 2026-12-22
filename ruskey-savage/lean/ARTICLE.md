# Correspondence with the article

The article is *Every matching of a high-dimensional hypercube extends to a Hamilton cycle*. All the numbers of the article that
appear in this repository are in this file. They refer to the version of the article of 22 December 2026 and have to be updated if the
numbering changes. The files are in `RuskeySavage/`. The prefix `Combined.` of the names is omitted, except in names that begin with
`RuskeySavage.`.

## Sections and folders

| Section of the article | Folder |
|---|---|
| 3. The cube, three cases, and three theorems | `Cases/`, `Statements/` |
| 4. Tools: prescribing degrees at random | `Tools/` |
| 5. A spread reserve | `Reserve/` |
| 6. An ordering of the vertices | `Ordering/` |
| 7. Rounding to a grid, and where cycles close | `Grid/` |
| 8. Selecting edges: the statement | `Statements/Selection.lean`, `Selection/Data.lean` |
| 9. Selecting edges in one tree | `Selection/` |
| 10. Combining the ranks | `Selection/` |
| 11. Proof of the selection theorem | `Selection/`, `Selection/Lists/` |
| 12. Restoring the degrees | `Flow/` |
| 13. From the selection to disjoint paths | `Paths/` |
| 14. Crossing between two half-cubes | `Crossing/` |
| 15. Levels | `Levels/` |
| 16. Reversible local changes of a matching | `Circuits/` |
| 17. Forcing cycles through landmarks | `Landmarks/` |
| 18. Merging the cycles | `Merging/` |
| 19. A nearly full direction | `NearlyFull/` |
| Appendix A. Standard tools, with proofs | `Tools/`, `Foundations/` |

`Basic/` contains the definitions common to all sections, `Foundations/` the elementary lemmas and the known theorems, `Assembly/`
and `Main.lean` the end of the proof.

## Statements

| Article | Lean | File | Differences known to us |
|---|---|---|---|
| Theorem 1 (main theorem) | `AsymptoticRS` (statement), `asymptoticRS` | `Statement.lean`, `Main.lean` |  |
| Proposition 3.1 (Three cases) | `Proofs.three_cases` | `Cases/ThreeCases.lean` | for $n\ge3$, with $\min(2^{n/1000},N/100)$ in (c) |
| Lemma 3.4 (The lists are long) | `toolLists`, `Detour.goodPair` | `Tools/ListsAndGaps.lean`, `Basic/Regions.lean` | that the rows are disjoint is not stated |
| Definition 3.6 (Prepared linear forest) | `FinalData` (`Wiring`, `ManyTypes`) | `Statements/PreparedForest.lean` | available links are the pairs of positive weight |
| Proposition 4.2 (Poincaré inequality in a region) | `toolPoincare`, `toolTwoValues` | `Tools/ListsAndGaps.lean` |  |
| Lemma 4.3 (Poincaré inequality with relays), Lemma 4.5 (Lower bounds for the spectral gap) | `toolRelay`, `Proofs.gap_region`, `Proofs.gap_relay` | `Tools/ListsAndGaps.lean`, `Tools/SpectralGap.lean` |  |
| Definition 4.7 (Admissible family of tests) | `TestFamily` | `Statements/Tools.lean` |  |
| Lemma 4.8 (All tests are passed) | `toolTests`, `Proofs.testFamily_sum` | `Tools/AdmissibleTests.lean` |  |
| Lemma 4.10 (Dispersion) | `toolDispersion` | `Tools/Dispersion.lean` |  |
| Lemma 4.11 (Averages of local errors) | `toolMean` | `Tools/AdmissibleTests.lean` | for $n$ large only |
| Lemma 4.12 (Correction by diffusion) | `toolDiffusion` | `Tools/Diffusion.lean` |  |
| Theorem 4.14 (Choosing degrees and correcting them) | `toolChoice`, `Proofs.choice_labelled` | `Tools/Choice/Main.lean` | the first name covers one graph and the second alternative in (C6) only; the second name is the general statement |
| Theorem 5.1 (Reserve) | `Reserve.stepReserve` | `Reserve/Main.lean` |  |
| Lemma 5.2 (Scaling) | `Reserve.exists_scaling` | `Reserve/Scaling.lean` | for graphs on the vertices of $Q_n$ |
| Lemma 5.6 (Deficit and concentration) | `Reserve.Cut.deficit`, `Reserve.Cut.concentration` | `Reserve/DeficitAndConcentration.lean` | $6\mathrm{def}_i$ and $20n\gamma$ in place of $4\mathrm{def}_i$ and $12n\gamma$ |
| Lemma 5.7 (Weight above the cap), Proposition 5.8 (Reduced vertices and slack) | `Reserve.lem_plaf`, `Reserve.margin` | `Reserve/Cap.lean`, `Reserve/Slack.lean` |  |
| Lemma 6.2 (A consistent optimum), Proposition 6.5 (Ranks) | `Ranks.exists_forest_optimum`, `Ranks.stepOptimum` | `Ordering/Main.lean` |  |
| Lemma 6.4 (Multipliers) | `Ranks.exists_mult` | `Ordering/Multipliers.lean` | for the program (6.4) |
| Theorem 7.1 (Rounding to a grid) | `stepGrid` | `Grid/Main.lean` |  |
| Lemma 7.2 (Extreme ranks) | `Extremes.stepExtremes` | `Grid/Extremes/Main.lean` |  |
| Definition 8.1 (Selection data) | `DrawData` | `Statements/Selection.lean` | $B_0$ is a parameter |
| Proposition 8.2 (Existence) | `stepDrawData_of` | `Selection/Data.lean` | deduced from the three steps before it |
| Theorem 8.3 (Selection) | `Draw.interfaceT` | `Selection/Lists/Main.lean` |  |
| Lemma 9.1 (Concentration in one rank) | `Draw.deg_cov_nonpos`, `Draw.treeW_mgf`, `Draw.treeW_prod_mgf` | `Selection/Covariances.lean`, `Selection/TreeLaw.lean`, `Selection/Lists/TreeBits.lean` | concentration in the two cases that are used |
| Lemma 9.2 (Price of the certificates) | `Draw.SForest.qc_le` | `Selection/Lists/Certificates.lean` |  |
| Proposition 9.5 (Reading one parity) | `Draw.point_two`, `Draw.danger`, `Draw.late_exp` | `Selection/Watching.lean`, `Selection/ReadingDanger.lean`, `Selection/ForestReading.lean` | late announcements via an exponential moment |
| Theorem 10.1 (Interval law) | `Draw.IData.law_forbidden`, `Draw.IData.marg_law_block`, `Draw.IData.law_boundR`, `Draw.IData.law_boundL`, `Draw.IData.law_exactR`, `Draw.IData.product_le` | `Selection/GlobalLaw.lean`, `Selection/IntervalEntropy.lean` | conditional laws without quotients |
| Lemma 11.1 (Only one vertex to watch) | `Draw.Inst.core` | `Selection/Watching.lean` |  |
| Lemma 11.5 (Chord tests) | `Draw.Inst.chord_core`, `Draw.Inst.chordTest_one_edge` | `Selection/ChordTests.lean` | (ii) for the edges of a list |
| Lemma 11.4 (Property (S3)), Proposition 11.9 (Property (S6)) | `Draw.mgf_boundary`, `Draw.Inst.lists_bound` | `Selection/BoundaryConcentration.lean`, `Selection/Lists/Main.lean` | the first name is the estimate for the law on one forest; (S3) for the joint law is part of `Draw.interfaceT` |
| Theorem 12.1 (Flow after the selection) | `Flow.stepFlow` | `Flow/Main.lean` |  |
| Lemma 12.3 (Neighbors of dispersed centers) | `Flow.toolStars` | `Tools/StarNeighbors.lean` |  |
| Lemma 12.7 (Representatives), Lemma 12.9 (Tests) | `Flow.stepNets`, `Flow.stepCutTests` | `Flow/RepresentativesMain.lean`, `Flow/CutTests.lean` |  |
| Proposition 13.1 (Adding degree at dispersed centers) | `Proofs.stars_correct` | `Tools/Stars.lean` | only in the case used in Lemma 13.2, with $16/n$ in place of $4/(cn)$ |
| Lemma 13.2 (Opening), Proposition 13.4 (Cutting and marking) | `stepOpen`, `stepMarks` | `Paths/Opening.lean`, `Paths/Marks/Main.lean` |  |
| Lemma 13.5 (Law of a block), Proposition 13.6 (Paths and their ends) | `Proofs.Pl.exists_blockLaw`, `stepPlaces` | `Paths/Blocks/BlockLaw.lean`, `Paths/Blocks/Main.lean` |  |
| Lemma 14.2 (Small change) | `toolSmall` | `Crossing/SmallChange.lean` |  |
| Proposition 14.1 (Crossing) | `stepCross` | `Crossing/Main.lean` | stated for all data with the properties that are used |
| Theorem 2 (from the matching to a prepared linear forest) | `finalData_one_region_exp`, `stepTypes`, `finalData_of_steps` | `Paths/OneRegion.lean`, `Crossing/EndTypes/Main.lean`, `Assembly/FromSteps.lean` | one and two regions separately in the first two; the last one combines all steps |
| Theorem 3 (joining the paths) | `stepSkeleton_of`, `stepOneCycle_of`, `stepJoin_of` | `Merging/Squares/Main.lean`, `Merging/OneCycle.lean`, `Assembly/FromSteps.lean` | the conclusion is stated for $M$, not for $\mathcal{P}$; assembled from the statements below |
| Theorem 15.1 (Levels) | `stepLevels` | `Levels/Main.lean` | no bound on the number of imposed links |
| Lemma 15.2 (A choice between two targets), Lemma 15.3 (Walks with prescribed ends) | `stepMix`, `Paths.lem_demi` | `Levels/Walk/TwoTargets.lean`, `Levels/Walk/Bridge.lean` |  |
| Lemma 16.1 (Replacements) | `Landmarks.exists_good` | `Circuits/Replacements.lean` |  |
| Theorem 16.2 (Reversible circuits) | `stepCircuitsFixed` | `Circuits/Main.lean` | $S(\mathcal C)$ is only required to be the same for the reversed circuit |
| Lemma 16.3 (Determinants and closed walks), Lemma 16.5 (Weight of the erased loops) | `Circuits.log_det`, `Circuits.det_pos`, `Circuits.cofactor`, `Circuits.gen_eq` | `Circuits/Determinants.lean`, `Circuits/GeneratingFunction.lean` |  |
| Lemma 16.6 (Dispersion for varying steps) | `toolDispersionSeq` | `Tools/DispersionOfProducts.lean` | the number of steps is not explicit, and a bound on degrees is assumed |
| Definition 17.1 (Level system with landmarks) | `LandmarkData`, `Access` | `Statements/Landmarks.lean` | for the paths of a linear forest in the cube |
| Theorem 17.2 (Reaching landmarks) | `stepLandmarks` | `Landmarks/Main.lean` | for the paths of a linear forest in the cube |
| Lemma 17.4 (Cycle actions with a given result), Lemma 17.5 (Segment actions with a given result) | `Landmarks.cyc_count`, `Landmarks.seg_count` | `Landmarks/CycleCount.lean`, `Landmarks/SegmentCount.lean` | the bounds, with $R_*+1$ in place of $R_*$ in the first |
| Lemma 18.1 (Squares far apart), Lemma 18.2 (Disjoint connections) | `stepCandidates`, `stepPaths` | `Merging/Squares/DistantSquares.lean`, `Merging/Connections/Main.lean` |  |
| Lemma 18.3 (Landmarks can be reached) | `Skel.remaining`, `Skel.access_of` | `Merging/Squares/AfterRemoval.lean`, `Merging/Squares/FreeWeights.lean` | with $c=2^{-t}/4$ and $C=4\cdot2^t$ |
| Section 18.6 (one cycle) | `sameCyc_exch`, `exists_oneCyc` | `Merging/Exchanges.lean` |  |
| Theorem 4 (nearly full direction) | `FewHoles.fewFree` | `NearlyFull/Main.lean` |  |
| Theorem 19.1 (Fink) | `RuskeySavage.finkThm` (without prefix) | `Foundations/Fink/Theorem.lean` |  |
| Lemma A.2 (local lemma) | `localLemma_pos`, `localLemma_cond` | `Tools/ConditionalLocalLemma.lean` | the first two assertions; (A.2) is proved only where it is used |
| Lemma A.3 (Cut criterion) | `Flow.toolFlow` | `Tools/CutCriterion.lean` | (i) and (ii), finite capacities |
| Lemma A.4 (Rounding) | `Flow.toolRounding` | `Tools/Rounding.lean` |  |
| Proposition A.6 (Removing sites or links) | `toolRemoval` | `Tools/RemovalStatement.lean` |  |
| Lemma A.7 (Loss of energy) | `Proofs.energy_loss` | `Tools/EnergyLoss.lean` |  |

Appendix C, Proposition 4.1, Lemma 17.3 and most remarks have no formal counterpart of their own. Example 3.5, without explicit exponents, and the parity
obstruction in Remark 18.4 are formalized as tests, `finalData_perfect` in `Tests/PerfectMatchings.lean` and `Old.not_oneCycle_of_perfect` in
`Tests/OrientedLinks.lean`; the proof does not use them. Statements that are not listed occur inside the formal proofs, sometimes in a
different form. A formal statement may be organized differently from its written version.

Conversely, eight of the listed names are proved, but the proof of the main theorem uses closely related lemmas in their place: `toolLists`, `toolPoincare`, `toolTwoValues`, `toolRelay`, `toolMean`, `toolDiffusion`, `Paths.lem_demi` and `RuskeySavage.finkThm`.

## Vocabulary

| Article | Lean |
|---|---|
| uncovered vertex, the set $U$ | hole, `holes M` |
| matching edge | prescribed edge, "prescription" |
| free edge, the set $R$ | `freeE M` |
| case (a), case (b) | `InCase M none`, `InCase M (some s)`; one region, two regions |
| selection data, (D1) to (D4) | `DrawData` |
| (S1) to (S6) | (T1) to (T6): `LawCore`, `LawT`, `LateSparse` |
| unresolved vertex, the set $\mathcal T$ | late double, the second component of `DrawState` |
| prepared linear forest, (P1) to (P4) | `FinalData`, (F1) to (F4) |
| end of a path, link | place, allowed link `Lk` |
| path of the linear forest | piece |
| step of the reading | trial |
| threshold exponent $1/1000$ | `freeExp` |
| linear forest $\mathcal P$ | `P : Finset (Sym2 (V n))` |

Names that begin with `step` prove the statement with the same name and a capital letter (`stepGrid : StepGrid`). Names that begin with
`tool` do the same for the general tools (`toolTests : ToolTests`). Two names keep a French abbreviation: `lem_plaf` (cap) and `lem_demi`
(half of the walk).

The names of declarations and files in the article are those of this repository.
