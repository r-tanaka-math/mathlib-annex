# Verification of MathlibAnnex v0.8.0

All 34 checks passed on the owner's first final run. The [machine-readable summary](docs/qualification/owner-final.json) gives the identifiers and hashes of the final receipt, catalog and seal. The Linux technical and owner runs measured the same commit `ec1efc39b27a27eedee9f236d4d914297e99d0fb` and tree `ef0e62bd6ca0d0dfccbdd1790a4d5cf43d074a69`.

| Run | Purpose | Restored targets | Newly compiled targets in this run | Checks |
|---|---|---:|---:|---:|
| 50492774238 | Technical final | 1,670 | 0 | 34/34 |
| 50559153890 | Owner final, attempt 1, job 156005486984 | 1,670 | 0 | 34/34 |

The build used Linux checkpoints with matching sources, dependencies, compiler, flags and output hashes. The two runs agreed on the 2,068 recorded output files. Verification covered imports of the library and all twelve project entries, joint use in both orders, consumer examples, existing APIs, origins, complete types, dependencies, compiled axioms and intermediate representations. The declaration census covers **33,519 declarations from 1,655 modules**, including private and generated declarations. Fifteen import-only modules complete the 1,670 targets. The compiled axiom audit allowed only `propext`, `Classical.choice` and `Quot.sound`.

The owner run recorded 93 commands. The Lipschitz entry, the Naimark type comparison and the Lipschitz validation import each reached a 4,096 MiB Lean memory limit and passed on a single retry at 5,120 MiB. The final receipt and the result recorded after upload agree. A clean build of every module from scratch on a single runner and a separate human review of the full exposition remain outside these results.

## Fixed points

[The geometric theorem](MathlibAnnex/Analysis/Nonexpansive/GeometricFixedPoint.lean) uses condition (1.2) of the [expository note, version 1](https://exactmathematics.org/topics/fixed-points-reflexive-banach-spaces/fixed-points-reflexive-banach-spaces-v1.pdf). A [functional slice](MathlibAnnex/Analysis/Convex/Slice.lean) consists of the points at which a continuous real linear functional is within a positive width of its supremum on the set. For each positive diameter bound, the hypothesis supplies a nonempty slice of smaller diameter. The proof needs no weak continuity of the map. Equivalence with a vector-measure formulation is outside the formalization.

Two proofs address the [reflexive case](MathlibAnnex/Analysis/Nonexpansive/ReflexiveFixedPoint.lean), one through [small slices](MathlibAnnex/Analysis/Nonexpansive/ReflexiveSmallSlices.lean). The tree construction allows nonnegative coefficients and uses explicit positivity where division requires it. The [commuting-family result](MathlibAnnex/Analysis/Nonexpansive/Commuting.lean) uses the weakly compact case of [Bruck's theorem](MathlibAnnex/Analysis/Nonexpansive/Bruck.lean). It provides a common fixed point and a nonexpansive retraction onto the common fixed points, for arbitrary index sets including the empty set. The [source register](notices/nonexpansive-fixed-points/README.md) explains the original modules and the adaptations.

## Two closures on maximal faces

The [four equivalent conditions](MathlibAnnex/Analysis/CStarAlgebra/GeometricStructure/CompleteInvariant.lean) concern nonzero complex C*-algebras. The unit-scalar orbits correspond to maximal Birkhoff–James filters. The join closure uses the bipolar of a union. The meet closure uses an intersection. The same map on the orbit spaces must preserve both. The constructions retain the raw empty-set conventions. No dimension, separability, unitality or primitivity assumption enters the four-way equivalence.

A map between filters can act on the filters themselves or on their right orthogonality kernels. A Birkhoff–James lifting must also preserve orthogonality in both directions. These requirements have distinct statements.

- With a faithful irreducible representation of the source algebra, the [primitive lifting theorem](MathlibAnnex/Analysis/CStarAlgebra/GeometricStructure/PrimitiveLifting.lean) realizes the prescribed map by a surjective complex-linear or conjugate-linear isometry.
- On the direct sum of two copies of M₂(ℂ), the [mixed-adjoint example](MathlibAnnex/Analysis/CStarAlgebra/GeometricStructure/MixedAdjointCounterexample.lean) preserves both closures and admits a real-linear isometry lifting the filter and kernel actions. No kernel lifting preserves complex Birkhoff–James orthogonality even in the forward direction.

The earlier [Geometric Structure Spaces](MathlibAnnex/Projects/GeometricStructureSpaces.lean) entry remains available. The new results describe the statements proved in this version of the Lean source. Research manuscripts may change. This record makes no claim of peer review or journal acceptance.

## Source correspondence

The fixed-point comparison covered 71 items and 305 distinct declarations. The maximal-face comparison covered 69 results and four definitions, with 206 distinct declarations. The three closing research questions are outside that comparison. The checks identify formal statements and proof dependencies. They do not certify every sentence of a paper.

The accepted source tree is `1de07b4c8da2e1a6dbc4bc821d9765ae3efd8b42`. The distribution preserves the paths, Git modes and contents of all 1,691 Lean files, the Lake configuration, toolchain and dependency lock. The 21 auxiliary Lean files in examples and scripts are separate from the 1,670 build targets. The twelve project manifests preserve their direct roots, edges and import closures. The source manifest and qualification crosswalk supplied with the distribution identify the exact documentation and metadata updates.

## Historical release evidence

- The [v0.7.0 owner summary](docs/qualification/history/v0.7.0-owner-final.json) and [v0.7.0 verification](https://github.com/r-tanaka-math/mathlib-annex/blob/a8f323383f45e9f15b989a7d9d5cf1404b6c4fdc/VERIFICATION.md) describe convex boundary rigidity, including the limits of manuscript coverage.
- [v0.6.2 owner summary](docs/qualification/history/v0.6.2-owner-final.json) and [v0.6.2 verification](https://github.com/r-tanaka-math/mathlib-annex/blob/e2ef0930c9f036f67f2a9d831f4e74fc0af102ae/VERIFICATION.md) record the earlier Glimm–Sakai qualification.
- [v0.6.1 Verification at the exact public parent](https://github.com/r-tanaka-math/mathlib-annex/blob/c05416f17362be14582ab1bce7d70b41aab6dffc/VERIFICATION.md)
  records the published Naimark and von Neumann extension (958 targets).
- [v0.6.0 Verification at its release tag](https://github.com/r-tanaka-math/mathlib-annex/blob/v0.6.0/VERIFICATION.md)
  records the Lipschitz-homeomorphic Banach Spaces release (928 targets,
  18,448 declarations and 17 checks).
- [v0.5.0 release record](docs/releases/v0.5.0.md) and the complete public
  [Changelog](CHANGELOG.md) preserve earlier history.
