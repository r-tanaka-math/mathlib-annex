# MathlibAnnex v0.8.0

MathlibAnnex is a Lean 4 library for functional analysis built on [Mathlib](https://github.com/leanprover-community/mathlib4). It focuses on Banach space geometry and operator algebras.

## Using the library

Import a project to use one group of results. The project entries share definitions and proofs. For the whole library, use `import MathlibAnnex`.

### Fixed points of nonexpansive maps

```lean
import MathlibAnnex.Projects.NonexpansiveFixedPoints

#check MathlibAnnex.Nonexpansive.exists_fixedPoint_of_hasSmallSliceProperty
```

Let X be a real Banach space in which every nonempty closed bounded convex set has nonempty functional slices of arbitrarily small norm diameter. Every nonexpansive self-map of a nonempty weakly compact convex subset of X has a fixed point. The map need only be nonexpansive in the original norm. The [proof](MathlibAnnex/Analysis/Nonexpansive/GeometricFixedPoint.lean) uses the small-slice condition directly.

The [reflexive case](MathlibAnnex/Analysis/Nonexpansive/ReflexiveSmallSlices.lean) applies to nonempty closed bounded convex sets. For a [commuting family](MathlibAnnex/Analysis/Nonexpansive/Commuting.lean) on the weakly compact domain, the common fixed points form the range of a nonexpansive retraction.

### Maximal faces of unit balls in C*-algebras

```lean
import MathlibAnnex.Projects.MaximalFacesOfCStarAlgebras

#check MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.phaseOrbit_isomorphism_conditions_tfae
```

Identify maximal proper faces of a unit ball when one is a scalar multiple of the other by a scalar of modulus one. For two nonzero complex C*-algebras, the [classification theorem](MathlibAnnex/Analysis/CStarAlgebra/GeometricStructure/CompleteInvariant.lean) gives four equivalent conditions.

1. A single bijection between the two sets of orbits preserves both the join and the meet closures in both directions.
2. There exists a surjective complex-linear isometry between the algebras.
3. There exists a complex-linear Jordan *-isomorphism.
4. There exists a bijection preserving complex Birkhoff–James orthogonality in both directions.

The algebras need neither a unit nor separability. Whether a prescribed bijection lifts is a separate question. The [verification record](VERIFICATION.md) gives a sufficient condition and a counterexample.

## Find a project

The links below open the Lean files that list each project's direct imports.

### Banach spaces and metric geometry

| Topic | Import |
|---|---|
| [Nonexpansive fixed points](MathlibAnnex/Projects/NonexpansiveFixedPoints.lean) | `MathlibAnnex.Projects.NonexpansiveFixedPoints` |
| [Isometries of spheres](MathlibAnnex/Projects/SphereRigidity.lean) | `MathlibAnnex.Projects.SphereRigidity` |
| [Isometries of convex boundaries](MathlibAnnex/Projects/ConvexBoundaryRigidity.lean) | `MathlibAnnex.Projects.ConvexBoundaryRigidity` |
| [Mankiewicz’s extension theorem](MathlibAnnex/Projects/Mankiewicz.lean) | `MathlibAnnex.Projects.Mankiewicz` |
| [Lipschitz-homeomorphic Banach spaces](MathlibAnnex/Projects/LipschitzHomeomorphicBanachSpaces.lean) | `MathlibAnnex.Projects.LipschitzHomeomorphicBanachSpaces` |

### Operator algebras

| Topic | Import |
|---|---|
| [Maximal faces of unit balls in C*-algebras](MathlibAnnex/Projects/MaximalFacesOfCStarAlgebras.lean) | `MathlibAnnex.Projects.MaximalFacesOfCStarAlgebras` |
| [Geometric structure spaces](MathlibAnnex/Projects/GeometricStructureSpaces.lean) | `MathlibAnnex.Projects.GeometricStructureSpaces` |
| [Glimm–Sakai theory](MathlibAnnex/Projects/GlimmSakai.lean) | `MathlibAnnex.Projects.GlimmSakai` |
| [Naimark’s problem](MathlibAnnex/Projects/Naimark.lean) | `MathlibAnnex.Projects.Naimark` |
| [Homogeneity of pure states](MathlibAnnex/Projects/PureStateHomogeneity.lean) | `MathlibAnnex.Projects.PureStateHomogeneity` |
| [Rosenberg’s theorem on algebras of compact operators](MathlibAnnex/Projects/Rosenberg.lean) | `MathlibAnnex.Projects.Rosenberg` |
| [Type decomposition of von Neumann algebras](MathlibAnnex/Projects/VonNeumannTypeDecomposition.lean) | `MathlibAnnex.Projects.VonNeumannTypeDecomposition` |

## Versions and verification

This version uses [Lean 4.35.0](lean-toolchain) and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [Lake manifest](lake-manifest.json) pins the dependencies. The [index of twelve projects](docs/projects/MATHLIBANNEX_PROJECT_SOURCE_MANIFESTS.json) links each entry to its source dependencies.

See the [changelog](CHANGELOG.md), [verification record](VERIFICATION.md), [license](LICENSE), [third-party notices](THIRD_PARTY_NOTICES.md) and [v0.8.0 source permission scope](docs/releases/v0.8.0-source-permission.md).
