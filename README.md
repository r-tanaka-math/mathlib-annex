# MathlibAnnex v0.7.0

MathlibAnnex is a Lean library for functional analysis and geometry. It uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The full dependency selection is recorded in the [Lake manifest](lake-manifest.json).

## Convex boundary rigidity

```lean
import MathlibAnnex.Projects.ConvexBoundaryRigidity
```

Let C and D be compact convex sets with nonempty interiors in nontrivial finite-dimensional real normed spaces. Every isometric equivalence Δ between their boundaries extends pointwise to a unique surjective affine isometry of the ambient spaces. The extension maps C onto D. Uniqueness holds among all affine isometric equivalences agreeing with Δ on the boundary. The ambient spaces may be specified independently.

The proof combines the existing integral and satellite results with a direct geometric argument. The independent recovery theorem for §8, the Sphere API and its zero-dimensional case remain available. The [convex boundary Project manifest](docs/projects/convex-boundary-rigidity.json) gives its entry, direct imports and complete source closure.

The [index of ten Projects](docs/projects/MATHLIBANNEX_PROJECT_SOURCE_MANIFESTS.json) also covers Mankiewicz, Sphere Rigidity, Rosenberg, Pure State Homogeneity, Naimark, Geometric Structure Spaces, Lipschitz-homeomorphic Banach Spaces, Glimm–Sakai and von Neumann Type Decomposition. Each Project can be imported separately. Use `import MathlibAnnex` for the library root.

The [verification record](VERIFICATION.md) describes the 24 owner-final checks, the 53 exact API types and the extent of manuscript coverage. See the [changelog](CHANGELOG.md), [license](LICENSE), [third-party notices](THIRD_PARTY_NOTICES.md) and [v0.7.0 source-permission scope](docs/releases/v0.7.0-source-permission.md).
