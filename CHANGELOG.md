# Changelog

## v0.8.0 — Nonexpansive fixed points and maximal faces

- [NonexpansiveFixedPoints](MathlibAnnex/Projects/NonexpansiveFixedPoints.lean) gives a geometric fixed-point theorem on nonempty weakly compact convex sets, two proofs for reflexive spaces and a common fixed-point retraction for commuting families.
- [MaximalFacesOfCStarAlgebras](MathlibAnnex/Projects/MaximalFacesOfCStarAlgebras.lean) characterizes nonzero complex C*-algebras up to complex-linear isometry by two closure operators on phase orbits of maximal faces. It also treats lifts of specified maps and gives a counterexample in a direct sum of matrix algebras.
- All ten earlier project entries remain available. Lean and Mathlib retain the v0.7.0 pins. See the [checks and precise scope](VERIFICATION.md) and the [source permission scope](docs/releases/v0.8.0-source-permission.md).

## v0.7.0 — Convex boundary rigidity

Adds the ConvexBoundaryRigidity Project and 24 modules. A surjective boundary isometry of compact convex bodies extends pointwise to a unique surjective affine isometry carrying one body onto the other. The library retains the existing Sphere and Mankiewicz interfaces. The qualification covers 53 exact API types and 229 consumer examples. See the [qualification and manuscript coverage](https://github.com/r-tanaka-math/mathlib-annex/blob/a8f323383f45e9f15b989a7d9d5cf1404b6c4fdc/VERIFICATION.md).

## v0.6.2 — Glimm–Sakai and von Neumann type decomposition

Adds the Glimm–Sakai equivalences, projection and type decomposition results,
and connections to geometric structure spaces. The package has nine Project
entries. Owner-final qualification passed 21 checks over 1,138 targets and
21,056 declarations, including 2,304 Glimm–Sakai task declarations.

The qualified internal version was 0.7.0. Version-only and metadata-only
successors preserve the qualified Lean bytes and locked build semantics.
The exact new-contribution Apache-2.0 grant and regular private source admission
are recorded separately from the publication-event record in the release assets.
See [Verification](https://github.com/r-tanaka-math/mathlib-annex/blob/e2ef0930c9f036f67f2a9d831f4e74fc0af102ae/VERIFICATION.md) and the [exact source permission](docs/releases/v0.6.2-source-permission.md).

## v0.6.1 — Naimark and von Neumann algebras

Adds 19 production modules and 11 test modules. The Naimark entry now imports the CAR trace type II₁ and Hilbert basis consequences. Owner-final qualification covered 958 targets and all seven Project entries with the v0.6.0 toolchain and dependency lock.

## v0.6.0 — Lipschitz Homeomorphic Banach Spaces

Adds the Lip Project, its 166 production modules and its validation sources. The package uses Lean 4.35.0 and Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Owner-final qualification covered seven Project entries and 928 targets.

## v0.5.0 — GSS source release (2026-10-11)

- Add 328 reusable GSS modules and one imports-only facade; retain all existing
  v0.4.0 source and five Project entries. Total: 732 libraries, six facades, 739 targets.
- Publish the exact mathematical source qualified by run 38063627833/attempt 1:
  all 14 gates PASS, 312 restored plus 427 fresh Linux native targets, 14,281
  audited declarations, 6,029 GSS declarations and 3,252 public GSS names.
- Finish twelve release documentation/metadata files without changing Lean,
  dependencies, workflow/helpers, resource limits, type/universe or axiom evidence.
  Correct the auxiliary DiscreteCCR bytes/hash entry to the already-qualified source.
- Bind public identities separately from the original qualified commit/tree and
  historical receipt. Preserve all previous tags and public ancestry.
- Independent single-runner clean qualification remains NOT_RUN. Full-paper
  semantic review, LFH/HP updates and novelty certification are not part of this release.

## Historical candidate entries (preserved)

The entries below retain their original candidate-time wording. Their pending
labels are historical observations, not the current v0.5.0 qualification status.
The v0.4.0 public baseline is commit `437e6e46228bbb8e91211ebded349d7a30020e73`;
its source and five Project contributions remain available in this successor.

---

# Proposed v0.4.0 — naming migration (not released)

Breaking source API naming changes and twelve module-path relocations, with
mathematical source otherwise retained. The exact migration map is supplied in
the audited naming-migration dispatch; only two explicitly listed identity aliases
are removed. No compatibility aliases preserving nonconforming public names are
added. Old releases remain available; new consumers must use the published name map.
Full local qualification and owner-manual private hosted qualification are pending.
Source admission, source release, LFH/Catalog migration and website selection are
separate acts. This entry does not set a publication date.

---

# Changelog

## 0.3.0 (private release candidate)

- Add the exact 60-module project-independent Rosenberg source closure: 58 frozen modules and the two qualified KL10-compatible suppliers.
- Add the comments/imports-only Rosenberg Project entry, its exact source manifest, and an independent downstream import example.
- Extend private manual release qualification with a separate Rosenberg entry-import result and the non-retroactive v3 receipt schema.
- Preserve Lean `4.32.0-rc1`, Mathlib `360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`, the dependency lock, Apache-2.0 source licensing, and third-party notices.
- Record this as an intended `v0.3.0` source candidate. No public tag, release, Card, Catalog, Project view, or website publication is asserted.

## 0.2.0

- Add 48 reusable Sphere Rigidity modules as one coherent delta over public `v0.1.0`.
- Add the comments/imports-only Sphere Rigidity Project entry, exact source manifest and downstream import example.
- Normalize line endings in 13 Lean files from CRLF to LF without changing declarations or mathematical content; the pre-repair BuildResult remains prior evidence only.
- Preserve the successful RC predecessor qualification: the root build (8,637 jobs), root, Mankiewicz and Sphere Rigidity imports, and compiled-axiom audit of 2,016 declarations under the stated allowlist passed for the exact `0.2.0-rc.1` tree. The final `0.2.0` tree requires its own exact hosted qualification before publication.
- Keep Declaration Cards `NOT_STARTED`, the Research Companion / Progressive Project `IN_PREPARATION`, and document correspondence separate. This changelog does not claim a public tag, Release, LFH publication or website change.

## 0.1.0

- Provide reusable Mathlib-first affine-isometry extension declarations in mathematically organized modules, including open-connected-domain, convex-set and positive-radius-ball results.
- Provide the comments/imports-only `MathlibAnnex.Projects.Mankiewicz` entry and independent root and Project import examples.
- Record the Project entry, direct roots, resolved source closure, pinned environment and compiled-axiom policy in `docs/projects/mankiewicz.json`.
- Provide manual exact-identity qualification for the library build, both imports, compiled-axiom audit and cleanliness.
- License original source, repository software and ordinary technical documentation under Apache License 2.0, with separate third-party notices.
- Preserve the accepted Lean proof bytes, dependency lock, toolchain and pinned qualification implementation.

Actual release and qualification identities are supplied by the external publication record described in [Verification](VERIFICATION.md).

## 0.4.0 integrated private candidate (not released)

The naming-migration checkpoint is preserved. This candidate additionally contains
the same-algebra separable faithful representation and trace extension source.
Its new Lean code and composed universal exclusion endpoint require incremental
local qualification and a subsequent owner-dispatched hosted clean Annex build.
Old release receipts do not qualify this new tree. No source/LFH/site publication
or new owner source-exposition approval is implied.

## Unreleased v0.4.0 candidate: density and CH completion

Adds cardinal-density versions of the unital and genuinely nonunital Rosenberg
route, the norm-density lower-bound conclusion of Akemann--Weaver Proposition 6,
and the faithful-separable-representation cardinal upper bound. For the same
fixed counterexample, the candidate supplies cardinality and norm density
continuum and a CH iff density-aleph-one existence corollary. These additions
await exact-tree local and hosted qualification; no public release is performed.

## 0.5.0 private candidate — not published

- Add all 328 GSS libraries and a thin Project facade with 13 direct imports.
- Preserve the five existing Project entries, root-wide coverage and all locked toolchain/dependency revisions.
- Prepare nine dependent manual qualification jobs with exact source/output provenance, full declaration/axiom census and unchanged baseline gates.
- Hosted qualification and public release remain pending.
