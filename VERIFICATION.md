# Source qualification for v0.7.0

The owner ran the final qualification on Linux. All 24 required checks passed for measured commit `3c2972cc37ae93ef82f302e570926e2d6d4ea593`, tree `4f2e52d320b44c292ebef417b289ee6782aa699c`. The [owner summary](docs/qualification/owner-final.json) records the receipt, catalog and finalization seal. [Owner run 47503974874, attempt 1, job 145624005409](https://github.com/r-tanaka-math/mathlib-annex-staging/actions/runs/47503974874/job/145624005409).

| Execution | Fresh compiles | Restored only | Targets |
| --- | ---: | ---: | ---: |
| Technical campaign | 26 | 1,137 | 1,163 |
| Owner final | 0 | 1,163 | 1,163 |

The technical final receipt records TECHNICAL_CLOSED. The owner verified the same candidate and inspection path. The census covers 1,150 modules and 21,405 declarations. Thirteen header-only facades complete the target inventory. The library root and each of the ten Project entries passed independent import checks. [Technical final run](https://github.com/r-tanaka-math/mathlib-annex-staging/actions/runs/47499095118).

For convex boundary rigidity, 53 expected full types agreed with the compiled types. The compiled axiom audit covered all 349 declarations originating in the 24 new modules, including private and generated declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. All 101 consumer files passed, covering 229 examples across 28 groups.

## Correspondence with the manuscript

The source ledger compares 44 items with 78 distinct compiled providers. Lemma 4.4 includes stronger L¹ convergence and rectangular minors beyond the verified integral conclusion. Lemma 5.4 has a more general test-function formulation. Auxiliary support, integrability and representative-independence statements in 4.3, 4.5 and 5.2 have narrower verified coverage. The complex-conjugation and unbounded examples in 9.4 and 9.7 remain partial.

## Source identity

The accepted source is `616abec6de7dd9285f5a5ae276a8bbd28d522e83`, tree `5a3a03352f664cefc6ab6598e4aec20ab990b55e`. The public projection preserves the paths, modes and bytes of all 1,182 Lean files, the toolchain, Lake settings and dependency lock. The project manifests retain the same direct roots, import edges and resolved closures. The release assets identify the exact projection, metadata differences and original qualifications. Production-time status comments in the frozen Lean headers describe the earlier source handoff.

## Historical release evidence

- [v0.6.2 owner summary](docs/qualification/history/v0.6.2-owner-final.json) and [v0.6.2 verification](https://github.com/r-tanaka-math/mathlib-annex/blob/e2ef0930c9f036f67f2a9d831f4e74fc0af102ae/VERIFICATION.md) record the earlier Glimm–Sakai qualification.
- [v0.6.1 Verification at the exact public parent](https://github.com/r-tanaka-math/mathlib-annex/blob/c05416f17362be14582ab1bce7d70b41aab6dffc/VERIFICATION.md)
  records the published Naimark and von Neumann extension (958 targets).
- [v0.6.0 Verification at its release tag](https://github.com/r-tanaka-math/mathlib-annex/blob/v0.6.0/VERIFICATION.md)
  records the Lipschitz-homeomorphic Banach Spaces release (928 targets,
  18,448 declarations and 17 checks).
- [v0.5.0 release record](docs/releases/v0.5.0.md) and the complete public
  [Changelog](CHANGELOG.md) preserve earlier history.
