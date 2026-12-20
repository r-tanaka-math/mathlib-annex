# Source and dependency notices

The [Apache-2.0 license text](LICENSE) accompanies MathlibAnnex. Prior releases retain their terms and attribution. The [v0.6.2 grant](docs/releases/v0.6.2-source-permission.md) identifies its covered contributions. The [v0.7.0 permission scope](docs/releases/v0.7.0-source-permission.md) identifies the new contribution and the exact release record required for it. The [v0.8.0 permission scope](docs/releases/v0.8.0-source-permission.md) identifies the contributions to nonexpansive fixed points and maximal faces that require a separate release decision.

Lean, Lake, Mathlib and transitive packages use their respective upstream licenses. Revisions are recorded in [the dependency lock](lake-manifest.json). See [Lip source attribution](docs/lip-fix2/THIRD_PARTY_NOTICES.md) for distributed ports and proof-route adaptations.

The finite-amplification proofs adapt two arguments in the v0.6.0 FiniteInterpolation module. Source and final declaration identities, file hashes and change descriptions accompany the [attribution record](docs/qualification/naimark-vn/adaptations.json) and [notices](docs/qualification/naimark-vn/W01-A-NOTICES.md).

## Glimm–Sakai and von Neumann type decomposition

The [source ledger](docs/qualification/glimm-sakai/source-lineage.json) identifies the original notices, license texts, proof adaptations and changes by module. The v0.6.2 owner grant applies to new Lean contributions in that audited candidate and metadata-only successors with identical Lean bytes. Existing third-party terms, copyrights and original notices remain unchanged. Production-time candidate wording and historical PENDING labels are preserved evidence, with their relation to the later grant explained in the permission record.

## Convex boundary rigidity

The source ledgers in [notices/convex-boundary-rigidity](notices/convex-boundary-rigidity/) identify the pinned providers, proof adaptations and local changes. The input names Annex v0.6.2 and mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 as its baselines. Source notices and the accompanying Apache-2.0 license apply within their stated scope.

## Nonexpansive fixed points

The [source register](notices/nonexpansive-fixed-points/README.md) records
the port from openai/math at 1581d4cbdd69a0faf34b2089614fe2a814316a6a
under Apache-2.0, changes to the construction, the geometric argument
from the FPP note and the proof of the weakly compact case of Bruck's theorem.

## Maximal faces of unit balls in C*-algebras

The formalization builds on the geometric structure space of a C*-algebra.
Mathematical references include [Tanaka, arXiv:2504.05551v1](https://arxiv.org/abs/2504.05551v1)
and [Ding and Ng, arXiv:2106.01697v1](https://arxiv.org/abs/2106.01697v1).
The individual Lean files retain their copyright and license notices.

## Reading archived notices

Three archived copies of source notices retain links relative to their original repository root. For the [upstream copy](notices/UPSTREAM_THIRD_PARTY_NOTICES.md), the [Glimm–Sakai A copy](docs/qualification/glimm-sakai/notices/L01/A/notices/UPSTREAM_THIRD_PARTY_NOTICES.md) and the [Glimm–Sakai C copy](docs/qualification/glimm-sakai/notices/L01/C/LICENSES/Annex-THIRD_PARTY_NOTICES.md), the corresponding paths in this distribution are the [license](LICENSE), [dependency manifest](lake-manifest.json) and [Lip notices](docs/lip-fix2/THIRD_PARTY_NOTICES.md).
