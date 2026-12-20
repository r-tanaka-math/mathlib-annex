# Nonexpansive fixed points

The [project entry](../../MathlibAnnex/Projects/NonexpansiveFixedPoints.lean) collects the fixed-point theorems and their supporting constructions. The [v0.8.0 verification record](../../VERIFICATION.md) gives the assumptions and scope. See the [source permission scope](../../docs/releases/v0.8.0-source-permission.md) for the separate decision on new contributions.

## Sources

* The original 86 Lean modules are from
  [openai/math, 1581d4c](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Nonexpansive).
  The original repository and Lean licenses are preserved in
  [LICENSES/OPENAI_MATH_APACHE_2_0.txt](../../LICENSES/OPENAI_MATH_APACHE_2_0.txt)
  and [LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt](../../LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt).
  Both have SHA-256 `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`.
  Headers locate the original files and identify modifications.
* The geometric argument and the section numbers used here refer to
  [Exact Mathematics with AI, FPP expository note, version 1](https://exactmathematics.org/topics/fixed-points-reflexive-banach-spaces/fixed-points-reflexive-banach-spaces-v1.pdf),
  SHA-256 `679c44e2f22dd2a29acc89577bbfb36f072ac0ed9b16a171cd7360736b2a2c1a`.
  The geometric hypothesis is the small-slice condition (1.2). This development
  does not address its equivalence with the vector-measure definition.
* The six Bruck modules give new Lean proofs for the weakly compact case of
  R. E. Bruck, Jr., *A common fixed point theorem for a commuting family of
  nonexpansive mappings*, Pacific J. Math. **53** (1974), 59–71,
  [Theorem 1](https://doi.org/10.2140/pjm.1974.53.59).
  The countable reduction uses a separable invariant subset of a compact
  convex orbit and tests the displacements on a dense set.

## Reading the register

[modules.csv](modules.csv) records each local path and its final Git blob,
SHA-256, source length and number of kernel constant emissions. Multiple
source paths and SHA-256 values are parallel lists separated by vertical
bars. Source paths refer to the fixed openai/math revision above. A source
path can also identify a proof or API adapted in a new module. Empty
source fields denote local work. The accompanying [project manifest](../../docs/projects/nonexpansive-fixed-points.json)
records the resolved source closure, including pre-existing providers.

The A0 port relocated the namespace from OAI.ReflexiveFixedPoints to
MathlibAnnex.Nonexpansive and updated local imports. Basic, Model and Main
became MinimalInvariantData, Definitions and ReflexiveFixedPoint.
The transformed digest refers to the mechanically transformed source
before its attribution header and final import adjustments. Pin digests
identify the accepted A1 or C0 inputs, prior to integration. The other
six A modules separate weak compactness of the minimal set from reflexivity.
The four C0 files in Analysis/Convex are unchanged. Three isolated prototype
files supplied finite estimates and test cases. They are outside this import
closure.

## Mathematical changes

The construction uses weak data and a single selection history. Interior
perturbation of the final strict return gives full support without requiring
the barycenter to stay equal. An independent recursion permits every
admissible nonnegative return on the full prefix, including the unperturbed
one. Positive edges are no longer fields of the general weighted tree.
Arguments that divide use explicit positivity. The legacy reflexive
statements specialize the weak tree by forgetting the compact-ball field.

The new response proof retains every block at each depth. It transfers
one parent identity along a common subsequence, using weak compactness of
a scaled difference set at each fixed vertex. Slice separation gives the
geometric theorem. The reflexive corollary also has a proof via a direct
small-slice theorem for weakly compact sets. The commuting-family corollary
uses the geometric theorem on the original domain and its closed convex
invariant subsets.
