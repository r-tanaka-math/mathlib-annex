/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/NormalizedContradiction.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
Pass the underlying weak data to the tree construction.
-/
import MathlibAnnex.Analysis.Nonexpansive.TreeProducer
import MathlibAnnex.Analysis.Nonexpansive.TreeFiniteWitness
import MathlibAnnex.Analysis.Nonexpansive.BranchContradiction

namespace MathlibAnnex

/-!
# The actual tree and switching contradiction for normalized minimal data

The adaptive producer constructs the tree without an added geometric premise.
Its actual finite switching witnesses lie in the whole difference ball, and
the branch argument contradicts the produced dense-point detectors there.
-/

noncomputable section

namespace Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace SwitchingTreeData

/-- The concrete constructed tree cannot coexist with normalized minimal data. -/
theorem contradiction {D : NormalizedMinimalData (X := X)} (A : SwitchingTreeData D.toWeakNormalizedData) :
    False := by
  apply tree_finite_witnesses_contradiction D A.tree A.functionalAt A.nodeLabel A.budget
  · intro k hk v
    exact A.functionalAt_norm k v
  · intro k hk v i hi
    cases k with
    | zero => omega
    | succ k => exact A.dense_detector k v i hi
  · exact A.summable_budget
  · intro n hn
    exact A.finite_witness n

end SwitchingTreeData

/-- No normalized minimal invariant counterexample exists. This calls the
actual adaptive-tree producer and the fully discharged finite switching proof. -/
theorem normalizedMinimalData_false (D : NormalizedMinimalData (X := X)) : False := by
  obtain ⟨A⟩ := exists_switchingTreeData D.toWeakNormalizedData
  exact SwitchingTreeData.contradiction (D := D) A

end Nonexpansive

end

end MathlibAnnex
