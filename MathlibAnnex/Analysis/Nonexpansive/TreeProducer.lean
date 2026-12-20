/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/TreeProducer.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
The tree construction uses only weak compactness of the invariant set.
-/
import MathlibAnnex.Analysis.Nonexpansive.CandidatePredictions
import MathlibAnnex.Analysis.Nonexpansive.CandidateDetectors
import MathlibAnnex.Analysis.Nonexpansive.CandidateTreeTolerance
import MathlibAnnex.Analysis.Nonexpansive.SwitchingTreeData

namespace MathlibAnnex

/-!
# The actual adaptive ordered tree

The anchor is produced by the resolvent-tail construction. A fixed ultrafilter
refines the ordinary tail filter. At each level, a positive perturbation
retains the entire selected prefix for each parent. The finite-frontier
recursion produces the tree together with its detector, weight, return,
path and ideal-prediction estimates.
-/

noncomputable section

open Filter

namespace Nonexpansive

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Assemble the proved conclusions of the actual finite-stage recursion. -/
def switchingTreeDataOfAnchor
    (D : WeakNormalizedData (X := X))
    (A : AnchorPoint (tailFamily D.closed D.convex D.selfMap D.nonexpansive))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : SwitchingTreeData D where
  tree := (AnchoredCandidateContext.tower D A U).toOrderedTree
  weights := (AnchoredCandidateContext.tower D A U).toWeightedTree
  evaluation := (AnchoredCandidateContext.tower D A U).toEvaluation
  anchor := A.x
  label := AnchoredCandidateContext.candidateLabel D A U
  label_injective := AnchoredCandidateContext.candidateLabel_injective D A U
  generated := AnchoredCandidateContext.tower_generated D A U
  root_map := (AnchoredCandidateContext.tower D A U).toEvaluation_map_zero _
  functional := AnchoredCandidateContext.candidateFunctional D A U
  functional_norm := AnchoredCandidateContext.candidateFunctional_norm D A U
  child_average := AnchoredCandidateContext.tower_child_average D A U
  path_displacement := AnchoredCandidateContext.candidate_path_displacement D A U
  ultrafilter := U
  ultrafilter_le_atTop := hU
  predictionLimit := AnchoredCandidateContext.candidatePredictionLimit D A U
  prediction_tendsto := AnchoredCandidateContext.candidatePredictionLimit_tendsto D A U
  prediction_detector := fun k v =>
    AnchoredCandidateContext.candidateFunctional_detector D A U k v
      (AnchoredCandidateContext.candidatePredictionLimit D A U k v : X)
      (AnchoredCandidateContext.candidatePredictionLimit_mem_detectorSet D A U k v)
  dense_detector := AnchoredCandidateContext.candidateFunctional_dense_detector D A U

/-- The tree, its anchor and all central construction laws are produced
from the actual normalized minimal invariant set. -/
theorem exists_switchingTreeData (D : WeakNormalizedData (X := X)) :
    Nonempty (SwitchingTreeData D) := by
  let A := resolventAnchorPoint D.nonempty D.closed D.convex D.selfMap
    D.nonexpansive D.weak_compact
  let U := Ultrafilter.of (Filter.atTop : Filter ℕ)
  exact ⟨switchingTreeDataOfAnchor D A U (Ultrafilter.of_le (Filter.atTop : Filter ℕ))⟩

end Nonexpansive

end

end MathlibAnnex
