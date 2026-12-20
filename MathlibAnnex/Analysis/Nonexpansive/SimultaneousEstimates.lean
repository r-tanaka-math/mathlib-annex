/-
Derived in part from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/TreeFiniteWitness.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Separate the two norm bounds for actual outputs
and retain all three estimates and the detector for the same terminal.
-/
import MathlibAnnex.Analysis.Nonexpansive.TreeFiniteWitness

/-!
# Simultaneous estimates for every nonroot block

For each truncation the same terminal index gives (6.2), (6.16), (6.17)
and their consequence for every block. The ideal root output is evaluated
at the node's level, whereas both actual root outputs use the full depth.
-/

namespace MathlibAnnex.Nonexpansive.SwitchingTreeData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {D : WeakNormalizedData (X := X)} (A : SwitchingTreeData D)

/-- The actual before and after roots compared with the label and ideal root,
respectively. The before estimate retains the contribution outside the block. -/
theorem block_norm_bounds_of_terminalDefect_le (N j : ℕ)
    (hD : A.evaluation.terminalDefect (N + 1) (A.terminal j) ≤
      A.tree.cumulativeMinimum (OrderedTree.retainedBudget A.label) N)
    (v : A.tree.TruncationNode N) :
    let k := v.1.val + 1
    let b := A.terminal j
    let U : X := A.evaluation.beforeBlock v.level_le (A.nodeLabel N) b v.2
    let V : X := A.evaluation.afterBlock v.level_le (A.nodeLabel N) b v.2
    let ψ : X := A.evaluation.evaluate k (A.evaluation.idealCutoff k A.anchor b v.2)
    ‖U - A.nodeLabel k v.2‖ ≤ 1 - A.weights.pathWeight k v.2 + 2 * A.budget k v.2 ∧
      ‖V - ψ‖ ≤ A.budget k v.2 := by
  let τ := A.tree.tolerance (OrderedTree.retainedBudget A.label)
  have ht : (∑ d ∈ Finset.Ico (v.1.val + 1) N, τ d) ≤ A.budget (v.1.val + 1) v.2 :=
    A.tree.tolerance_tail_le_budget (OrderedTree.retainedBudget A.label)
      (OrderedTree.retainedBudget_pos A.label) (Nat.le_refl _) v.level_le v.2
  have hb : A.evaluation.terminalDefect N (A.terminal j) ≤ A.budget (v.1.val + 1) v.2 :=
    (A.evaluation.terminalDefect_le_succ N (A.terminal j)).trans
      (hD.trans (A.tree.cumulativeMinimum_le_budget
        (OrderedTree.retainedBudget A.label) v.level_le v.2))
  exact ⟨A.evaluation.beforeBlock_norm_sub_label_le D.norm_sub_le_one A.anchor (A.terminal j)
      τ v.level_le v.2 (fun d _ p => A.child_average d p) ht (A.path_displacement _ _),
    A.evaluation.afterBlock_norm_sub_ideal_le A.anchor (A.terminal j)
      τ v.level_le v.2 (fun d _ p => A.child_average d p) ht hb⟩

/-- One terminal index works for all nonroot nodes, including the cutoff level.
The detector conclusion involves no division by the path weight. -/
theorem exists_simultaneous_block_estimates (N : ℕ) :
    ∃ j, A.evaluation.terminalDefect (N + 1) (A.terminal j) ≤
        A.tree.cumulativeMinimum (OrderedTree.retainedBudget A.label) N ∧
      ∀ v : A.tree.TruncationNode N,
        let k := v.1.val + 1
        let b := A.terminal j
        let f := A.functionalAt k v.2
        let e := A.budget k v.2
        let W := A.weights.pathWeight k v.2
        let y : X := A.nodeLabel k v.2
        let ψ : X := A.evaluation.evaluate k (A.evaluation.idealCutoff k A.anchor b v.2)
        let U : X := A.evaluation.beforeBlock v.level_le (A.nodeLabel N) b v.2
        let V : X := A.evaluation.afterBlock v.level_le (A.nodeLabel N) b v.2
        1 - 2 * e ≤ f (y - ψ) ∧
          ‖U - y‖ ≤ 1 - W + 2 * e ∧ ‖V - ψ‖ ≤ e ∧ W - 5 * e ≤ f (U - V) := by
  obtain ⟨j, hd, hD⟩ := A.exists_finite_terminal N
  refine ⟨j, hD, fun v => ?_⟩
  obtain ⟨hU, hV⟩ := A.block_norm_bounds_of_terminalDefect_le N j hD v
  exact ⟨hd v, hU, hV, block_detection_of_norm_bounds _ (A.functionalAt_norm _ _)
    _ _ _ _ _ _ (hd v) hU hV⟩

end MathlibAnnex.Nonexpansive.SwitchingTreeData
