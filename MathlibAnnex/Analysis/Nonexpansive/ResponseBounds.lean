/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proofs tracking the internal descendant sums in §6, FPP note v1.
-/
import MathlibAnnex.Analysis.Nonexpansive.GeometricFixedPoint

/-! # Local terminal errors for the simultaneous experiment -/

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem TreeEvaluation.sum_subtreeDefectAt_le_terminalDefect
    {T : OrderedTree} {W : WeightedTree T} {K : Set X} (E : TreeEvaluation W K)
    {k : ℕ} (N : ℕ) (b : K) (v : T.Node k) :
    ∑ d ∈ Finset.Ico k N, E.subtreeDefectAt b v d ≤ E.terminalDefect N b := by
  calc
    _ ≤ ∑ d ∈ Finset.Ico k N, ∑ s : T.Node d, ‖(E.map d s b : X) - b‖ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [subtreeDefectAt, dite_eq_left (Finset.mem_Ico.mp hd).1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => norm_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hd => Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The exact sum counts internal nodes below v and stops before the cutoff.
This holds for all vertices, including those lying on paths of zero mass. -/
theorem SwitchingTreeData.terminal_subtree_estimates [CompleteSpace X]
    {D : WeakNormalizedData (X := X)} (A : SwitchingTreeData D)
    {k N : ℕ} (h : k ≤ N) (v : A.tree.Node k) (H : A.tree.Node N → D.carrier)
    (hH : ∀ s ∈ A.tree.descendants h v, H s = A.terminal (A.terminalIndex N)) :
    let b := A.terminal (A.terminalIndex N)
    let s := ∑ d ∈ Finset.Ico k N, A.evaluation.subtreeDefectAt b v d
    ‖(A.evaluation.subtreeOutput h H v : X) - b‖ ≤ s ∧
    s ≤ A.tree.cumulativeMinimum (OrderedTree.retainedBudget A.label) N :=
  ⟨A.evaluation.subtreeOutput_norm_sub_le_sum_subtreeDefectAt h H _ v hH,
    (A.evaluation.sum_subtreeDefectAt_le_terminalDefect N _ v).trans
      ((A.evaluation.terminalDefect_le_succ N _).trans (A.exists_finite_terminal N).choose_spec.2)⟩

end MathlibAnnex.Nonexpansive
