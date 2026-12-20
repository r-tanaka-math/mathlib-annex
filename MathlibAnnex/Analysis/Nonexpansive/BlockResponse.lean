/-
MathlibAnnex, Apache-2.0. New proofs for the Exact Mathematics with AI
FPP article v1, §§4 and 6, including zero weights. The raw telescoping
argument specializes the preliminary FPPB0 estimates to the ordered tree.
-/
import MathlibAnnex.Analysis.Nonexpansive.SwitchingBlocks
import MathlibAnnex.Analysis.Convex.Tree.Basic

/-! # All block responses from a single finite experiment -/

noncomputable section

open scoped Pointwise
open MathlibAnnex.ConvexTree

namespace MathlibAnnex.Nonexpansive

variable {T : OrderedTree}

namespace WeightedTree

/-- Forget order without changing any level, parent fiber or coefficient. -/
abbrev toFiniteLevelTree (W : WeightedTree T) : FiniteLevelTree where
  ι := T.Node
  finiteLevel := fun _ => inferInstance
  levelNonempty := fun k => ⟨⟨0, T.size_pos k⟩⟩
  rootUnique := ⟨fun a b => (T.eq_root a).trans (T.eq_root b).symm⟩
  parent := T.parent
  α := W.weight
  α_nonneg := W.weight_nonneg
  sum_α := by
    intro k a
    exact (Finset.sum_congr (by ext; simp) (fun _ _ => rfl)).trans (W.weight_sum k a)

@[simp] theorem pathWeight_toFiniteLevelTree (W : WeightedTree T) (k : ℕ) (v : T.Node k) :
    ConvexTree.pathWeight W.toFiniteLevelTree k v = W.pathWeight k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ConvexTree.pathWeight_succ, pathWeight_succ]
    exact congrArg (· * W.weight k v) (ih (T.parent k v))

end WeightedTree

/-- Partition a descendant interval into its child intervals. -/
theorem OrderedTree.sum_descendants_children {E : Type*} [AddCommMonoid E]
    (T : OrderedTree) {k N : ℕ} (h : k < N) (a : T.Node k) (g : T.Node N → E) :
    ∑ s ∈ T.descendants h.le a, g s =
      ∑ v ∈ Finset.univ.filter (fun v => T.parent k v = a),
        ∑ s ∈ T.descendants (Nat.succ_le_of_lt h) v, g s := by
  have he (s : T.Node N) :
      T.ancestorLE h.le s = T.parent k (T.ancestorLE (Nat.succ_le_of_lt h) s) := by
    rw [T.ancestorLE_trans_apply (Nat.le_succ k) (Nat.succ_le_of_lt h),
      T.ancestorLE_succ_apply]
  have hm : ∀ s ∈ T.descendants h.le a, T.ancestorLE (Nat.succ_le_of_lt h) s ∈
      Finset.univ.filter (fun v => T.parent k v = a) := by
    intro s hs
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← he] using
      (T.mem_descendants _ _ _).mp hs
  rw [← Finset.sum_fiberwise_of_maps_to hm g]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, OrderedTree.mem_descendants, he]
  exact and_iff_right_of_imp fun hs => hs ▸ (Finset.mem_filter.mp hv).2

namespace TreeEvaluation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {W : WeightedTree T} {K : Set X} (E : TreeEvaluation W K)

/-- Raw difference S_hi − S_lo, extended by zero above the cutoff. -/
def blockDifference (N : ℕ) (y : T.Node N → K) (b : K) (k : ℕ) (v : T.Node k) : X :=
  if h : k ≤ N then (E.beforeBlock h y b v : X) - E.afterBlock h y b v else 0

theorem blockDifference_eq {N k : ℕ} (h : k ≤ N) (y : T.Node N → K) (b : K)
    (v : T.Node k) : E.blockDifference N y b k v =
      (E.beforeBlock h y b v : X) - E.afterBlock h y b v :=
  by simp [blockDifference, h]

theorem blockDifference_mem {N k : ℕ} (h : k ≤ N) (y : T.Node N → K) (b : K)
    (v : T.Node k) : E.blockDifference N y b k v ∈ K - K := by
  rw [E.blockDifference_eq h]
  exact Set.sub_mem_sub (E.beforeBlock h y b v).property (E.afterBlock h y b v).property

theorem blockDifference_eq_sum {N k : ℕ} (h : k ≤ N) (y : T.Node N → K) (b : K)
    (v : T.Node k) :
    E.blockDifference N y b k v = ∑ s ∈ T.descendants h v,
      ((E.switchRoot N y b (s.val + 1) : X) - E.switchRoot N y b s.val) :=
  (E.blockDifference_eq h y b v).trans (E.switchRoot_block_telescope h y b v).symm

/-- No normalization at a leaf. All summands use the same root sequence. -/
theorem blockDifference_additive {N k : ℕ} (h : k < N) (y : T.Node N → K) (b : K)
    (a : T.Node k) :
    E.blockDifference N y b k a = ∑ v ∈ children W.toFiniteLevelTree a,
      E.blockDifference N y b (k+1) v := by
  rw [E.blockDifference_eq_sum h.le, T.sum_descendants_children h]
  exact Finset.sum_congr (by ext; simp [ConvexTree.children, WeightedTree.toFiniteLevelTree]) fun v _ => (E.blockDifference_eq_sum h y b v).symm

theorem norm_blockDifference_le (hdiam : ∀ a c : K, ‖(a : X) - c‖ ≤ 1)
    (N : ℕ) (y : T.Node N → K) (b : K) (k : ℕ) (v : T.Node k) :
    ‖E.blockDifference N y b k v‖ ≤ W.pathWeight k v := by
  by_cases h : k ≤ N
  · rw [E.blockDifference_eq_sum h]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ =>
      E.switchRoot_single_norm_le_weight N y b hdiam s).trans_eq
        (W.descendant_sum_pathWeight h v))
  · simpa [blockDifference, h] using W.pathWeight_nonneg k v

theorem blockDifference_eq_zero (hdiam : ∀ a c : K, ‖(a : X) - c‖ ≤ 1)
    (N : ℕ) (y : T.Node N → K) (b : K) (k : ℕ) (v : T.Node k)
    (hz : W.pathWeight k v = 0) : E.blockDifference N y b k v = 0 :=
  norm_le_zero_iff.mp ((E.norm_blockDifference_le hdiam N y b k v).trans_eq hz)

end TreeEvaluation
end MathlibAnnex.Nonexpansive
end
