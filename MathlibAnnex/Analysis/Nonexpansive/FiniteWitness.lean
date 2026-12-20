/-
Derived from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original file lean/OAI/Analysis/Nonexpansive/FiniteWitness.lean
Apache-2.0. See LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Relocated the module and renamed the namespaces
and local module references.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.SwitchingBlocks
import MathlibAnnex.Analysis.Nonexpansive.WeightedDeficit

namespace MathlibAnnex

/-!
# A common path witness from actual block detection

Every vector in this finite argument is the normalized increment of the same
actual right-to-left switching experiment.  The construction of the terminal
point and the proof of block detection are supplied by the later tree-data
integration; they are not assumptions of the final fixed-point theorem.
-/

noncomputable section

open scoped BigOperators

namespace Nonexpansive

namespace OrderedTree

/-- All nonroot nodes in a finite truncation, with their actual finite levels. -/
abbrev TruncationNode (T : OrderedTree) (N : ℕ) :=
  Σ k : Fin N, T.Node (k.val + 1)

namespace TruncationNode

variable {T : OrderedTree} {N : ℕ}

theorem level_le (v : T.TruncationNode N) : v.1.val + 1 ≤ N :=
  Nat.succ_le_of_lt v.1.isLt

end TruncationNode
end OrderedTree

namespace TreeEvaluation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : OrderedTree} {W : WeightedTree T} {K : Set X}
variable (E : TreeEvaluation W K)

/-- Actual before/after block detection yields one leaf whose own normalized
root increment is detected at every nonroot point of its ancestor path.
There is no lower bound on the positive path weights. -/
theorem finite_witness_of_block_detection
    (N : ℕ) (y : T.Node N → K) (b : K)
    (Y : Submodule ℝ X) (hY : ∀ a c : K, (a : X) - c ∈ Y)
    (hdiam : ∀ a c : K, ‖(a : X) - c‖ ≤ 1)
    (f : (k : ℕ) → T.Node k → X →L[ℝ] ℝ)
    (hf : ∀ k v, ‖f k v‖ ≤ 1)
    (e : T.TruncationNode N → ℝ)
    (he : (∑ v, e v) ≤ (1 : ℝ) / 128)
    (hblock : ∀ v : T.TruncationNode N,
      W.pathWeight (v.1.val + 1) v.2 - 5 * e v ≤
        f (v.1.val + 1) v.2
          ((E.beforeBlock v.level_le y b v.2 : X) -
            E.afterBlock v.level_le y b v.2)) :
    ∃ s : T.Node N,
      E.switchVector N y b s ∈ Y ∧ ‖E.switchVector N y b s‖ ≤ 1 ∧
        ∀ i (hi : i ≤ N), 0 < i →
          (1 : ℝ) / 2 ≤ f i (T.ancestorLE hi s) (E.switchVector N y b s) := by
  classical
  let R : T.TruncationNode N → T.Node N → Prop :=
    fun v s => T.ancestorLE v.level_le s = v.2
  let a : T.TruncationNode N → T.Node N → ℝ :=
    fun v s => f (v.1.val + 1) v.2 (E.switchVector N y b s)
  have hvector (s : T.Node N) :=
    E.switchVector_mem_norm_reconstruct N y b Y hY hdiam s
  have ha : ∀ v s, R v s → a v s ≤ 1 := by
    intro v s hrs
    exact functional_apply_le_one (f (v.1.val + 1) v.2)
      (hf _ _) (E.switchVector N y b s) (hvector s).2.1
  have hrow : ∀ v : T.TruncationNode N,
      (∑ s, if R v s then W.pathWeight N s * (1 - a v s) else 0) ≤ 5 * e v := by
    intro v
    have hv := block_deficit_of_detection
      (T.descendants v.level_le v.2) (W.pathWeight N) (E.switchVector N y b)
      (f (v.1.val + 1) v.2).toLinearMap
      (E.beforeBlock v.level_le y b v.2) (E.afterBlock v.level_le y b v.2)
      (W.pathWeight (v.1.val + 1) v.2) (e v)
      (W.descendant_sum_pathWeight v.level_le v.2)
      (E.switchVector_block_telescope v.level_le y b v.2) (hblock v)
    simpa only [OrderedTree.descendants, Finset.sum_filter, R, a,
      ContinuousLinearMap.coe_coe] using hv
  obtain ⟨_, _, s, _, hgood⟩ := finite_weighted_deficit R (W.pathWeight N) e a
    (W.pathWeight_nonneg N) (W.sum_pathWeight N) ha hrow he
  refine ⟨s, (hvector s).1, (hvector s).2.1, ?_⟩
  intro i hi hipos
  cases i with
  | zero => omega
  | succ k =>
      have hk : k < N := Nat.lt_of_succ_le hi
      let v : T.TruncationNode N := ⟨⟨k, hk⟩, T.ancestorLE hi s⟩
      have hv : R v s := rfl
      exact le_of_lt (hgood v hv)

end TreeEvaluation
end Nonexpansive

end

end MathlibAnnex
