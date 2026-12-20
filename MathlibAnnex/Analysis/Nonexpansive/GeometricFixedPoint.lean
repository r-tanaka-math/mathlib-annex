/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof following Exact Mathematics with AI, FPP article v1, §§1, 6–8.
-/
import MathlibAnnex.Analysis.Nonexpansive.BlockResponse
import MathlibAnnex.Analysis.Nonexpansive.TreeProducer
import MathlibAnnex.Analysis.Nonexpansive.SimultaneousEstimates
import MathlibAnnex.Analysis.Nonexpansive.ResponseLimit
import MathlibAnnex.Analysis.Nonexpansive.LevelVanishing
import MathlibAnnex.Analysis.Nonexpansive.WeakAnalysis
import MathlibAnnex.Analysis.Nonexpansive.OriginalNorm
import MathlibAnnex.Analysis.Convex.Tree.Slice

/-!
# The geometric small-slice fixed-point theorem

The entire response at depth N comes from one terminal. No compactness
assumption on the unit ball of the difference space enters this argument.
-/

noncomputable section
open Filter MathlibAnnex.ConvexTree
open scoped Topology Pointwise

namespace MathlibAnnex.Nonexpansive

/-- The geometric formulation of the Radon–Nikodým property in (1.2). -/
def HasSmallSliceProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set X, C.Nonempty → IsClosed C → Bornology.IsBounded C → Convex ℝ C →
    MathlibAnnex.Convex.HasSmallSlices C

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {D : WeakNormalizedData (X := X)}

namespace SwitchingTreeData
variable (A : SwitchingTreeData D)

/-- Choose once per depth, before specifying a vertex. -/
def terminalIndex (N : ℕ) : ℕ := (A.exists_finite_terminal N).choose

/-- The response includes the root and all internal vertices. -/
def response (N : ℕ) : ∀ k, A.tree.Node k → X :=
  A.evaluation.blockDifference N (A.nodeLabel N) (A.terminal (A.terminalIndex N))

theorem response_mem (N k : ℕ) (v : A.tree.Node k) (h : k ≤ N) :
    A.response N k v ∈ D.carrier - D.carrier :=
  A.evaluation.blockDifference_mem h _ _ v

theorem response_norm_le (N k : ℕ) (v : A.tree.Node k) :
    ‖A.response N k v‖ ≤ pathWeight A.weights.toFiniteLevelTree k v :=
  (A.evaluation.norm_blockDifference_le D.norm_sub_le_one N _ _ k v).trans_eq
    (A.weights.pathWeight_toFiniteLevelTree k v).symm

theorem response_additive (N k : ℕ) (a : A.tree.Node k) (h : k < N) :
    A.response N k a = ∑ v ∈ children A.weights.toFiniteLevelTree a, A.response N (k+1) v :=
  A.evaluation.blockDifference_additive h _ _ a

theorem response_detection (N n : ℕ) (v : A.tree.Node (n+1)) (h : n+1 ≤ N) :
    pathWeight A.weights.toFiniteLevelTree (n+1) v - 5 * A.budget (n+1) v ≤
      A.functional n v (A.response N (n+1) v) := by
  obtain ⟨hd, hD⟩ := (A.exists_finite_terminal N).choose_spec
  rw [A.weights.pathWeight_toFiniteLevelTree, response, A.evaluation.blockDifference_eq h]
  exact A.finite_block_detection N (A.terminalIndex N) hd hD ⟨⟨n, h⟩, v⟩

/-- At every cutoff, the two error bounds and ideal detection refer to
the very same index used by the responses in the limiting argument. -/
theorem response_estimates (N n : ℕ) (v : A.tree.Node (n+1)) (h : n+1 ≤ N) :
    let b := A.terminal (A.terminalIndex N)
    let ψ : X := A.evaluation.evaluate (n+1) (A.evaluation.idealCutoff (n+1) A.anchor b v)
    let y : X := A.nodeLabel (n+1) v
    let e := A.budget (n+1) v
    1 - 2 * e ≤ A.functional n v (y - ψ) ∧
      ‖(A.evaluation.beforeBlock h (A.nodeLabel N) b v : X) - y‖ ≤
        1 - A.weights.pathWeight (n+1) v + 2 * e ∧
      ‖(A.evaluation.afterBlock h (A.nodeLabel N) b v : X) - ψ‖ ≤ e := by
  obtain ⟨hd, hD⟩ := (A.exists_finite_terminal N).choose_spec
  exact ⟨hd ⟨⟨n, h⟩, v⟩, A.block_norm_bounds_of_terminalDefect_le N (A.terminalIndex N)
    hD ⟨⟨n, h⟩, v⟩⟩

/-- The same weights and detectors persist through the common subsequence. -/
theorem exists_limitTree :
    ∃ d : ∀ n, A.tree.Node n → X, (∀ n v, d n v ∈ differenceSpan D.carrier) ∧
      (∀ n v, ‖d n v‖ ≤ 1) ∧
      (∀ n a, d n a = ∑ v ∈ children A.weights.toFiniteLevelTree a,
        A.weights.weight n v • d (n+1) v) ∧
      Tendsto (weightedDeficit A.weights.toFiniteLevelTree d A.functional) atTop (𝓝 0) :=
  exists_limitTree_of_responses D.nonempty D.separable D.weak_compact
    A.weights.toFiniteLevelTree A.response A.functional (fun n => A.budget (n+1))
    A.response_mem (fun N k v _ => A.response_norm_le N k v)
    A.response_additive A.response_detection A.functional_norm A.tendsto_sum_budget

theorem not_hasSmallSliceProperty (A : SwitchingTreeData D) : ¬ HasSmallSliceProperty X := by
  intro hX
  obtain ⟨d, hy, hd, hbar, hq⟩ := A.exists_limitTree
  let T := A.weights.toFiniteLevelTree
  exact not_hasSmallSlices_of_weightedDetection T d A.functional (differenceSpan D.carrier)
    hy hd hbar A.functional_norm A.eventually_abs_functional_apply_lt hq
    (hX _ (positiveHull_nonempty T d) (isClosed_positiveHull T d)
      (isBounded_positiveHull T d hd) (convex_positiveHull T d))

end SwitchingTreeData

/-- Theorem 1.1 for a nonexpansive self-map of a weakly compact convex set. -/
theorem exists_fixedPoint_of_hasSmallSliceProperty
    (hX : HasSmallSliceProperty X) (C : Set X) (hC : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) : ∃ x : C, F x = x := by
  by_contra h
  obtain ⟨D⟩ := exists_weakNormalizedData_of_counterexample hC hw hc F hF
    (fun x hx => h ⟨x, hx⟩)
  obtain ⟨A⟩ := exists_switchingTreeData D
  exact A.not_hasSmallSliceProperty hX

/-- The ambient-map formulation of Theorem 1.1. -/
theorem exists_ambient_fixedPoint_of_hasSmallSliceProperty
    (hX : HasSmallSliceProperty X) (C : Set X) (hC : C.Nonempty)
    (hw : WeaklyCompact C) (hc : Convex ℝ C)
    (F : X → X) (hm : Set.MapsTo F C C)
    (hf : ∀ a ∈ C, ∀ b ∈ C, ‖F a - F b‖ ≤ ‖a - b‖) : ∃ x ∈ C, F x = x := by
  let f : C → C := fun x => ⟨F x, hm x.property⟩
  obtain ⟨x, hx⟩ := exists_fixedPoint_of_hasSmallSliceProperty hX C hC hw hc f
    ((nonexpansiveOn_iff_lipschitzWith_one C f).mp fun a b =>
      hf _ a.property _ b.property)
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

end MathlibAnnex.Nonexpansive
end
