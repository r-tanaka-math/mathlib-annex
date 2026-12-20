/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §§8.1–8.2. No upstream Lean proofs are ported.
See the repository LICENSE for Apache-2.0 terms.
-/
module

public import MathlibAnnex.Analysis.Convex.Tree.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith

/-!
# Weighted functional deficit

Index `n` always refers to functionals on level `n + 1`. Estimates use the total
weighted deficit. No individual transition probability is inverted.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace MathlibAnnex.ConvexTree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (T : FiniteLevelTree) (d : ∀ n, T.ι n → X)
  (f : ∀ n, T.ι (n + 1) → (X →L[ℝ] ℝ))

/-- The deficit at level `n + 1`, denoted by `q_{n+1}` in the article. -/
def weightedDeficit (n : ℕ) : ℝ :=
  ∑ v, pathWeight T (n + 1) v * (1 - f n v (d (n + 1) v))

theorem deficitTerm_nonneg (hd : ∀ n v, ‖d n v‖ ≤ 1) (hf : ∀ n v, ‖f n v‖ ≤ 1)
    (n : ℕ) (v : T.ι (n + 1)) :
    0 ≤ pathWeight T (n + 1) v * (1 - f n v (d (n + 1) v)) := by
  apply mul_nonneg (pathWeight_nonneg T _ _)
  apply sub_nonneg.mpr
  exact (le_abs_self _).trans (((f n v).le_of_opNorm_le (hf n v) _).trans
    (by rw [one_mul]; exact hd _ _))

theorem weightedDeficit_nonneg (hd : ∀ n v, ‖d n v‖ ≤ 1) (hf : ∀ n v, ‖f n v‖ ≤ 1)
    (n : ℕ) : 0 ≤ weightedDeficit T d f n :=
  Finset.sum_nonneg fun v _ => deficitTerm_nonneg T d f hd hf n v

/-- A level budget suffices even if it is not small relative to an individual path weight. -/
theorem tendsto_weightedDeficit_of_budget (e : ∀ n, T.ι (n + 1) → ℝ)
    (hb : ∀ n v, 0 ≤ pathWeight T (n + 1) v * (1 - f n v (d (n + 1) v)) ∧
      pathWeight T (n + 1) v * (1 - f n v (d (n + 1) v)) ≤ 5 * e n v)
    (he : Tendsto (fun n => ∑ v, e n v) atTop (𝓝 0)) :
    Tendsto (weightedDeficit T d f) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => 5 * ∑ v, e n v) atTop (𝓝 0) by
      simpa only [mul_zero] using he.const_mul 5) ?_ ?_
  · exact fun n => Finset.sum_nonneg fun v _ => (hb n v).1
  · intro n
    change weightedDeficit T d f n ≤ 5 * ∑ v, e n v
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (hb n v).2

/-- A functional small at one fixed point has a definite deficit throughout a small set. -/
theorem half_sub_diam_le_deficit {S : Set X} (hb : Bornology.IsBounded S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {g : X →L[ℝ] ℝ} (hg : ‖g‖ ≤ 1)
    (hs : |g x| ≤ (1 - Metric.diam S) / 2) :
    (1 - Metric.diam S) / 2 ≤ 1 - g y := by
  have hdist := Metric.dist_le_diam_of_mem hb hy hx
  rw [dist_eq_norm] at hdist
  have hsub : g (y - x) ≤ Metric.diam S :=
    (le_abs_self _).trans ((g.le_of_opNorm_le hg _).trans (by rwa [one_mul]))
  rw [map_sub] at hsub
  linarith only [hsub, (le_abs_self _).trans hs]

/-- Retain any subfamily of the level. Normalize the estimate by a single fixed
positive weight `w`, not by the varying weights of the vertices being summed. -/
theorem le_weightedDeficit_div (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (hf : ∀ n v, ‖f n v‖ ≤ 1) (n : ℕ) (s : Finset (T.ι (n + 1)))
    {w κ c : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hm : κ ≤ ∑ v ∈ s, pathWeight T (n + 1) v / w)
    (hs : ∀ v ∈ s, c ≤ 1 - f n v (d (n + 1) v)) :
    κ * c ≤ weightedDeficit T d f n / w := by
  calc
    _ ≤ (∑ v ∈ s, pathWeight T (n + 1) v / w) * c :=
      mul_le_mul_of_nonneg_right hm hc
    _ = (∑ v ∈ s, pathWeight T (n + 1) v * c) / w := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_right_comm _ w⁻¹ c]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hw.le
      refine le_trans (Finset.sum_le_sum (fun v hv =>
        mul_le_mul_of_nonneg_left (hs v hv) (pathWeight_nonneg T _ v))) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun v _ _ => deficitTerm_nonneg T d f hd hf n v)

end MathlibAnnex.ConvexTree
