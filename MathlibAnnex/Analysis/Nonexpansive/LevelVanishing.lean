/-
New Lean proofs for the FPP note, version 1, §8. Apache-2.0, see LICENSE.
The bound on dense differences reuses the detector estimate and closed-span
lemma ported from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a,
lean/OAI/Analysis/Nonexpansive/{BranchContradiction,FunctionalVanishing}.lean.
-/
import MathlibAnnex.Analysis.Nonexpansive.SwitchingTreeData
import MathlibAnnex.Analysis.Nonexpansive.BranchContradiction
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Finset.Max

/-!
# Vanishing on levels of the switching tree

For each vector choose a detector maximizing the absolute evaluation on each
level. These selections need not form a branch. The total error on each level
dominates the error of every selected detector. Its vanishing yields both the
uniform detector bound and the budget estimate for the weighted deficit.
-/

open Filter Topology

namespace MathlibAnnex.Nonexpansive.SwitchingTreeData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {D : WeakNormalizedData (X := X)} (A : SwitchingTreeData D)

/-- Summability of the error budget over all vertices gives convergence to zero
of the total budget on level `n + 1`. -/
theorem tendsto_sum_budget :
    Tendsto (fun n => ∑ v, A.budget (n + 1) v) atTop (𝓝 0) := by
  simpa only [tsum_fintype] using A.summable_budget.sigma.tendsto_atTop_zero

/-- Any choice of one vertex from each nonroot level has detectors converging
pointwise to zero on the difference span. -/
theorem tendsto_functional_apply (b : (n : ℕ) → A.tree.Node (n + 1))
    (x : X) (hx : x ∈ differenceSpan D.carrier) :
    Tendsto (fun n => A.functional n (b n) x) atTop (𝓝 0) := by
  apply tendsto_zero_of_mem_closedSpan (fun n => A.functional n (b n))
    (fun n => A.functional_norm n (b n))
    (s := Set.range (fun ij : ℕ × ℕ => (D.z ij.1 : X) - (D.z ij.2 : X)))
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine squeeze_zero_norm' ?_ A.tendsto_sum_budget
    refine eventually_atTop.mpr ⟨max i j, fun n hn => ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_apply_sub_le_of_detector (A.functional n (b n))
      (A.functional_norm n (b n)) (A.nodeLabel (n + 1) (b n)) (D.z i) (D.z j)
      (A.budget (n + 1) (b n)) (D.norm_sub_le_one _ _) (D.norm_sub_le_one _ _)
      (A.dense_detector n (b n) i (Nat.lt_succ_of_le ((le_max_left i j).trans hn)))
      (A.dense_detector n (b n) j (Nat.lt_succ_of_le ((le_max_right i j).trans hn)))).trans
        (Finset.single_le_sum (f := A.budget (n + 1)) (fun v _ => (A.budget_pos n v).le)
          (Finset.mem_univ (b n)))
  · rwa [closure_span_pairwiseDifferences_eq_differenceSpan D.z D.dense_z]

/-- For each fixed vector in the difference span, evaluations vanish uniformly
over all vertices of a level. No uniformity in the vector is claimed. -/
theorem eventually_abs_functional_apply_lt (x : X) (hx : x ∈ differenceSpan D.carrier)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v, |A.functional n v x| < η := by
  have hmax (n : ℕ) : ∃ w, ∀ v, |A.functional n v x| ≤ |A.functional n w x| := by
    obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
      (fun v => |A.functional n v x|) ⟨⟨0, A.tree.size_pos _⟩, Finset.mem_univ _⟩
    exact ⟨w, fun v => hw v (Finset.mem_univ _)⟩
  choose b hb using hmax
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (A.tendsto_functional_apply b x hx) η hη
  refine ⟨N, fun n hn v => (hb n v).trans_lt ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hN n hn

end MathlibAnnex.Nonexpansive.SwitchingTreeData
