/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.Chain
import Mathlib.Data.Nat.Basic

/-!
# Literal two-fold refinement of an actual projection chain

The coarse step is refined inside the same monotone projection chain.
The difference from the fine step is exactly a real weighted sum of the
odd increments. Their actual orthogonality yields a uniform norm estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CStarAlgebra

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

private theorem sum_range_double_even_odd (f : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), f j) =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 from rfl,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      abel

/-- Two-fold refinement keeps every coarse interval and each of its
two actual increments. -/
theorem projectionChainStep_double_refinement (P : ℕ → A) (r : ℕ → ℝ) (n : ℕ) :
    projectionChainStep (P ∘ fun i => 2 * i) (fun i => r (2 * i)) n =
      ∑ i ∈ Finset.range n,
        (r (2 * i) • projectionChainIncrement P (2 * i) +
          r (2 * i) • projectionChainIncrement P (2 * i + 1)) := by
  unfold projectionChainStep
  apply Finset.sum_congr rfl
  intro i hi
  have he : projectionChainIncrement (P ∘ fun j => 2 * j) i =
      projectionChainIncrement P (2 * i) + projectionChainIncrement P (2 * i + 1) := by
    dsimp only [projectionChainIncrement, Function.comp_apply]
    rw [Nat.mul_add, Nat.mul_one]
    abel
  rw [he, smul_add]

/-- The fine/coarse difference is an actual weighted sum on the odd
increments of this one chain. -/
theorem projectionChainStep_double_sub (P : ℕ → A) (r : ℕ → ℝ) (n : ℕ) :
    projectionChainStep P r (2 * n) -
        projectionChainStep (P ∘ fun i => 2 * i) (fun i => r (2 * i)) n =
      ∑ i ∈ Finset.range n,
        (r (2 * i + 1) - r (2 * i)) • projectionChainIncrement P (2 * i + 1) := by
  rw [projectionChainStep_double_refinement]
  change (∑ j ∈ Finset.range (2 * n), r j • projectionChainIncrement P j) - _ = _
  rw [sum_range_double_even_odd, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sub_smul]
  abel

/-- The refinement error is bounded by the coefficient change on each
odd subinterval, independently of the total number of intervals. -/
theorem norm_projectionChainStep_double_sub_le
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (r : ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ i < n, |r (2 * i + 1) - r (2 * i)| ≤ ε) :
    ‖projectionChainStep P r (2 * n) -
      projectionChainStep (P ∘ fun i => 2 * i) (fun i => r (2 * i)) n‖ ≤ ε := by
  rw [projectionChainStep_double_sub]
  apply norm_sum_real_smul_projections_le (Finset.range n)
    (fun i => projectionChainIncrement P (2 * i + 1))
    (fun i => r (2 * i + 1) - r (2 * i))
  · intro i hi
    exact isStarProjection_projectionChainIncrement P hP hmono (2 * i + 1)
  · intro i hi j hj hij
    apply projectionChainIncrement_mul_eq_zero_of_ne P hP hmono
    omega
  · exact hε
  · intro i hi
    exact hr i (Finset.mem_range.mp hi)

end CStarAlgebra
