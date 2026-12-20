/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite orthogonal projection sums and their uniform norm estimate

The finite sum is an actual element of the given algebra. Pairwise zero
products make it a projection. A real weighted sum is bounded in norm by
any common bound on the absolute values of its coefficients, independently
of the number of summands. The algebra need not be unital or nonzero.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace IsStarProjection

universe u v
variable {R : Type u} {ι : Type v} [NonUnitalSemiring R] [StarRing R]

/-- A finite family of mutually orthogonal actual projections has a
projection as its literal sum. The empty family is included. -/
theorem finset_sum_of_pairwise_mul_eq_zero
    (s : Finset ι) (p : ι → R)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    IsStarProjection (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using IsStarProjection.zero R
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply (hp a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi)
            j (Finset.mem_insert_of_mem hj) hij))
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      apply horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      intro haj
      exact ha (haj.symm ▸ hj)

end IsStarProjection

namespace CStarAlgebra

universe u v
variable {A : Type u} {ι : Type v}
variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A real weighted sum of actual self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_sum_real_smul
    (s : Finset ι) (p : ι → A) (r : ι → ℝ)
    (hp : ∀ i ∈ s, IsSelfAdjoint (p i)) :
    IsSelfAdjoint (∑ i ∈ s, r i • p i) := by
  change star (∑ i ∈ s, r i • p i) = ∑ i ∈ s, r i • p i
  simp only [star_sum, star_smul, star_trivial]
  exact Finset.sum_congr rfl fun i hi => congrArg (fun x : A => r i • x) (hp i hi).star_eq

/-- The bound depends on the coefficients, not on the length of the
orthogonal family. This is the estimate used for spectral refinements. -/
theorem norm_sum_real_smul_projections_le
    (s : Finset ι) (p : ι → A) (r : ι → ℝ)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    {C : ℝ} (hC : 0 ≤ C) (hr : ∀ i ∈ s, |r i| ≤ C) :
    ‖∑ i ∈ s, r i • p i‖ ≤ C := by
  have hsum : IsStarProjection (∑ i ∈ s, p i) :=
    IsStarProjection.finset_sum_of_pairwise_mul_eq_zero s p hp horth
  have hself : IsSelfAdjoint (∑ i ∈ s, r i • p i) :=
    isSelfAdjoint_sum_real_smul s p r fun i hi => (hp i hi).isSelfAdjoint
  have hlo : (-C) • (∑ i ∈ s, p i) ≤ ∑ i ∈ s, r i • p i := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun i hi =>
      smul_le_smul_of_nonneg_right (abs_le.mp (hr i hi)).1 (hp i hi).nonneg
  have hhi : (∑ i ∈ s, r i • p i) ≤ C • (∑ i ∈ s, p i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun i hi =>
      smul_le_smul_of_nonneg_right (abs_le.mp (hr i hi)).2 (hp i hi).nonneg
  calc
    ‖∑ i ∈ s, r i • p i‖ ≤
        max ‖(-C) • (∑ i ∈ s, p i)‖ ‖C • (∑ i ∈ s, p i)‖ :=
      IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi hself
    _ = C * ‖∑ i ∈ s, p i‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hC, max_self]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (IsStarProjection.norm_le _ hsum) hC
    _ = C := mul_one C

/-- Two choices of coefficients on the same actual orthogonal family
have a norm difference bounded by their uniform scalar difference. -/
theorem norm_sum_real_smul_projections_sub_le
    (s : Finset ι) (p : ι → A) (r t : ι → ℝ)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hrt : ∀ i ∈ s, |r i - t i| ≤ ε) :
    ‖(∑ i ∈ s, r i • p i) - ∑ i ∈ s, t i • p i‖ ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  exact norm_sum_real_smul_projections_le s p (fun i => r i - t i) hp horth hε hrt

end CStarAlgebra
