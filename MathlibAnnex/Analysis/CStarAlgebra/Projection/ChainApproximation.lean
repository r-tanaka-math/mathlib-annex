/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.Chain

/-!
# Uniform norm approximation from one actual spectral chain

An interval increment of a monotone chain inherits its lower and upper
compression estimates from the two endpoint cuts. Summing these estimates
gives a norm error bounded by the partition mesh, with no dependence on
the number of intervals and no finite-spectrum assumption.

This file is an algebraic estimate. Applications must supply the actual
projection chain and its two compression inequalities; it does not replace
the general spectral multiplier recognition theorem.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CStarAlgebra

universe u
variable {A : Type u} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

theorem projectionChainIncrement_mul_upper
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P) (i : ℕ) :
    projectionChainIncrement P i * P (i + 1) = projectionChainIncrement P i := by
  have hpq := ((hP i).le_iff_mul_eq_left (hP (i + 1))).mp (hmono (Nat.le_succ i))
  rw [projectionChainIncrement, sub_mul, (hP (i + 1)).isIdempotentElem.eq, hpq]

theorem projectionChainIncrement_mul_complement_lower
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P) (i : ℕ) :
    projectionChainIncrement P i * (1 - P i) = projectionChainIncrement P i := by
  have hqp := ((hP i).le_iff_mul_eq_right (hP (i + 1))).mp (hmono (Nat.le_succ i))
  rw [projectionChainIncrement, mul_sub, mul_one, sub_mul, hqp,
    (hP i).isIdempotentElem.eq, sub_self, sub_zero]

theorem projectionChainIncrement_mul_source_mul
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (hcomm : ∀ i, Commute (P i) a) (i : ℕ) :
    projectionChainIncrement P i * a * projectionChainIncrement P i =
      projectionChainIncrement P i * a := by
  have he : IsStarProjection (projectionChainIncrement P i) :=
    isStarProjection_projectionChainIncrement P hP hmono i
  have hca : projectionChainIncrement P i * a = a * projectionChainIncrement P i := by
    rw [projectionChainIncrement, sub_mul, mul_sub, (hcomm (i + 1)).eq, (hcomm i).eq]
  calc
    projectionChainIncrement P i * a * projectionChainIncrement P i =
        projectionChainIncrement P i * (a * projectionChainIncrement P i) := mul_assoc _ _ _
    _ = projectionChainIncrement P i * (projectionChainIncrement P i * a) := by rw [← hca]
    _ = projectionChainIncrement P i * a := by rw [← mul_assoc, he.isIdempotentElem.eq]

/-- The same interval increment inherits the lower endpoint estimate
from the complementary lower cut. -/
theorem smul_projectionChainIncrement_le_mul
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (hcomm : ∀ i, Commute (P i) a) (t : ℕ → ℝ)
    (hlow : ∀ i, t i • (1 - P i) ≤ (1 - P i) * a) (i : ℕ) :
    t i • projectionChainIncrement P i ≤ projectionChainIncrement P i * a := by
  have he := isStarProjection_projectionChainIncrement P hP hmono i
  have h := star_left_conjugate_le_conjugate (hlow i) (projectionChainIncrement P i)
  simpa only [he.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    projectionChainIncrement_mul_complement_lower P hP hmono i, he.isIdempotentElem.eq,
    projectionChainIncrement_mul_source_mul P hP hmono a hcomm i] using h

/-- The same interval increment inherits the upper endpoint estimate
from the upper cut. -/
theorem projectionChainIncrement_mul_le_smul
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (hcomm : ∀ i, Commute (P i) a) (t : ℕ → ℝ)
    (hupp : ∀ i, P i * a ≤ t i • P i) (i : ℕ) :
    projectionChainIncrement P i * a ≤ t (i + 1) • projectionChainIncrement P i := by
  have he := isStarProjection_projectionChainIncrement P hP hmono i
  have h := star_left_conjugate_le_conjugate (hupp (i + 1)) (projectionChainIncrement P i)
  simpa only [he.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    projectionChainIncrement_mul_upper P hP hmono i, he.isIdempotentElem.eq,
    projectionChainIncrement_mul_source_mul P hP hmono a hcomm i] using h

/-- The actual step sum using lower endpoints approximates the original
self-adjoint element within the uniform mesh. The endpoint assumptions
mean that the finite chain covers its whole represented space. -/
theorem norm_sub_projectionChainStep_le_mesh
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (ha : IsSelfAdjoint a) (hcomm : ∀ i, Commute (P i) a)
    (t : ℕ → ℝ) (n : ℕ) (hzero : P 0 = 0) (hone : P n = 1)
    (hlow : ∀ i, t i • (1 - P i) ≤ (1 - P i) * a)
    (hupp : ∀ i, P i * a ≤ t i • P i)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ i < n, t (i + 1) - t i ≤ ε) :
    ‖a - projectionChainStep P t n‖ ≤ ε := by
  have hsum : (∑ i ∈ Finset.range n, projectionChainIncrement P i * a) = a := by
    rw [← Finset.sum_mul, sum_range_projectionChainIncrement, hone, hzero, sub_zero, one_mul]
  have hlo : projectionChainStep P t n ≤ a := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ =>
      smul_projectionChainIncrement_le_mul P hP hmono a hcomm t hlow i
  have hhi : a ≤ projectionChainStep P (fun i => t (i + 1)) n := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ =>
      projectionChainIncrement_mul_le_smul P hP hmono a hcomm t hupp i
  have hgap : projectionChainStep P (fun i => t (i + 1)) n - projectionChainStep P t n ≤
      ε • (1 : A) := by
    unfold projectionChainStep
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    calc
      (∑ i ∈ Finset.range n, (t (i + 1) - t i) • projectionChainIncrement P i) ≤
          ∑ i ∈ Finset.range n, ε • projectionChainIncrement P i :=
        Finset.sum_le_sum fun i hi => smul_le_smul_of_nonneg_right
          (hmesh i (Finset.mem_range.mp hi))
          (isStarProjection_projectionChainIncrement P hP hmono i).nonneg
      _ = ε • (∑ i ∈ Finset.range n, projectionChainIncrement P i) := by rw [Finset.smul_sum]
      _ = ε • (1 : A) := by rw [sum_range_projectionChainIncrement, hone, hzero, sub_zero]
  have herr : a - projectionChainStep P t n ≤ ε • (1 : A) :=
    (sub_le_sub_right hhi _).trans hgap
  have hself : IsSelfAdjoint (a - projectionChainStep P t n) :=
    ha.sub (isSelfAdjoint_projectionChainStep P hP hmono t n)
  calc
    ‖a - projectionChainStep P t n‖ ≤ max ‖(0 : A)‖ ‖ε • (1 : A)‖ :=
      IsSelfAdjoint.norm_le_max_of_le_of_le (sub_nonneg.mpr hlo) herr hself
    _ = ε * ‖(1 : A)‖ := by
      rw [norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
      (IsStarProjection.norm_le (1 : A) (IsStarProjection.one A)) hε
    _ = ε := mul_one ε

end CStarAlgebra
