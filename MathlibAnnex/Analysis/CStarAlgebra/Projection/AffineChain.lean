/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.ChainApproximation

/-!
# Affine projection steps and an annihilating initial endpoint

The first cut may be a nonzero kernel projection. It suffices that it
annihilates the original element. At a zero scalar left endpoint, finite
summation by parts rewrites the actual step as a positive sum of open
complementary cuts.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CStarAlgebra

universe u
variable {A : Type u}

section NonUnital
variable [NonUnitalCStarAlgebra A]

/-- Finite summation by parts with the initial scalar coefficient zero. -/
theorem projectionChainStep_affine_zero
    (P : ℕ → A) (δ : ℝ) (n : ℕ) :
    projectionChainStep P (fun i => (i : ℝ) * δ) (n + 1) =
      ((n : ℝ) * δ) • P (n + 1) - δ • ∑ j ∈ Finset.range n, P (j + 1) := by
  induction n with
  | zero => simp [projectionChainStep, projectionChainIncrement]
  | succ n ih =>
      have hs : projectionChainStep P (fun i => (i : ℝ) * δ) (n + 1 + 1) =
          projectionChainStep P (fun i => (i : ℝ) * δ) (n + 1) +
            (((n + 1 : ℕ) : ℝ) * δ) • projectionChainIncrement P (n + 1) := by
        simp only [projectionChainStep, Finset.sum_range_succ]
      rw [hs, ih, Finset.sum_range_succ]
      simp only [projectionChainIncrement, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_smul, smul_sub, smul_add]
      abel

/-- The same step is a positive-weight sum of complementary cuts when
the final projection is the specified unit element. -/
theorem projectionChainStep_affine_zero_eq_sum_complements
    (P : ℕ → A) (e : A) (δ : ℝ) (n : ℕ) (hend : P (n + 1) = e) :
    projectionChainStep P (fun i => (i : ℝ) * δ) (n + 1) =
      δ • ∑ j ∈ Finset.range n, (e - P (j + 1)) := by
  rw [projectionChainStep_affine_zero, hend, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_comm δ (n : ℝ)]

end NonUnital

section Unital

variable [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- A kernel projection at the zero endpoint is allowed: the endpoint
must annihilate the actual source, not itself be zero. -/
theorem projectionChainStep_le_source_of_initial_mul_eq_zero
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (hcomm : ∀ i, Commute (P i) a) (t : ℕ → ℝ) (n : ℕ)
    (hzero : P 0 * a = 0) (hone : P n = 1)
    (hlow : ∀ i, t i • (1 - P i) ≤ (1 - P i) * a) :
    projectionChainStep P t n ≤ a := by
  have hsum : (∑ i ∈ Finset.range n, projectionChainIncrement P i * a) = a := by
    rw [← Finset.sum_mul, sum_range_projectionChainIncrement, hone, sub_mul, one_mul,
      hzero, sub_zero]
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ =>
    smul_projectionChainIncrement_le_mul P hP hmono a hcomm t hlow i

/-- The corresponding upper estimate retains the same actual initial
kernel projection and loses at most one scalar mesh. -/
theorem source_le_projectionChainStep_add_mesh_of_initial_mul_eq_zero
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (a : A) (hcomm : ∀ i, Commute (P i) a) (t : ℕ → ℝ) (n : ℕ)
    (hzero : P 0 * a = 0) (hone : P n = 1)
    (hupp : ∀ i, P i * a ≤ t i • P i)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ i < n, t (i + 1) - t i ≤ ε) :
    a ≤ projectionChainStep P t n + ε • (1 : A) := by
  have hsum : (∑ i ∈ Finset.range n, projectionChainIncrement P i * a) = a := by
    rw [← Finset.sum_mul, sum_range_projectionChainIncrement, hone, sub_mul, one_mul,
      hzero, sub_zero]
  have hupper : a ≤ projectionChainStep P (fun i => t (i + 1)) n := by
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
      _ = ε • (P n - P 0) := by rw [← Finset.smul_sum, sum_range_projectionChainIncrement]
      _ ≤ ε • (1 : A) := by
        rw [hone]
        exact smul_le_smul_of_nonneg_left (sub_le_self _ (hP 0).nonneg) hε
  exact hupper.trans (by simpa only [add_comm] using (sub_le_iff_le_add).mp hgap)

end Unital
end CStarAlgebra
