/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.SpectralIntegral
import Mathlib.Tactic.Linarith

/-!
# Compression bounds for the same actual spectral-chain limit

The given monotone projection chain need not be right continuous. Its
fixed dyadic integral nevertheless satisfies the actual upper compression
bound at every cut and the complementary lower compression bound at that
same endpoint. These statements stop before identifying the endpoint
spectral projection of the limit.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace CStarAlgebra

universe u
variable {A : Type u} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

private theorem commute_cut_projectionChainIncrement
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (t : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    Commute (Q s) (projectionChainIncrement (Q ∘ t) i) := by
  change Q s * (Q (t (i + 1)) - Q (t i)) = (Q (t (i + 1)) - Q (t i)) * Q s
  rw [mul_sub, sub_mul, (commute_of_monotone_projection Q hQ hmono s _).eq,
    (commute_of_monotone_projection Q hQ hmono s _).eq]

/-- A lower-endpoint step sum already satisfies the upper compression
bound at any cut of the same actual projection chain. -/
theorem cut_mul_projectionChainStep_le
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (hzero : Q (t 0) = 0) (hone : Q (t n) = 1) (s : ℝ) :
    Q s * projectionChainStep (Q ∘ t) t n ≤ s • Q s := by
  have hsum : (∑ i ∈ Finset.range n, Q s * projectionChainIncrement (Q ∘ t) i) = Q s := by
    rw [← Finset.mul_sum, sum_range_projectionChainIncrement]
    simp only [Function.comp_apply, hone, hzero, sub_zero, mul_one]
  unfold projectionChainStep
  rw [Finset.mul_sum]
  simp only [mul_smul_comm]
  calc
    (∑ i ∈ Finset.range n, t i • (Q s * projectionChainIncrement (Q ∘ t) i)) ≤
        ∑ i ∈ Finset.range n, s • (Q s * projectionChainIncrement (Q ∘ t) i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hts : t i ≤ s
      · exact smul_le_smul_of_nonneg_right hts
          ((hQ s).mul (isStarProjection_projectionChainIncrement (Q ∘ t)
            (fun j => hQ _) (hmono.comp ht) i)
            (commute_cut_projectionChainIncrement Q hQ hmono t s i)).nonneg
      · have hs : s ≤ t i := (lt_of_not_ge hts).le
        have hlo : Q s * Q (t i) = Q s :=
          ((hQ s).le_iff_mul_eq_left (hQ (t i))).mp (hmono hs)
        have hhi : Q s * Q (t (i + 1)) = Q s :=
          ((hQ s).le_iff_mul_eq_left (hQ (t (i + 1)))).mp
            (hmono (hs.trans (ht (Nat.le_succ i))))
        have he : Q s * projectionChainIncrement (Q ∘ t) i = 0 := by
          change Q s * (Q (t (i + 1)) - Q (t i)) = 0
          rw [mul_sub, hhi, hlo, sub_self]
        rw [he, smul_zero, smul_zero]
    _ = s • Q s := by rw [← Finset.smul_sum, hsum]

/-- The complementary lower estimate loses at most one interval mesh
at the finite stage. The same cut is used throughout. -/
theorem smul_one_sub_cut_le_mul_projectionChainStep
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (hzero : Q (t 0) = 0) (hone : Q (t n) = 1)
    {ε : ℝ} (hmesh : ∀ i < n, t (i + 1) - t i ≤ ε) (s : ℝ) :
    (s - ε) • (1 - Q s) ≤ (1 - Q s) * projectionChainStep (Q ∘ t) t n := by
  have hsum : (∑ i ∈ Finset.range n, (1 - Q s) * projectionChainIncrement (Q ∘ t) i) =
      1 - Q s := by
    rw [← Finset.mul_sum, sum_range_projectionChainIncrement]
    simp only [Function.comp_apply, hone, hzero, sub_zero, mul_one]
  calc
    (s - ε) • (1 - Q s) =
        ∑ i ∈ Finset.range n, (s - ε) • ((1 - Q s) * projectionChainIncrement (Q ∘ t) i) := by
      rw [← Finset.smul_sum, hsum]
    _ ≤ ∑ i ∈ Finset.range n, t i • ((1 - Q s) * projectionChainIncrement (Q ∘ t) i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hus : t (i + 1) ≤ s
      · have hlo : Q s * Q (t i) = Q (t i) :=
          ((hQ (t i)).le_iff_mul_eq_right (hQ s)).mp
            (hmono ((ht (Nat.le_succ i)).trans hus))
        have hhi : Q s * Q (t (i + 1)) = Q (t (i + 1)) :=
          ((hQ (t (i + 1))).le_iff_mul_eq_right (hQ s)).mp (hmono hus)
        have he : (1 - Q s) * projectionChainIncrement (Q ∘ t) i = 0 := by
          change (1 - Q s) * (Q (t (i + 1)) - Q (t i)) = 0
          rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, hhi, hlo,
            sub_self, sub_self, sub_self]
        rw [he, smul_zero, smul_zero]
      · have hs : s - ε ≤ t i := by
          have hm := hmesh i (Finset.mem_range.mp hi)
          have hu := lt_of_not_ge hus
          linarith
        have hc : Commute (1 - Q s) (projectionChainIncrement (Q ∘ t) i) := by
          change (1 - Q s) * projectionChainIncrement (Q ∘ t) i =
            projectionChainIncrement (Q ∘ t) i * (1 - Q s)
          rw [sub_mul, mul_sub, one_mul, mul_one,
            (commute_cut_projectionChainIncrement Q hQ hmono t s i).eq]
        exact smul_le_smul_of_nonneg_right hs
          ((hQ s).one_sub.mul (isStarProjection_projectionChainIncrement (Q ∘ t)
            (fun j => hQ _) (hmono.comp ht) i) hc).nonneg
    _ = (1 - Q s) * projectionChainStep (Q ∘ t) t n := by
      rw [projectionChainStep, Finset.mul_sum]
      simp only [mul_smul_comm]

/-- The same actual integral has upper compression at the original
cut. Right continuity of the projection chain is not assumed. -/
theorem cut_mul_projectionDyadicIntegral_le
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) (hleft : Q l = 0) (hright : Q (l + w) = 1) (s : ℝ) :
    Q s * projectionDyadicIntegral Q hQ hmono l w hw ≤ s • Q s := by
  have ht := tendsto_projectionDyadicStep_integral Q hQ hmono l w hw
  apply le_of_tendsto ((tendsto_const_nhds (x := Q s)).mul ht)
  apply Filter.Eventually.of_forall
  intro n
  apply cut_mul_projectionChainStep_le Q hQ hmono (projectionDyadicGrid l w n)
    (monotone_projectionDyadicGrid l w hw n) (2 ^ n)
  · simpa only [projectionDyadicGrid_zero] using hleft
  · simpa only [projectionDyadicGrid_last] using hright

/-- The finite mesh loss tends to zero, giving the complementary lower
compression for that same integral and endpoint. -/
theorem smul_one_sub_cut_le_mul_projectionDyadicIntegral
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) (hleft : Q l = 0) (hright : Q (l + w) = 1) (s : ℝ) :
    s • (1 - Q s) ≤ (1 - Q s) * projectionDyadicIntegral Q hQ hmono l w hw := by
  have ht := tendsto_projectionDyadicStep_integral Q hQ hmono l w hw
  have hm := tendsto_projectionDyadicMesh_zero w
  have hscalar : Tendsto (fun n : ℕ => (s - w / (2 : ℝ) ^ n) • (1 - Q s)) atTop
      (𝓝 (s • (1 - Q s))) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := s)).sub hm).smul (tendsto_const_nhds (x := 1 - Q s))
  have hdiff := ((tendsto_const_nhds (x := 1 - Q s)).mul ht).sub hscalar
  apply sub_nonneg.mp
  apply ge_of_tendsto hdiff
  apply Filter.Eventually.of_forall
  intro n
  apply sub_nonneg.mpr
  apply smul_one_sub_cut_le_mul_projectionChainStep Q hQ hmono (projectionDyadicGrid l w n)
    (monotone_projectionDyadicGrid l w hw n) (2 ^ n)
  · simpa only [projectionDyadicGrid_zero] using hleft
  · simpa only [projectionDyadicGrid_last] using hright
  · intro i hi
    exact (projectionDyadicGrid_succ_sub l w n i).le

end CStarAlgebra
