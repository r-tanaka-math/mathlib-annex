/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.DyadicChain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A norm limit from one actual monotone projection chain

Dyadic partitions use literal refinements of the same projection-valued
map. Their adjacent norm errors form a geometric series. Completeness
therefore constructs a specified actual self-adjoint element; no spectral
representation or closed-spectral multiplier conclusion is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace CStarAlgebra

/-- An affine dyadic grid with fixed left endpoint and interval length. -/
def projectionDyadicGrid (l w : ℝ) (n i : ℕ) : ℝ := l + (i : ℝ) * (w / (2 : ℝ) ^ n)

theorem monotone_projectionDyadicGrid (l w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    Monotone (projectionDyadicGrid l w n) := by
  intro i j hij
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) l

@[simp]
theorem projectionDyadicGrid_zero (l w : ℝ) (n : ℕ) :
    projectionDyadicGrid l w n 0 = l := by simp [projectionDyadicGrid]

@[simp]
theorem projectionDyadicGrid_last (l w : ℝ) (n : ℕ) :
    projectionDyadicGrid l w n (2 ^ n) = l + w := by
  simp only [projectionDyadicGrid, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  field_simp
  <;> ring

/-- Every coarse grid point is the same even point of the next grid. -/
@[simp]
theorem projectionDyadicGrid_succ_double (l w : ℝ) (n i : ℕ) :
    projectionDyadicGrid l w (n + 1) (2 * i) = projectionDyadicGrid l w n i := by
  simp only [projectionDyadicGrid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 1
  field_simp
  <;> ring

theorem projectionDyadicGrid_succ_sub (l w : ℝ) (n i : ℕ) :
    projectionDyadicGrid l w n (i + 1) - projectionDyadicGrid l w n i = w / (2 : ℝ) ^ n := by
  simp only [projectionDyadicGrid, Nat.cast_add, Nat.cast_one]
  ring

theorem tendsto_projectionDyadicMesh_zero (w : ℝ) :
    Tendsto (fun n : ℕ => w / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hp.const_mul w

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual lower-endpoint step sum on the specified dyadic grid. -/
def projectionDyadicStep (Q : ℝ → A) (l w : ℝ) (n : ℕ) : A :=
  projectionChainStep (fun i => Q (projectionDyadicGrid l w n i))
    (projectionDyadicGrid l w n) (2 ^ n)

theorem isSelfAdjoint_projectionDyadicStep
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) (n : ℕ) : IsSelfAdjoint (projectionDyadicStep Q l w n) :=
  isSelfAdjoint_projectionChainStep _ (fun i => hQ _)
    (hmono.comp (monotone_projectionDyadicGrid l w hw n)) _ _

/-- The two finite partitions use the same actual even cuts, and the
norm error is controlled by one fine interval. -/
theorem norm_projectionDyadicStep_succ_sub_le
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    ‖projectionDyadicStep Q l w (n + 1) - projectionDyadicStep Q l w n‖ ≤
      w / (2 : ℝ) ^ (n + 1) := by
  have h := norm_projectionChainStep_double_sub_le
    (fun i => Q (projectionDyadicGrid l w (n + 1) i))
    (fun i => hQ _) (hmono.comp (monotone_projectionDyadicGrid l w hw (n + 1)))
    (projectionDyadicGrid l w (n + 1)) (2 ^ n)
    (ε := w / (2 : ℝ) ^ (n + 1)) (by positivity)
    (fun i hi => by
      rw [projectionDyadicGrid_succ_sub]
      exact (abs_of_nonneg (by positivity)).le)
  simpa only [projectionDyadicStep, Function.comp_def, projectionDyadicGrid_succ_double,
    pow_succ'] using h

theorem cauchySeq_projectionDyadicStep
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) : CauchySeq (projectionDyadicStep Q l w) := by
  apply cauchySeq_of_le_geometric_two (C := w)
  intro n
  calc
    dist (projectionDyadicStep Q l w n) (projectionDyadicStep Q l w (n + 1)) =
        ‖projectionDyadicStep Q l w (n + 1) - projectionDyadicStep Q l w n‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    _ ≤ w / (2 : ℝ) ^ (n + 1) := norm_projectionDyadicStep_succ_sub_le Q hQ hmono l w hw n
    _ = w / 2 / (2 : ℝ) ^ n := by
      rw [pow_succ]
      field_simp
      <;> ring

/-- The actual norm limit provided by completeness for these specified
finite sums. The definition contains no unproved conclusion field. -/
def projectionDyadicIntegral
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) : A :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (cauchySeq_projectionDyadicStep Q hQ hmono l w hw))

theorem tendsto_projectionDyadicStep_integral
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) :
    Tendsto (projectionDyadicStep Q l w) atTop (𝓝 (projectionDyadicIntegral Q hQ hmono l w hw)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (cauchySeq_projectionDyadicStep Q hQ hmono l w hw))

theorem isSelfAdjoint_projectionDyadicIntegral
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) :
    IsSelfAdjoint (projectionDyadicIntegral Q hQ hmono l w hw) := by
  have ht := tendsto_projectionDyadicStep_integral Q hQ hmono l w hw
  change star (projectionDyadicIntegral Q hQ hmono l w hw) = _
  exact tendsto_nhds_unique
    (ht.star.congr' (Filter.Eventually.of_forall fun n =>
      (isSelfAdjoint_projectionDyadicStep Q hQ hmono l w hw n).star_eq)) ht

/-- All pairs in one linearly ordered monotone projection chain commute. -/
theorem commute_of_monotone_projection
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q) (s t : ℝ) :
    Commute (Q s) (Q t) := by
  rcases le_total s t with hst | hts
  · exact (hQ s).commute_of_le (hQ t) (hmono hst)
  · exact ((hQ t).commute_of_le (hQ s) (hmono hts)).symm

theorem commute_projectionDyadicStep
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w s : ℝ) (n : ℕ) : Commute (Q s) (projectionDyadicStep Q l w n) := by
  change Q s * (∑ i ∈ Finset.range (2 ^ n), projectionDyadicGrid l w n i •
    (Q (projectionDyadicGrid l w n (i + 1)) - Q (projectionDyadicGrid l w n i))) =
    (∑ i ∈ Finset.range (2 ^ n), projectionDyadicGrid l w n i •
      (Q (projectionDyadicGrid l w n (i + 1)) - Q (projectionDyadicGrid l w n i))) * Q s
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    (commute_of_monotone_projection Q hQ hmono s _).eq,
    (commute_of_monotone_projection Q hQ hmono s _).eq]

/-- Commutation with each original cut survives the norm limit inside
the same full algebra. -/
theorem commute_projectionDyadicIntegral
    (Q : ℝ → A) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
    (l w : ℝ) (hw : 0 ≤ w) (s : ℝ) :
    Commute (Q s) (projectionDyadicIntegral Q hQ hmono l w hw) := by
  have ht := tendsto_projectionDyadicStep_integral Q hQ hmono l w hw
  have hl := (tendsto_const_nhds (x := Q s)).mul ht
  have hr := ht.mul (tendsto_const_nhds (x := Q s))
  have he : (fun n => Q s * projectionDyadicStep Q l w n) =
      (fun n => projectionDyadicStep Q l w n * Q s) :=
    funext fun n => (commute_projectionDyadicStep Q hQ hmono l w s n).eq
  rw [he] at hl
  exact tendsto_nhds_unique hl hr

end CStarAlgebra
