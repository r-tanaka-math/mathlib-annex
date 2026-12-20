/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Projection.OrthogonalSum
import Mathlib.Tactic.Abel

/-!
# Actual increments and step sums of a monotone projection chain

All products and finite sums remain in the original C-star algebra.
Ordered projections, rather than injectivity of any quotient map, supply
the orthogonality of disjoint increments. Block refinements are literal
telescoping identities. No finite-spectrum hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace IsStarProjection

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Differences of two separated intervals in a single projection chain
are orthogonal. This is not a statement about arbitrary closed lifts. -/
theorem sub_mul_sub_eq_zero_of_le
    {p q r s : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hs : IsStarProjection s)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) :
    (q - p) * (s - r) = 0 := by
  have hqs : q * s = q := (hq.le_iff_mul_eq_left hs).mp (hqr.trans hrs)
  have hqr' : q * r = q := (hq.le_iff_mul_eq_left hr).mp hqr
  have hps : p * s = p := (hp.le_iff_mul_eq_left hs).mp (hpq.trans (hqr.trans hrs))
  have hpr : p * r = p := (hp.le_iff_mul_eq_left hr).mp (hpq.trans hqr)
  rw [sub_mul, mul_sub, mul_sub, hqs, hqr', hps, hpr, sub_self, sub_self, sub_self]

end IsStarProjection

namespace CStarAlgebra

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual interval difference in a natural-number-indexed chain. -/
def projectionChainIncrement (P : ℕ → A) (i : ℕ) : A := P (i + 1) - P i

theorem isStarProjection_projectionChainIncrement
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (i : ℕ) : IsStarProjection (projectionChainIncrement P i) :=
  ((hP i).le_iff_sub (hP (i + 1))).mp (hmono (Nat.le_succ i))

theorem projectionChainIncrement_mul_eq_zero_of_lt
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    {i j : ℕ} (hij : i < j) :
    projectionChainIncrement P i * projectionChainIncrement P j = 0 :=
  IsStarProjection.sub_mul_sub_eq_zero_of_le (hP i) (hP (i + 1))
    (hP j) (hP (j + 1)) (hmono (Nat.le_succ i))
    (hmono (Nat.succ_le_of_lt hij)) (hmono (Nat.le_succ j))

/-- The actual increments are mutually orthogonal, in either order. -/
theorem projectionChainIncrement_mul_eq_zero_of_ne
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    {i j : ℕ} (hij : i ≠ j) :
    projectionChainIncrement P i * projectionChainIncrement P j = 0 := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact projectionChainIncrement_mul_eq_zero_of_lt P hP hmono hij
  · have h := projectionChainIncrement_mul_eq_zero_of_lt P hP hmono hji
    simpa only [star_mul, star_zero,
      (isStarProjection_projectionChainIncrement P hP hmono i).isSelfAdjoint.star_eq,
      (isStarProjection_projectionChainIncrement P hP hmono j).isSelfAdjoint.star_eq]
      using congrArg star h

/-- A finite run of actual increments telescopes, with no projection or
monotonicity assumption needed for the additive identity. -/
theorem sum_range_projectionChainIncrement_from (P : ℕ → A) (a n : ℕ) :
    (∑ i ∈ Finset.range n, projectionChainIncrement P (a + i)) = P (a + n) - P a := by
  induction n with
  | zero => simp only [Finset.sum_range_zero, Nat.add_zero, sub_self]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [projectionChainIncrement]
      rw [Nat.add_succ]
      abel

theorem sum_range_projectionChainIncrement (P : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, projectionChainIncrement P i) = P n - P 0 := by
  simpa only [Nat.zero_add] using sum_range_projectionChainIncrement_from P 0 n

/-- Sampling a chain along a monotone integer map refines one coarse
increment into its actual consecutive finer increments. -/
theorem projectionChainIncrement_comp
    (P : ℕ → A) (k : ℕ → ℕ) (hk : Monotone k) (i : ℕ) :
    projectionChainIncrement (P ∘ k) i =
      ∑ j ∈ Finset.range (k (i + 1) - k i), projectionChainIncrement P (k i + j) := by
  rw [sum_range_projectionChainIncrement_from]
  dsimp only [projectionChainIncrement, Function.comp_apply]
  rw [Nat.add_sub_of_le (hk (Nat.le_succ i))]

/-- A literal weighted finite step sum in the same algebra. -/
def projectionChainStep (P : ℕ → A) (r : ℕ → ℝ) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, r i • projectionChainIncrement P i

theorem isSelfAdjoint_projectionChainStep
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (r : ℕ → ℝ) (n : ℕ) : IsSelfAdjoint (projectionChainStep P r n) :=
  isSelfAdjoint_sum_real_smul (Finset.range n) (projectionChainIncrement P) r
    fun i _ => (isStarProjection_projectionChainIncrement P hP hmono i).isSelfAdjoint

theorem norm_projectionChainStep_le
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (r : ℕ → ℝ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i < n, |r i| ≤ C) : ‖projectionChainStep P r n‖ ≤ C := by
  apply norm_sum_real_smul_projections_le (Finset.range n)
    (projectionChainIncrement P) r
  · intro i _
    exact isStarProjection_projectionChainIncrement P hP hmono i
  · intro i _ j _ hij
    exact projectionChainIncrement_mul_eq_zero_of_ne P hP hmono hij
  · exact hC
  · intro i hi
    exact hr i (Finset.mem_range.mp hi)

theorem norm_projectionChainStep_sub_le
    (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i)) (hmono : Monotone P)
    (r t : ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hrt : ∀ i < n, |r i - t i| ≤ ε) :
    ‖projectionChainStep P r n - projectionChainStep P t n‖ ≤ ε := by
  apply norm_sum_real_smul_projections_sub_le (Finset.range n)
    (projectionChainIncrement P) r t
  · intro i _
    exact isStarProjection_projectionChainIncrement P hP hmono i
  · intro i _ j _ hij
    exact projectionChainIncrement_mul_eq_zero_of_ne P hP hmono hij
  · exact hε
  · intro i hi
    exact hrt i (Finset.mem_range.mp hi)

/-- Actual block refinement of the step sum. Coefficients are kept on
the coarse block; no new spectral representative is selected. -/
theorem projectionChainStep_comp
    (P : ℕ → A) (k : ℕ → ℕ) (hk : Monotone k)
    (r : ℕ → ℝ) (n : ℕ) :
    projectionChainStep (P ∘ k) r n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (k (i + 1) - k i),
        r i • projectionChainIncrement P (k i + j) := by
  unfold projectionChainStep
  apply Finset.sum_congr rfl
  intro i hi
  rw [projectionChainIncrement_comp P k hk i, Finset.smul_sum]

end CStarAlgebra
