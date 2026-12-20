/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic
import Mathlib.Topology.Order.DenselyOrdered
import MathlibAnnex.Analysis.Normed.GeometricStructure.Orthogonality

/-!
# Complex Birkhoff--James orthogonality for finite sup norms

The scalar in BJ orthogonality ranges over all of `ℂ`. The convex hull is a
real convex hull in `ℂ`, and its coordinates are exactly the norm-attaining
coordinates of the first vector. The zero vector, including an empty index
type, is handled by the separate disjunct in the unrestricted theorem.

Necessity uses strict separation of the finite convex hull. A common positive
real perturbation works for every active coordinate by its strictly negative
first-order term, and for every inactive coordinate by continuity. No
uniqueness of an active coordinate or differentiability of the sup norm is
assumed.
-/

set_option autoImplicit false
noncomputable section

open scoped Topology ComplexConjugate BigOperators
open Set Filter

universe u

namespace NormedSpace

variable {ι : Type u} [Fintype ι]

/-- The active coefficient set, in the real vector space underlying `ℂ`. -/
def activeCoefficientSet (x y : ι → ℂ) : Set ℂ :=
  (fun i => star (x i) * y i) '' {i | ‖x i‖ = ‖x‖}

/-- The active coefficient set is finite, even when some active coefficients
coincide or vanish. -/
theorem activeCoefficientSet_finite (x y : ι → ℂ) :
    (activeCoefficientSet x y).Finite :=
  (Set.toFinite {i : ι | ‖x i‖ = ‖x‖}).image _

/-- Expansion with the complex scalar on the left, matching the separating
functional used below. -/
theorem norm_add_mul_sq (a b c : ℂ) :
    ‖a + c * b‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (c * (star a * b)).re + ‖c * b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private def realPartMul (c : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (c * z).re
  map_add' z w := by simp [mul_add]
  map_smul' t z := by
    simp [Complex.real_smul, mul_left_comm, mul_sub]

/-- A strictly negative first-order term gives a genuine decrease for all
sufficiently small positive real parameters. This includes `b = 0` only when
the displayed strict inequality is possible, so no division by `b` occurs. -/
private theorem eventually_norm_add_real_mul_lt (a b : ℂ)
    (h : (star a * b).re < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a + (t : ℂ) * b‖ < ‖a‖ := by
  have hc : ContinuousAt (fun t : ℝ =>
      2 * (star a * b).re + t * ‖b‖ ^ 2) 0 := by fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * (star a * b).re + t * ‖b‖ ^ 2 < 0 :=
    mem_nhdsWithin_of_mem_nhds
      (hc.eventually_lt continuousAt_const (by simpa using (by linarith :
        2 * (star a * b).re < 0)))
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
  have htpos : 0 < t := ht0
  have hmul := mul_neg_of_pos_of_neg htpos ht
  have hexp := norm_add_mul_sq a b (t : ℂ)
  have htnorm : ‖(t : ℂ)‖ = t := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
  rw [norm_mul, htnorm] at hexp
  have hre : ((t : ℂ) * (star a * b)).re = t * (star a * b).re := by simp
  rw [hre] at hexp
  have hsq : ‖a + (t : ℂ) * b‖ ^ 2 < ‖a‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (a + (t : ℂ) * b), norm_nonneg a]

/-- The weighted norm-square sufficiency argument. Repeated active
coordinates are allowed, and zero weights cause no difficulty. -/
theorem birkhoffJamesOrthogonal_of_active_convex_weights
    {κ : Type*} [Fintype κ] (x y : ι → ℂ) (k : κ → ι) (w : κ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (hk : ∀ a, ‖x (k a)‖ = ‖x‖)
    (hzero : ∑ a, w a • (star (x (k a)) * y (k a)) = 0) :
    BirkhoffJamesOrthogonal ℂ x y := by
  intro c
  have hcross : ∑ a, w a * (c * (star (x (k a)) * y (k a))).re = 0 := by
    have h := congrArg (realPartMul c) hzero
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul, realPartMul] using! h
  have hidentity : (∑ a, w a * ‖x (k a) + c * y (k a)‖ ^ 2) =
      ‖x‖ ^ 2 + ∑ a, w a * ‖c * y (k a)‖ ^ 2 := by
    calc
      (∑ a, w a * ‖x (k a) + c * y (k a)‖ ^ 2) =
          ∑ a, (w a * ‖x‖ ^ 2 +
            (2 * (w a * (c * (star (x (k a)) * y (k a))).re) +
              w a * ‖c * y (k a)‖ ^ 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [norm_add_mul_sq, hk a]
        ring
      _ = (∑ a, w a) * ‖x‖ ^ 2 +
          (2 * (∑ a, w a * (c * (star (x (k a)) * y (k a))).re) +
            ∑ a, w a * ‖c * y (k a)‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ‖x‖ ^ 2 + ∑ a, w a * ‖c * y (k a)‖ ^ 2 := by rw [hsum, hcross]; ring
  have hupper : (∑ a, w a * ‖x (k a) + c * y (k a)‖ ^ 2) ≤ ‖x + c • y‖ ^ 2 := by
    calc
      (∑ a, w a * ‖x (k a) + c * y (k a)‖ ^ 2) ≤
          ∑ a, w a * ‖x + c • y‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hw a)
        have hle : ‖x (k a) + c * y (k a)‖ ≤ ‖x + c • y‖ := norm_le_pi_norm (x + c • y) (k a)
        nlinarith [norm_nonneg (x (k a) + c * y (k a)), norm_nonneg (x + c • y)]
      _ = ‖x + c • y‖ ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hnonneg : 0 ≤ ∑ a, w a * ‖c * y (k a)‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (sq_nonneg _))
  nlinarith [norm_nonneg x, norm_nonneg (x + c • y)]

/-- Convex-hull sufficiency via an actual finite convex combination and the
weighted norm-square inequality. -/
theorem birkhoffJamesOrthogonal_of_zero_mem_active_convexHull
    (x y : ι → ℂ)
    (h : (0 : ℂ) ∈ convexHull ℝ (activeCoefficientSet x y)) :
    BirkhoffJamesOrthogonal ℂ x y := by
  classical
  obtain ⟨κ, hκ, w, z, hw, hsum, hz, hzero⟩ := mem_convexHull_iff_exists_fintype.mp h
  letI : Fintype κ := hκ
  have hz' : ∀ a, ∃ k : ι, ‖x k‖ = ‖x‖ ∧ star (x k) * y k = z a := hz
  choose k hk hkz using hz'
  apply birkhoffJamesOrthogonal_of_active_convex_weights x y k w hw hsum hk
  simpa only [hkz] using hzero

/-- Separation and a simultaneous active/inactive perturbation establish the
necessity of the real convex-hull criterion. -/
theorem zero_mem_active_convexHull_of_birkhoffJamesOrthogonal
    (x y : ι → ℂ) (hx : x ≠ 0)
    (h : BirkhoffJamesOrthogonal ℂ x y) :
    (0 : ℂ) ∈ convexHull ℝ (activeCoefficientSet x y) := by
  by_contra hzero
  obtain ⟨f, r, hf, hr⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ (activeCoefficientSet x y))
      ((activeCoefficientSet_finite x y).isClosed_convexHull ℝ) hzero
  have hr0 : r < 0 := by simpa using hr
  let c : ℂ := f 1
  have hf_mul (z : ℂ) : f z = c * z := by
    calc
      f z = f (z • (1 : ℂ)) := by simp
      _ = z • f 1 := f.map_smul z 1
      _ = c * z := by simp [c, smul_eq_mul, mul_comm]
  have hactive (i : ι) (hi : ‖x i‖ = ‖x‖) :
      (star (x i) * (c * y i)).re < 0 := by
    have hi' := hf (star (x i) * y i)
      (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    rw [hf_mul] at hi'
    simpa only [mul_assoc, mul_left_comm, mul_comm] using! hi'.trans hr0
  have heach (i : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖x i + (t : ℂ) * (c * y i)‖ < ‖x‖ := by
    by_cases hi : ‖x i‖ = ‖x‖
    · simpa only [hi] using
        eventually_norm_add_real_mul_lt (x i) (c * y i) (hactive i hi)
    · have hi' : ‖x i‖ < ‖x‖ := lt_of_le_of_ne (norm_le_pi_norm x i) hi
      have hc : ContinuousAt
          (fun t : ℝ => ‖x i + (t : ℂ) * (c * y i)‖) 0 := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds
        (hc.eventually_lt continuousAt_const (by simpa using hi'))
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 heach).exists
  have hsmall : ‖x + ((t : ℂ) * c) • y‖ < ‖x‖ := by
    apply (pi_norm_lt_iff (norm_pos_iff.mpr hx)).2
    intro i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using ht i
  exact (not_lt_of_ge (h ((t : ℂ) * c))) hsmall

/-- The nonzero finite sup-norm complex BJ criterion. -/
theorem birkhoffJamesOrthogonal_pi_iff_zero_mem_convexHull
    (x y : ι → ℂ) (hx : x ≠ 0) :
    BirkhoffJamesOrthogonal ℂ x y ↔
      (0 : ℂ) ∈ convexHull ℝ (activeCoefficientSet x y) :=
  ⟨zero_mem_active_convexHull_of_birkhoffJamesOrthogonal x y hx,
    birkhoffJamesOrthogonal_of_zero_mem_active_convexHull x y⟩

/-- The unrestricted formulation treats the zero vector separately. In
particular it remains valid for an empty finite index type. -/
theorem birkhoffJamesOrthogonal_pi_iff
    (x y : ι → ℂ) :
    BirkhoffJamesOrthogonal ℂ x y ↔ x = 0 ∨
      (0 : ℂ) ∈ convexHull ℝ (activeCoefficientSet x y) := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [hx, false_or] using
      birkhoffJamesOrthogonal_pi_iff_zero_mem_convexHull x y hx

/-- A unique active coordinate forces the corresponding product to vanish.
No condition is imposed on the inactive coordinates of `y`. -/
theorem birkhoffJamesOrthogonal_pi_single_active_iff
    (x y : ι → ℂ) (hx : x ≠ 0) (i : ι)
    (hactive : ∀ j, ‖x j‖ = ‖x‖ ↔ j = i) :
    BirkhoffJamesOrthogonal ℂ x y ↔ star (x i) * y i = 0 := by
  have hs : activeCoefficientSet x y = {star (x i) * y i} := by
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa only [(hactive j).1 hj] using
        Set.mem_singleton (star (x i) * y i)
    · intro hz
      exact ⟨i, (hactive i).2 rfl, (Set.mem_singleton_iff.1 hz).symm⟩
  rw [birkhoffJamesOrthogonal_pi_iff_zero_mem_convexHull x y hx,
    hs, convexHull_singleton, Set.mem_singleton_iff, eq_comm]

/-- With exactly two active coordinates the criterion is precisely the real
segment condition. The statement allows their coefficient values to coincide. -/
theorem birkhoffJamesOrthogonal_pi_two_active_iff
    (x y : ι → ℂ) (hx : x ≠ 0) (i j : ι)
    (hactive : ∀ k, ‖x k‖ = ‖x‖ ↔ k = i ∨ k = j) :
    BirkhoffJamesOrthogonal ℂ x y ↔
      (0 : ℂ) ∈ segment ℝ (star (x i) * y i) (star (x j) * y j) := by
  have hs : activeCoefficientSet x y = {star (x i) * y i, star (x j) * y j} := by
    ext z
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases (hactive k).1 hk with rfl | rfl <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨i, (hactive i).2 (Or.inl rfl), rfl⟩
      · exact ⟨j, (hactive j).2 (Or.inr rfl), rfl⟩
  rw [birkhoffJamesOrthogonal_pi_iff_zero_mem_convexHull x y hx, hs, convexHull_pair]

/-- A pair of opposite active coefficients suffices for complex BJ. Other
active coordinates and all inactive coordinates are unrestricted. -/
theorem birkhoffJamesOrthogonal_of_opposite_active_coefficients
    (x y : ι → ℂ) (i j : ι)
    (hi : ‖x i‖ = ‖x‖) (hj : ‖x j‖ = ‖x‖)
    (hopp : star (x j) * y j = -(star (x i) * y i)) :
    BirkhoffJamesOrthogonal ℂ x y := by
  apply birkhoffJamesOrthogonal_of_zero_mem_active_convexHull
  have h₁ := subset_convexHull ℝ (activeCoefficientSet x y)
    (show star (x i) * y i ∈ activeCoefficientSet x y from ⟨i, hi, rfl⟩)
  have h₂ := subset_convexHull ℝ (activeCoefficientSet x y)
    (show star (x j) * y j ∈ activeCoefficientSet x y from ⟨j, hj, rfl⟩)
  have hc := (convex_convexHull ℝ (activeCoefficientSet x y)) h₁ h₂
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simpa only [hopp, smul_neg, add_neg_cancel] using hc

/-- Norm of a vector supported in two specified positions. -/
theorem pi_norm_eq_max_of_eq_zero_off (x : ι → ℂ) (i j : ι)
    (hoff : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    ‖x‖ = max ‖x i‖ ‖x j‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
    intro k
    by_cases hi : k = i
    · simpa [hi] using le_max_left ‖x i‖ ‖x j‖
    by_cases hj : k = j
    · simpa [hj] using le_max_right ‖x i‖ ‖x j‖
    rw [hoff k hi hj, norm_zero]
    exact le_max_of_le_left (norm_nonneg _)
  · exact max_le (norm_le_pi_norm x i) (norm_le_pi_norm x j)

/-- If both tested coordinates of `y` are nonzero, BJ for a vector supported
in two nonzero positions forces a norm tie and the real segment condition.
This is the phase-lock input used in the mixed-adjoint obstruction. -/
theorem birkhoffJamesOrthogonal_two_support_forces
    (x y : ι → ℂ) (i j : ι) (hij : i ≠ j)
    (hxi : x i ≠ 0) (hxj : x j ≠ 0) (hyi : y i ≠ 0) (hyj : y j ≠ 0)
    (hoff : ∀ k, k ≠ i → k ≠ j → x k = 0)
    (hBJ : BirkhoffJamesOrthogonal ℂ x y) :
    ‖x i‖ = ‖x j‖ ∧
      (0 : ℂ) ∈ segment ℝ (star (x i) * y i) (star (x j) * y j) := by
  have hx : x ≠ 0 := by intro h; exact hxi (congrFun h i)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm := pi_norm_eq_max_of_eq_zero_off x i j hoff
  have heq : ‖x i‖ = ‖x j‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hactive : ∀ k, ‖x k‖ = ‖x‖ ↔ k = j := by
        intro k
        constructor
        · intro hk
          by_contra hkj
          by_cases hki : k = i
          · subst k
            rw [hnorm, max_eq_right hlt.le] at hk
            exact hlt.ne hk
          · rw [hoff k hki hkj, norm_zero] at hk
            exact (ne_of_gt hr) hk.symm
        · rintro rfl
          rw [hnorm, max_eq_right hlt.le]
      have hz := (birkhoffJamesOrthogonal_pi_single_active_iff x y hx j hactive).1 hBJ
      exact (mul_ne_zero (star_ne_zero.mpr hxj) hyj) hz
    · have hactive : ∀ k, ‖x k‖ = ‖x‖ ↔ k = i := by
        intro k
        constructor
        · intro hk
          by_contra hki
          by_cases hkj : k = j
          · subst k
            rw [hnorm, max_eq_left hgt.le] at hk
            exact hgt.ne hk
          · rw [hoff k hki hkj, norm_zero] at hk
            exact (ne_of_gt hr) hk.symm
        · rintro rfl
          rw [hnorm, max_eq_left hgt.le]
      have hz := (birkhoffJamesOrthogonal_pi_single_active_iff x y hx i hactive).1 hBJ
      exact (mul_ne_zero (star_ne_zero.mpr hxi) hyi) hz
  refine ⟨heq, (birkhoffJamesOrthogonal_pi_two_active_iff x y hx i j ?_).1 hBJ⟩
  intro k
  constructor
  · intro hk
    by_cases hki : k = i
    · exact Or.inl hki
    by_cases hkj : k = j
    · exact Or.inr hkj
    rw [hoff k hki hkj, norm_zero] at hk
    exact False.elim ((ne_of_gt hr) hk.symm)
  · rintro (rfl | rfl) <;> simp [hnorm, heq]

end NormedSpace
