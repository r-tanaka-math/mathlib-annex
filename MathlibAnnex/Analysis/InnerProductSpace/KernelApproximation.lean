/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.VonNeumannAlgebra.MonotoneConvergence
import MathlibAnnex.Analysis.VonNeumannAlgebra.OperatorTopology
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous functional-calculus approximations to the kernel projection

The explicit scalar functions are `kₙ(t) = (1 + (n+1)² t²)⁻¹`.
Their continuous functional calculus is uniformly contractive, fixes
the actual kernel, and has product with the original operator tending
to zero in operator norm. Monotone convergence of `1-kₙ(T)` identifies
the strong limit with the same orthogonal projection onto `T.ker`.

This proves the required kernel limit without a Borel functional calculus,
a separability hypothesis, a basis, or a spectral-measure field supplied
as an extra assumption. The Hilbert space can be zero.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology

namespace ContinuousLinearMap

/-- Fixed continuous real functions used to approximate an actual kernel. -/
def kernelApproximationFunction (n : ℕ) (t : ℝ) : ℝ :=
  (1 + ((n : ℝ) + 1) ^ 2 * t ^ 2)⁻¹

theorem kernelApproximationFunction_denominator_pos (n : ℕ) (t : ℝ) :
    0 < 1 + ((n : ℝ) + 1) ^ 2 * t ^ 2 := by positivity

theorem continuous_kernelApproximationFunction (n : ℕ) :
    Continuous (kernelApproximationFunction n) := by
  apply Continuous.inv₀
  · fun_prop
  · intro t
    exact ne_of_gt (kernelApproximationFunction_denominator_pos n t)

theorem kernelApproximationFunction_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ kernelApproximationFunction n t :=
  inv_nonneg.mpr (kernelApproximationFunction_denominator_pos n t).le

theorem kernelApproximationFunction_le_one (n : ℕ) (t : ℝ) :
    kernelApproximationFunction n t ≤ 1 := by
  have h := (inv_le_inv₀ (kernelApproximationFunction_denominator_pos n t)
    (show (0 : ℝ) < 1 by norm_num)).mpr
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ((n : ℝ) + 1)) (sq_nonneg t)))
  simpa only [inv_one] using! h

theorem norm_kernelApproximationFunction_le_one (n : ℕ) (t : ℝ) :
    ‖kernelApproximationFunction n t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernelApproximationFunction_nonneg n t)]
  exact kernelApproximationFunction_le_one n t

/-- The scalar approximants decrease in their actual natural-number index. -/
theorem kernelApproximationFunction_antitone (t : ℝ) :
    Antitone (fun n : ℕ => kernelApproximationFunction n t) := by
  intro n m hnm
  apply (inv_le_inv₀ (kernelApproximationFunction_denominator_pos m t)
    (kernelApproximationFunction_denominator_pos n t)).mpr
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 :=
    add_le_add_left (Nat.cast_le.mpr hnm) 1
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hnm'
  exact add_le_add_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg t)) 1

/-- The scalar product estimate has a bound independent of the spectrum. -/
theorem norm_mul_kernelApproximationFunction_le (n : ℕ) (t : ℝ) :
    ‖t * kernelApproximationFunction n t‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 < 1 + r ^ 2 * t ^ 2 := by positivity
  have hb : |t| * r ≤ 1 + r ^ 2 * t ^ 2 := by
    have hrt : 0 ≤ r * |t| := mul_nonneg hr.le (abs_nonneg t)
    have hs : r * |t| ≤ 1 + (r * |t|) ^ 2 := by
      nlinarith [sq_nonneg (r * |t| - 1)]
    calc
      |t| * r = r * |t| := mul_comm _ _
      _ ≤ 1 + (r * |t|) ^ 2 := hs
      _ = 1 + r ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
  change ‖t * (1 + r ^ 2 * t ^ 2)⁻¹‖ ≤ r⁻¹
  rw [norm_mul, Real.norm_eq_abs, norm_inv, Real.norm_eq_abs, abs_of_pos hd]
  rw [← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ hd hr).mpr (by simpa only [one_mul] using hb)

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance kernelApproximationKerComplete (T : H →L[ℂ] H) : CompleteSpace T.ker :=
  T.isClosed_ker.completeSpace_coe

/-- The actual continuous functional-calculus approximating operator. -/
def kernelApproximation (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  cfc (kernelApproximationFunction n) T

theorem kernelApproximation_nonneg (T : H →L[ℂ] H) (n : ℕ) :
    0 ≤ kernelApproximation T n :=
  cfc_nonneg fun t _ => kernelApproximationFunction_nonneg n t

theorem norm_kernelApproximation_le_one (T : H →L[ℂ] H) (n : ℕ) :
    ‖kernelApproximation T n‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun t _ => norm_kernelApproximationFunction_le_one n t

theorem kernelApproximation_le_one (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (n : ℕ) :
    kernelApproximation T n ≤ 1 := by
  calc
    kernelApproximation T n ≤ cfc (fun _ : ℝ => 1) T :=
      cfc_mono (fun t _ => kernelApproximationFunction_le_one n t)
        (continuous_kernelApproximationFunction n).continuousOn continuousOn_const
    _ = 1 := cfc_const_one ℝ T hT

theorem kernelApproximation_antitone (T : H →L[ℂ] H) :
    Antitone (kernelApproximation T) := by
  intro n m hnm
  exact cfc_mono (fun t _ => kernelApproximationFunction_antitone t hnm)
    (continuous_kernelApproximationFunction m).continuousOn
    (continuous_kernelApproximationFunction n).continuousOn

/-- An exact rational-functional-calculus identity shows that every
approximant fixes every vector in the original kernel. -/
theorem kernelApproximation_apply_of_mem_ker
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (n : ℕ) {xi : H} (hxi : xi ∈ T.ker) :
    kernelApproximation T n xi = xi := by
  let g : ℝ → ℝ := fun t => ((n : ℝ) + 1) ^ 2 * t * kernelApproximationFunction n t
  have hg : Continuous g := by
    exact (continuous_const.mul continuous_id).mul (continuous_kernelApproximationFunction n)
  have hfun (t : ℝ) : kernelApproximationFunction n t + g t * t = 1 := by
    dsimp only [kernelApproximationFunction, g]
    have hd := ne_of_gt (kernelApproximationFunction_denominator_pos n t)
    field_simp [hd] <;> ring
  have hop : kernelApproximation T n + cfc g T * T = 1 := by
    calc
      kernelApproximation T n + cfc g T * T =
          cfc (fun t => kernelApproximationFunction n t + g t * t) T := by
        rw [cfc_add T (kernelApproximationFunction n) (fun t => g t * t) (continuous_kernelApproximationFunction n).continuousOn
          (hg.mul continuous_id).continuousOn,
          cfc_mul g (fun t : ℝ => t) T hg.continuousOn continuousOn_id,
          cfc_id' ℝ T hT]
        rfl
      _ = cfc (fun _ : ℝ => 1) T := cfc_congr fun t _ => hfun t
      _ = 1 := cfc_const_one ℝ T hT
  have he := congrArg (fun S : H →L[ℂ] H => S xi) hop
  change T xi = 0 at hxi
  change kernelApproximation T n xi + cfc g T (T xi) = xi at he
  simpa only [hxi, map_zero, add_zero] using he

/-- Multiplication by the original selfadjoint operator is small in
operator norm, uniformly over its entire spectrum. -/
theorem norm_mul_kernelApproximation_le
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (n : ℕ) :
    ‖T * kernelApproximation T n‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  have he : T * kernelApproximation T n =
      cfc (fun t => t * kernelApproximationFunction n t) T := by
    rw [cfc_mul (fun t : ℝ => t) _ T continuousOn_id
      (continuous_kernelApproximationFunction n).continuousOn, cfc_id' ℝ T hT]
    rfl
  rw [he]
  exact norm_cfc_le (by positivity) fun t _ => norm_mul_kernelApproximationFunction_le n t

theorem tendsto_mul_kernelApproximation_zero
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    Tendsto (fun n : ℕ => T * kernelApproximation T n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Eventually.of_forall fun n => norm_nonneg _
  · exact Eventually.of_forall fun n => norm_mul_kernelApproximation_le T hT n
  · simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The actual continuous-calculus sequence converges strongly to the
orthogonal projection onto the original kernel. -/
theorem stronglyConverges_kernelApproximation
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    StronglyConverges (kernelApproximation T) atTop T.ker.starProjection := by
  let f : ℕ → H →L[ℂ] H := fun n => 1 - kernelApproximation T n
  have hfmono : Monotone f := by
    intro n m hnm
    exact sub_le_sub_left (kernelApproximation_antitone T hnm) 1
  have hfpos : ∀ n, 0 ≤ f n := fun n => sub_nonneg.mpr (kernelApproximation_le_one T hT n)
  have hfbound : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sub_le_self 1 (kernelApproximation_nonneg T n)
  obtain ⟨S, hSpos, _, hSlim⟩ :=
    exists_isLUB_stronglyConverges_of_monotone_of_bddAbove f hfmono hfpos hfbound
  let K : H →L[ℂ] H := 1 - S
  have hKlim : StronglyConverges (kernelApproximation T) atTop K := by
    simpa only [f, sub_sub_cancel] using (StronglyConverges.const (1 : H →L[ℂ] H)).sub hSlim
  have hKrange (xi : H) : K xi ∈ T.ker := by
    have hzero := stronglyConverges_of_tendsto (tendsto_mul_kernelApproximation_zero T hT)
    exact tendsto_nhds_unique
      (T.continuous.continuousAt.tendsto.comp (hKlim xi)) (hzero xi)
  have hKfix (xi : H) (hxi : xi ∈ T.ker) : K xi = xi := by
    apply tendsto_nhds_unique (hKlim xi)
    simpa only [kernelApproximation_apply_of_mem_ker T hT _ hxi] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => xi) atTop (𝓝 xi))
  have hKproj : IsStarProjection K := by
    constructor
    · apply ContinuousLinearMap.ext
      intro xi
      exact hKfix (K xi) (hKrange xi)
    · exact (IsSelfAdjoint.one _ : IsSelfAdjoint (1 : H →L[ℂ] H)).sub
        (IsSelfAdjoint.of_nonneg hSpos)
  have hKker : K.range = T.ker := by
    apply le_antisymm
    · rintro xi ⟨eta, rfl⟩
      exact hKrange eta
    · intro xi hxi
      exact ⟨xi, hKfix xi hxi⟩
  have he : K = T.ker.starProjection := by
    apply ContinuousLinearMap.IsStarProjection.ext hKproj
      (isStarProjection_starProjection (U := T.ker))
    rw [hKker, Submodule.range_starProjection]
  exact he ▸ hKlim

end ContinuousLinearMap
