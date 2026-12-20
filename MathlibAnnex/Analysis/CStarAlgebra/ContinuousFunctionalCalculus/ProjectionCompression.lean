/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Positive-part calculus on a commuting actual projection

The positive and negative parts of a projected self-adjoint element are
proved by the existing uniqueness theorem for the positive/negative
decomposition. No spectral projection identity is used as a premise.
-/

set_option autoImplicit false
noncomputable section

namespace IsStarProjection

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

theorem posPart_mul_of_commute_selfAdjoint {p a : A}
    (hp : IsStarProjection p) (ha : IsSelfAdjoint a) (hpa : Commute p a) :
    (p * a)⁺ = p * a⁺ := by
  have hplus : Commute a⁺ p := by
    simpa only [CFC.posPart_def] using hpa.symm.cfcₙ_real (·⁺ : ℝ → ℝ)
  have hminus : Commute a⁻ p := by
    simpa only [CFC.negPart_def] using hpa.symm.cfcₙ_real (·⁻ : ℝ → ℝ)
  have hb : 0 ≤ p * a⁺ := by
    have he : p * a⁺ * p = p * a⁺ := by
      rw [mul_assoc, hplus.eq, ← mul_assoc, hp.isIdempotentElem.eq]
    simpa only [he] using IsSelfAdjoint.conjugate_nonneg (CFC.posPart_nonneg a) hp.isSelfAdjoint
  have hc : 0 ≤ p * a⁻ := by
    have he : p * a⁻ * p = p * a⁻ := by
      rw [mul_assoc, hminus.eq, ← mul_assoc, hp.isIdempotentElem.eq]
    simpa only [he] using IsSelfAdjoint.conjugate_nonneg (CFC.negPart_nonneg a) hp.isSelfAdjoint
  have hbc : (p * a⁺) * (p * a⁻) = 0 := by
    calc
      (p * a⁺) * (p * a⁻) = p * (a⁺ * p) * a⁻ := by simp only [mul_assoc]
      _ = p * (p * a⁺) * a⁻ := by rw [hplus.eq]
      _ = (p * p) * (a⁺ * a⁻) := by simp only [mul_assoc]
      _ = 0 := by rw [hp.isIdempotentElem.eq, CFC.posPart_mul_negPart, mul_zero]
  have hd : p * a = p * a⁺ - p * a⁻ := by
    rw [← mul_sub, CFC.posPart_sub_negPart a ha]
  exact (CFC.posPart_negPart_unique hd hbc hb hc).1

/-- A nonpositive compression annihilates the actual positive part. -/
theorem mul_posPart_eq_zero_of_mul_nonpos {p a : A}
    (hp : IsStarProjection p) (ha : IsSelfAdjoint a) (hpa : Commute p a)
    (hle : p * a ≤ 0) : p * a⁺ = 0 := by
  have hself : IsSelfAdjoint (p * a) :=
    (IsSelfAdjoint.commute_iff hp.isSelfAdjoint ha).mp hpa
  rw [← hp.posPart_mul_of_commute_selfAdjoint ha hpa]
  exact (CFC.posPart_eq_zero_iff _ hself).mpr hle

theorem posPart_mul_eq_zero_of_mul_nonpos {p a : A}
    (hp : IsStarProjection p) (ha : IsSelfAdjoint a) (hpa : Commute p a)
    (hle : p * a ≤ 0) : a⁺ * p = 0 := by
  simpa only [star_mul, star_zero, hp.isSelfAdjoint.star_eq, (CFC.posPart_nonneg a).star_eq]
    using congrArg star (hp.mul_posPart_eq_zero_of_mul_nonpos ha hpa hle)

end IsStarProjection
