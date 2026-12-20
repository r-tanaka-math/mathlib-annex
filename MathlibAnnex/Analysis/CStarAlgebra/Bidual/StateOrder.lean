/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.StateEvaluation

/-!
# Recovering the full bidual order from actual state values

The represented full bidual is the all-state envelope. Unit vectors give
states of the unitization, including for a nonunital or zero original
algebra. A second result removes an actual original-algebra sandwich by
the strong convergence of the original approximate unit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology
open scoped InnerProduct ComplexOrder
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

theorem bidualEnvelopingEquiv_quadraticBidual
    (a : A) (F : StrongDual ℂ (StrongDual ℂ A)) :
    bidualEnvelopingEquiv (A := A) (quadraticBidual a F) =
      star (envelopingInclusion (A := A) a) * bidualEnvelopingEquiv (A := A) F * envelopingInclusion (A := A) a := by
  simp only [quadraticBidual, bidualEnvelopingEquiv_arensProduct,
    bidualEnvelopingEquiv_canonical, map_star, mul_assoc]

theorem isSelfAdjoint_bidualEnvelopingEquiv_quadraticBidual
    (a : A) {F : StrongDual ℂ (StrongDual ℂ A)}
    (hF : IsSelfAdjoint (bidualEnvelopingEquiv (A := A) F)) :
    IsSelfAdjoint (bidualEnvelopingEquiv (A := A) (quadraticBidual a F)) := by
  rw [bidualEnvelopingEquiv_quadraticBidual]
  change star (star (envelopingInclusion (A := A) a) * bidualEnvelopingEquiv (A := A) F *
    envelopingInclusion (A := A) a) = _
  simp only [star_mul, star_star, hF.star_eq, mul_assoc]

/-- Nonpositive evaluations on all unitization states detect the actual
operator order in the full all-state envelope. -/
theorem bidualEnvelopingEquiv_nonpos_of_weakUnitizationEvaluation_nonpos
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint (bidualEnvelopingEquiv (A := A) F))
    (heval : ∀ phi ∈ weakStateSpace (Unitization ℂ A),
      weakUnitizationEvaluation F phi ≤ 0) :
    bidualEnvelopingEquiv (A := A) F ≤ 0 := by
  let pi := universalRepresentation (A := A)
  let T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A := extension pi F
  have hT : IsSelfAdjoint T := by
    change star T = T
    exact congrArg Subtype.val hF.star_eq
  have hunit : ∀ xi : UniversalHilbertSpace A, ‖xi‖ = 1 →
      (inner ℂ xi (T xi)).re ≤ 0 := by
    intro xi hxi
    let phi := Representation.vectorFunctional pi.unitization xi
    have hstate : StrongDual.toWeakDual phi ∈ weakStateSpace (Unitization ℂ A) :=
      ⟨fun b hb => Representation.vectorFunctional_nonnegative pi.unitization xi hb,
        Representation.vectorFunctional_one pi.unitization hxi⟩
    have hcoeff : unitizationRestriction phi = coefficient pi xi (innerSL ℂ xi) := by
      ext b
      simp only [phi, unitizationRestriction_apply, Representation.vectorFunctional_apply,
        NonUnitalCStarRepresentation.unitization_inr]
      rfl
    have h := heval (StrongDual.toWeakDual phi) hstate
    change (F (unitizationRestriction phi)).re ≤ 0 at h
    rw [hcoeff] at h
    change ((innerSL ℂ xi) (extension pi F xi)).re ≤ 0
    rw [coefficient_extension]
    exact h
  have hall : ∀ xi : UniversalHilbertSpace A, (inner ℂ xi (T xi)).re ≤ 0 := by
    intro xi
    by_cases hzero : xi = 0
    · simp only [hzero, map_zero, inner_zero_left, Complex.zero_re, le_refl]
    · let r : ℝ := ‖xi‖⁻¹
      have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hzero)
      let zeta : UniversalHilbertSpace A := (r : ℂ) • xi
      have hzeta : ‖zeta‖ = 1 := by
        simp only [zeta, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr, r, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero)]
      have h := hunit zeta hzeta
      have heq : (inner ℂ zeta (T zeta)).re =
          r ^ 2 * (inner ℂ xi (T xi)).re := by
        simp only [zeta, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
        ring
      rw [heq] at h
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp (by simpa only [mul_zero] using h)
  have hneg : 0 ≤ -T := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨hT.neg.isSymmetric, ?_⟩
    intro xi
    change 0 ≤ (inner ℂ (-T xi) xi).re
    have hs : (inner ℂ (T xi) xi).re = (inner ℂ xi (T xi)).re :=
      inner_re_symm (𝕜 := ℂ) (T xi) xi
    rw [inner_neg_left, Complex.neg_re, hs]
    exact neg_nonneg.mpr (hall xi)
  change T ≤ 0
  exact neg_nonneg.mp hneg

/-- Full-bidual order follows from an upper semicontinuous evaluation
and the actual original pure-state values. -/
theorem bidualEnvelopingEquiv_nonpos_of_forall_pureNonUnitalState
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint (bidualEnvelopingEquiv (A := A) F))
    (husc : UpperSemicontinuousOn (weakUnitizationEvaluation F)
      (weakStateSpace (Unitization ℂ A)))
    (hpure : ∀ omega : PureNonUnitalState A, (F omega.val).re ≤ 0) :
    bidualEnvelopingEquiv (A := A) F ≤ 0 :=
  bidualEnvelopingEquiv_nonpos_of_weakUnitizationEvaluation_nonpos F hF
    (weakUnitizationEvaluation_le_of_forall_pureNonUnitalState F husc hpure)

/-- Actual original sandwiches detect the full operator order. Strong
approximate-unit convergence is used on each vector; no assertion of
joint weak-star continuity of multiplication is made. -/
theorem bidualEnvelopingEquiv_nonpos_of_forall_quadraticBidual_nonpos
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint (bidualEnvelopingEquiv (A := A) F))
    (hq : ∀ a : A, bidualEnvelopingEquiv (A := A) (quadraticBidual a F) ≤ 0) :
    bidualEnvelopingEquiv (A := A) F ≤ 0 := by
  let pi := universalRepresentation (A := A)
  let T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A := extension pi F
  have hT : IsSelfAdjoint T := by
    change star T = T
    exact congrArg Subtype.val hF.star_eq
  have hstrong := NonUnitalCStarRepresentation.stronglyConverges_approximateUnit
    pi isNondegenerate_universalRepresentation
  have hall : ∀ xi : UniversalHilbertSpace A, (inner ℂ xi (T xi)).re ≤ 0 := by
    intro xi
    have hlim : Tendsto (fun a : A => (inner ℂ (pi a xi) (T (pi a xi))).re)
        (CStarAlgebra.approximateUnit A) (𝓝 ((inner ℂ xi (T xi)).re)) := by
      have hv : Tendsto (fun a : A => pi a xi) (CStarAlgebra.approximateUnit A)
          (𝓝 xi) := by
        simpa only [ContinuousLinearMap.one_apply] using hstrong xi
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (hv.inner (T.continuous.continuousAt.tendsto.comp hv))
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro a
    have ha : star (pi a) * T * pi a ≤ 0 := by
      have h := hq a
      rw [bidualEnvelopingEquiv_quadraticBidual] at h
      exact h
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (neg_nonneg.mpr ha)
    have hh := hpos.re_inner_nonneg_right xi
    have heq : (inner ℂ xi (-(star (pi a) * T * pi a) xi)).re =
        -(inner ℂ (pi a xi) (T (pi a xi))).re := by
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply,
        inner_neg_right, Complex.neg_re, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    change 0 ≤ (inner ℂ xi (-(star (pi a) * T * pi a) xi)).re at hh
    rw [heq] at hh
    exact neg_nonneg.mp hh
  have hneg : 0 ≤ -T := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨hT.neg.isSymmetric, ?_⟩
    intro xi
    change 0 ≤ (inner ℂ (-T xi) xi).re
    have hs : (inner ℂ (T xi) xi).re = (inner ℂ xi (T xi)).re :=
      inner_re_symm (𝕜 := ℂ) (T xi) xi
    rw [inner_neg_left, Complex.neg_re, hs]
    exact neg_nonneg.mpr (hall xi)
  change T ≤ 0
  exact neg_nonneg.mp hneg

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
