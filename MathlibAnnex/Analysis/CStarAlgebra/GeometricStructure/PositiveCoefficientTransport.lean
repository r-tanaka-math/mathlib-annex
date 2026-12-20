/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PositiveCoefficient
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordan

/-!
# Positive products in the same local coefficient coordinates

The formulas use the same `U`, `V`, `pi`, `rho` and scalar as the local
coefficient equation.  Self-adjointness is sufficient; in applications it
comes from positivity in the canonical C*-order.  The swapped equation is
simplified only after this self-adjointness has been proved.  No faithfulness,
unit, nonzero scalar, dimension or separability is required for the product
identities.  The nonzero scalar is needed only in the separate zero-detection
lemmas.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Both represented star-products in nonswapped unitary coordinates. -/
theorem map_gram_of_apply_eq_smul_operatorCongr
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ) (hb : rho b = c • U.operatorCongr V (pi a)) :
    rho (star b * b) = (‖c‖ ^ 2 : ℂ) • U.conjStarAlgEquiv (pi (a * a)) ∧
      rho (b * star b) = (‖c‖ ^ 2 : ℂ) • V.conjStarAlgEquiv (pi (a * a)) := by
  have hX : star (pi a) = pi a := by rw [← map_star, ha.star_eq]
  have hg := U.operatorCongr_smul_gram V c (pi a)
  constructor
  · calc
      rho (star b * b) = star (rho b) * rho b := by rw [map_mul, map_star]
      _ = (‖c‖ ^ 2 : ℂ) • U.operatorCongr U (star (pi a) * pi a) := by
        rw [hb]
        exact hg.1
      _ = (‖c‖ ^ 2 : ℂ) • U.conjStarAlgEquiv (pi (a * a)) := by
        rw [hX, ← map_mul, U.operatorCongr_self_eq_conjStarAlgEquiv]
  · calc
      rho (b * star b) = rho b * star (rho b) := by rw [map_mul, map_star]
      _ = (‖c‖ ^ 2 : ℂ) • V.operatorCongr V (pi a * star (pi a)) := by
        rw [hb]
        exact hg.2
      _ = (‖c‖ ^ 2 : ℂ) • V.conjStarAlgEquiv (pi (a * a)) := by
        rw [hX, ← map_mul, V.operatorCongr_self_eq_conjStarAlgEquiv]

/-- Both represented star-products in swapped unitary coordinates.  The
adjoint in the local formula disappears because `a` is self-adjoint. -/
theorem map_gram_of_apply_eq_smul_operatorCongr_adjoint
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ) (hb : rho b = c • U.operatorCongr V ((pi a).adjoint)) :
    rho (star b * b) = (‖c‖ ^ 2 : ℂ) • U.conjStarAlgEquiv (pi (a * a)) ∧
      rho (b * star b) = (‖c‖ ^ 2 : ℂ) • V.conjStarAlgEquiv (pi (a * a)) := by
  have hX : (pi a).adjoint = pi a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ha.star_eq]
  exact map_gram_of_apply_eq_smul_operatorCongr pi rho U V a ha b c (hX ▸ hb)

/-- Both represented star-products in nonswapped antiunitary coordinates.
The diagonal maps on the right are complex-linear Jordan maps. -/
theorem map_gram_of_apply_eq_smul_operatorCongrConj
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ⋆[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ) (hb : rho b = c • U.operatorCongrConj V (pi a)) :
    rho (star b * b) = (‖c‖ ^ 2 : ℂ) • U.operatorJordanConj (pi (a * a)) ∧
      rho (b * star b) = (‖c‖ ^ 2 : ℂ) • V.operatorJordanConj (pi (a * a)) := by
  have hX : star (pi a) = pi a := by rw [← map_star, ha.star_eq]
  have hXX : IsSelfAdjoint (pi (a * a)) := by
    change star (pi (a * a)) = pi (a * a)
    rw [← map_star, star_mul, ha.star_eq]
  have hg := U.operatorCongrConj_smul_gram V c (pi a)
  constructor
  · calc
      rho (star b * b) = star (rho b) * rho b := by rw [map_mul, map_star]
      _ = (‖c‖ ^ 2 : ℂ) • U.operatorCongrConj U (star (pi a) * pi a) := by
        rw [hb]
        exact hg.1
      _ = (‖c‖ ^ 2 : ℂ) • U.operatorJordanConj (pi (a * a)) := by
        rw [hX, ← map_mul,
          U.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint _ hXX]
  · calc
      rho (b * star b) = rho b * star (rho b) := by rw [map_mul, map_star]
      _ = (‖c‖ ^ 2 : ℂ) • V.operatorCongrConj V (pi a * star (pi a)) := by
        rw [hb]
        exact hg.2
      _ = (‖c‖ ^ 2 : ℂ) • V.operatorJordanConj (pi (a * a)) := by
        rw [hX, ← map_mul,
          V.operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint _ hXX]

/-- Both represented star-products in swapped antiunitary coordinates. -/
theorem map_gram_of_apply_eq_smul_operatorCongrConj_adjoint
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ⋆[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ)
    (hb : rho b = c • U.operatorCongrConj V ((pi a).adjoint)) :
    rho (star b * b) = (‖c‖ ^ 2 : ℂ) • U.operatorJordanConj (pi (a * a)) ∧
      rho (b * star b) = (‖c‖ ^ 2 : ℂ) • V.operatorJordanConj (pi (a * a)) := by
  have hX : (pi a).adjoint = pi a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ha.star_eq]
  exact map_gram_of_apply_eq_smul_operatorCongrConj pi rho U V a ha b c (hX ▸ hb)

/-- The zero coefficient of `b*b` at the actual image of a vector detects the
source vector kernel, for a nonzero proportionality scalar. -/
theorem matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ[ℂ] K) (a : A) (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • U.operatorCongr V (pi a)) (xi : H) :
    matrixCoefficient rho (U xi) (U xi) (star b * b) = 0 ↔ pi a xi = 0 := by
  rw [matrixCoefficient_self_star_mul_self_eq_zero_iff, hb]
  change c • V (pi a (U.symm (U xi))) = 0 ↔ pi a xi = 0
  rw [U.symm_apply_apply, smul_eq_zero]
  simpa only [hc, false_or, ← map_zero V] using
    (V.injective.eq_iff : V (pi a xi) = V 0 ↔ pi a xi = 0)

/-- The corresponding actual-vector zero test for antiunitaries. -/
theorem matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ⋆[ℂ] K) (a : A) (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • U.operatorCongrConj V (pi a)) (xi : H) :
    matrixCoefficient rho (U xi) (U xi) (star b * b) = 0 ↔ pi a xi = 0 := by
  rw [matrixCoefficient_self_star_mul_self_eq_zero_iff, hb]
  change c • V (pi a (U.symm (U xi))) = 0 ↔ pi a xi = 0
  rw [U.symm_apply_apply, smul_eq_zero]
  simpa only [hc, false_or, ← map_zero V] using
    (V.injective.eq_iff : V (pi a xi) = V 0 ↔ pi a xi = 0)

/-- The left Gram product detects the same source vector kernel at `V xi`.
Here self-adjointness identifies the two source kernels. -/
theorem matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • U.operatorCongr V (pi a)) (xi : H) :
    matrixCoefficient rho (V xi) (V xi) (b * star b) = 0 ↔ pi a xi = 0 := by
  have hb' : rho (star b) = star c • V.operatorCongr U (pi a) := by
    rw [map_star, hb, star_smul, U.star_operatorCongr V, ← map_star, ha.star_eq]
  have hc' : star c ≠ 0 := by simpa only [star_ne_zero] using hc
  simpa only [star_star] using
    matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongr
      pi rho V U a (star b) (star c) hc' hb' xi

/-- The left Gram zero test in antiunitary coordinates uses the same inverse
and the conjugate scalar in the adjoint equation. -/
theorem matrixCoefficient_mul_star_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
    (pi : NonUnitalCStarRepresentation A H)
    (rho : NonUnitalCStarRepresentation B K)
    (U V : H ≃ₗᵢ⋆[ℂ] K) (a : A) (ha : IsSelfAdjoint a)
    (b : B) (c : ℂ) (hc : c ≠ 0)
    (hb : rho b = c • U.operatorCongrConj V (pi a)) (xi : H) :
    matrixCoefficient rho (V xi) (V xi) (b * star b) = 0 ↔ pi a xi = 0 := by
  have hb' : rho (star b) = star c • V.operatorCongrConj U (pi a) := by
    rw [map_star, hb, star_smul, U.star_operatorCongrConj V, ← map_star, ha.star_eq]
  have hc' : star c ≠ 0 := by simpa only [star_ne_zero] using hc
  simpa only [star_star] using
    matrixCoefficient_star_mul_self_eq_zero_iff_of_apply_eq_smul_operatorCongrConj
      pi rho V U a (star b) (star c) hc' hb' xi

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
