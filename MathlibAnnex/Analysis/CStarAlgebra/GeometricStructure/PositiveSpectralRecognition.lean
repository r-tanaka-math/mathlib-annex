/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientSpectralSandwich

/-!
# Direct recognition of positive atomic quadratic values

An arbitrary positive atomic operator is approximated between actual
open lower and closed upper spectral steps. The mesh is chosen from the
requested error and the specified original sandwich element. The
original-algebra approximation is obtained from actual monotone nets and
the reflected atomic gap; no finite-spectrum hypothesis or independently
postulated full-bidual spectral lift occurs.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Set
open scoped BigOperators CStarAlgebra
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Every specified original sandwich of the positive atomic operator
belongs to the actual original-algebra range. Spectra may be infinite. -/
theorem mem_range_coefficientProductEmbedding_quadratic_of_nonneg_of_isQClosedProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, 0 ≤ X i)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    (a : A) :
    star ((coefficientProductEmbedding (A := A)) a) * X * (coefficientProductEmbedding (A := A)) a ∈
      Set.range (coefficientProductEmbedding (A := A)) := by
  let f := coefficientProductEmbedding (A := A)
  let Z : CoefficientOperatorProduct A := star (f a) * X * f a
  apply mem_range_coefficientProductEmbedding_of_forall_exists_norm_sub_lt Z
  intro r hr
  let δ : ℝ := r / (4 * (‖a‖ ^ 2 + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hcancel : δ * (4 * (‖a‖ ^ 2 + 1)) = r :=
    div_mul_cancel₀ r (ne_of_gt (by positivity))
  obtain ⟨n, hn⟩ := exists_nat_gt (‖X‖ / δ)
  have hheight : ‖X‖ ≤ (((n + 1 : ℕ) : ℝ) * δ) := by
    have h := (div_lt_iff₀ hδ).mp hn
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith
  let p : Fin n → StrongDual ℂ (StrongDual ℂ A) :=
    fun j => coefficientSpectralOpenUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ)
  let q : Fin n → StrongDual ℂ (StrongDual ℂ A) :=
    fun j => coefficientSpectralClosedUpperLift X (((j.val + 1 : ℕ) : ℝ) * δ)
  let L : StrongDual ℂ (StrongDual ℂ A) :=
    NormedSpace.inclusionInDoubleDual ℂ A 0 + ∑ j, δ • Bidual.quadraticBidual a (p j)
  let U : StrongDual ℂ (StrongDual ℂ A) :=
    NormedSpace.inclusionInDoubleDual ℂ A (δ • (star a * a)) +
      ∑ j, δ • Bidual.quadraticBidual a (q j)
  have hL : (coefficientProductBidualExtension (A := A)) L =
      star (f a) * OperatorBoundedProduct.positiveSpectralLowerStep X δ n * f a := by
    simpa only [L, p, map_zero, zero_add] using!
      coefficientProductBidualExtension_quadratic_open_upper_sum X δ n a
        (fun t => hq (Iic t) isClosed_Iic)
  have hU : (coefficientProductBidualExtension (A := A)) U =
      star (f a) * OperatorBoundedProduct.positiveSpectralUpperStep X δ n * f a := by
    rw [OperatorBoundedProduct.positiveSpectralUpperStep_eq_same_thresholds]
    exact coefficientProductBidualExtension_quadratic_closed_upper_sum X δ n a
      (fun t => hq (Ici t) isClosed_Ici)
  let b : A := (2 * δ) • (star a * a)
  have hb : IsSelfAdjoint b :=
    (smul_nonneg (mul_nonneg (by norm_num) hδ.le) (star_mul_self_nonneg a)).isSelfAdjoint
  have hbvalue : (coefficientProductEmbedding (A := A)) b = (2 * δ) • (star (f a) * f a) := by
    have hs : (coefficientProductEmbedding (A := A)) ((2 * δ) • (star a * a)) =
        (2 * δ) • (coefficientProductEmbedding (A := A)) (star a * a) :=
      (({
          toFun := (coefficientProductEmbedding (A := A))
          map_add' := (coefficientProductEmbedding (A := A)).map_add'
          map_smul' := (coefficientProductEmbedding (A := A)).map_smul' } : A →ₗ[ℂ] CoefficientOperatorProduct A).restrictScalars ℝ).map_smul (2 * δ) (star a * a)
    have hm := map_mul (coefficientProductEmbedding (A := A)) (star a) a
    have hstar := map_star (coefficientProductEmbedding (A := A)) a
    exact hs.trans (congrArg (fun y : CoefficientOperatorProduct A => (2 * δ) • y)
      (hm.trans (congrArg (fun y : CoefficientOperatorProduct A => y * f a) hstar)))
  have hbnorm : ‖b‖ < r := by
    have hscalar : 2 * δ * (‖a‖ * ‖a‖) < r := by
      nlinarith [mul_nonneg hδ.le (sq_nonneg ‖a‖)]
    calc
      ‖b‖ = (2 * δ) * ‖star a * a‖ := by
        simp only [b, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hδ.le)]
      _ ≤ (2 * δ) * (‖a‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [norm_star] using norm_mul_le (star a) a)
          (mul_nonneg (by norm_num) hδ.le)
      _ < r := hscalar
  apply exists_atomic_norm_sub_lt_of_open_closed_quadratic_sums
    Z p q (fun j => isAkemannOpen_coefficientSpectralOpenUpperLift X _)
    (fun j => isAkemannClosed_coefficientSpectralClosedUpperLift X _)
    (fun _ => δ) (fun _ => δ) (fun _ => hδ.le) (fun _ => hδ.le)
    a 0 (δ • (star a * a)) ?_ ?_ ?_ b hb ?_ hbnorm
  · exact quadratic_open_upper_sum_le_closed_upper_sum X (fun i => (hX i).isSelfAdjoint)
      δ hδ.le n a (fun t => hq (Iic t) isClosed_Iic) (fun t => hq (Ici t) isClosed_Ici)
  · change ∀ i, (coefficientProductBidualExtension (A := A)) L i ≤ Z i
    rw [hL]
    intro i
    exact star_left_conjugate_le_conjugate
      (OperatorBoundedProduct.positiveSpectralLowerStep_le X hX hδ.le n hheight i) (f a i)
  · change ∀ i, Z i ≤ (coefficientProductBidualExtension (A := A)) U i
    rw [hU]
    intro i
    exact star_left_conjugate_le_conjugate
      (OperatorBoundedProduct.le_positiveSpectralUpperStep X hX hδ.le n hheight i) (f a i)
  · change ∀ i, (coefficientProductBidualExtension (A := A)) (U - L) i ≤ (coefficientProductEmbedding (A := A)) b i
    have he := ((coefficientProductBidualExtension (A := A)).map_sub U L).trans
      (congrArg₂ (· - ·) hU hL)
    rw [he, hbvalue]
    intro i
    have h := star_left_conjugate_le_conjugate
      (OperatorBoundedProduct.positiveSpectralUpperStep_sub_lower_le X hX hδ.le n hheight i)
      (f a i)
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] using! h

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
