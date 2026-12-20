/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PositiveSpectralRecognition
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientSpectralPullback
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientQuadraticCriterion
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductJordanHom

/-!
# General inverse spectral recognition of the actual multiplier range

Positive atomic quadratic values are recovered directly by actual
original-algebra monotone sandwiches. A scalar shift gives every
selfadjoint quadratic value. The proved continuous spectral pullback
gives the same hypothesis for the square. The actual coefficient
representation is nondegenerate, so the quadratic and square-quadratic
criterion returns the native multiplier with the same atomic value.

No finite-spectrum, clopen-span, full-bidual faithfulness, separability
or unital-original-algebra hypothesis is used. The nonzero condition is
the standing one of the fixed coefficient carrier.
-/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Set
open scoped ENNReal CStarAlgebra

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

local instance spectralRecognitionCoefficientHilbertNontrivial (i : CoefficientComponentIndex A) :
    Nontrivial (CoefficientComponentHilbert i) :=
  nontrivial_of_isNonzero (coefficientComponentRepresentation i)
    (isIrreducible_coefficientComponentRepresentation i).1

/-- The scalar shift used for direct recognition is positive in every
actual coordinate, including the zero-eigenvalue boundary. -/
theorem coefficientProduct_add_norm_identity_nonneg
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) :
    ∀ i, 0 ≤ (X + ‖X‖ • OperatorBoundedProduct.identity
      (fun j : CoefficientComponentIndex A => CoefficientComponentHilbert j)) i := by
  intro i
  have h := OperatorBoundedProduct.le_smul_one_of_norm_le (-X)
    (fun j => (hX j).neg) (M := ‖X‖) (by rw [norm_neg]) i
  change -X i ≤ ‖X‖ • (1 : CoefficientComponentHilbert i →L[ℂ] CoefficientComponentHilbert i) at h
  change 0 ≤ X i + ‖X‖ • (1 : CoefficientComponentHilbert i →L[ℂ] CoefficientComponentHilbert i)
  simpa only [sub_neg_eq_add, add_comm] using sub_nonneg.mpr h

/-- General selfadjoint quadratic values are actual original elements.
The same X is recovered after subtracting the actual scalar-shift term. -/
theorem mem_range_coefficientProductEmbedding_quadratic_of_isQClosedProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    (a : A) :
    star ((coefficientProductEmbedding (A := A)) a) * X * (coefficientProductEmbedding (A := A)) a ∈
      Set.range (coefficientProductEmbedding (A := A)) := by
  have hself : IsSelfAdjoint X := (OperatorBoundedProduct.isSelfAdjoint_iff_forall X).mpr hX
  let Y := X + ‖X‖ • OperatorBoundedProduct.identity
    (fun j : CoefficientComponentIndex A => CoefficientComponentHilbert j)
  have hY : ∀ i, 0 ≤ Y i := coefficientProduct_add_norm_identity_nonneg X hX
  have hqY : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection Y F) := by
    intro F hF
    with_unfolding_all
      exact isQClosedProjection_closedSpectralProjection_add_const ‖X‖ X hself hq hF
  obtain ⟨b, hb⟩ :=
    mem_range_coefficientProductEmbedding_quadratic_of_nonneg_of_isQClosedProjection Y hY hqY a
  refine ⟨b - ‖X‖ • (star a * a), ?_⟩
  have unshift {D : Type u} [NonUnitalCStarAlgebra D] (f : A →⋆ₙₐ[ℂ] D) (Z e : D)
      (he : star (f a) * e = star (f a))
      (hb : f b = star (f a) * (Z + ‖X‖ • e) * f a) :
      f (b - ‖X‖ • (star a * a)) = star (f a) * Z * f a := by
    have hs : f (‖X‖ • (star a * a)) = ‖X‖ • f (star a * a) :=
      (({ toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' } :
        A →ₗ[ℂ] D).restrictScalars ℝ).map_smul ‖X‖ (star a * a)
    rw [map_sub, hs, map_mul, map_star, hb]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, he, add_sub_cancel_right]
  exact unshift (coefficientProductEmbedding (A := A)) X
    (OperatorBoundedProduct.identity (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i))
    (OperatorBoundedProduct.mul_identity _) hb

/-- General inverse spectral multiplier recognition (the fixed G1
signature). Every closed real spectral set is used through its actual
kernel projection, with the empty set handled by the fixed definition. -/
theorem mem_range_coefficientMultiplierEmbedding_of_isQClosedProjection_closedSpectralProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) := by
  have hself : IsSelfAdjoint X := (OperatorBoundedProduct.isSelfAdjoint_iff_forall X).mpr hX
  apply mem_range_coefficientMultiplierEmbedding_of_isSelfAdjoint_of_quadratic_of_square_quadratic
    X hself
  · exact mem_range_coefficientProductEmbedding_quadratic_of_isQClosedProjection X hX hq
  · intro a
    apply mem_range_coefficientProductEmbedding_quadratic_of_nonneg_of_isQClosedProjection
      (X * X) (fun i => ?_) (fun F hF => ?_) a
    · change 0 ≤ X i * X i
      simpa only [(hX i).star_eq] using star_mul_self_nonneg (X i)
    · exact isQClosedProjection_closedSpectralProjection_mul_self X hself hq hF

/-- The complete selfadjoint range characterization, using the accepted
forward multiplier spectral theorem and the general inverse above. -/
theorem mem_range_coefficientMultiplierEmbedding_iff_isQClosedProjection_closedSpectralProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) ↔
      ∀ F : Set ℝ, IsClosed F →
        IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F) := by
  constructor
  · rintro ⟨m, hm⟩ F hF
    have hself : IsSelfAdjoint X := (OperatorBoundedProduct.isSelfAdjoint_iff_forall X).mpr hX
    have hmsa : IsSelfAdjoint m := by
      change star m = m
      apply coefficientMultiplierEmbedding_injective
      exact (map_star (coefficientMultiplierEmbedding (A := A)) m).trans
        ((congrArg star hm).trans (hself.star_eq.trans hm.symm))
    rw [← hm]
    exact isQClosedProjection_closedSpectralProjection_multiplier m hmsa F hF
  · exact mem_range_coefficientMultiplierEmbedding_of_isQClosedProjection_closedSpectralProjection X hX

/-- The actual native inverse chosen by the existing idealizer
construction, at the same spectrally recognized X. -/
def coefficientSpectralMultiplier
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    DoubleCentralizer ℂ A :=
  DoubleCentralizer.ofIdealizer (coefficientProductEmbedding (A := A))
    (NonUnitalStarAlgHom.isometry (coefficientProductEmbedding (A := A)) (coefficientProductEmbedding_injective (A := A))) X
    (by
      rw [← range_coefficientMultiplierEmbedding]
      exact mem_range_coefficientMultiplierEmbedding_of_isQClosedProjection_closedSpectralProjection X hX hq)

@[simp]
theorem coefficientMultiplierEmbedding_spectralMultiplier
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    (coefficientMultiplierEmbedding (A := A)) (coefficientSpectralMultiplier X hX hq) = X :=
  coefficientMultiplierEmbedding_ofIdealizer X (by
    rw [← range_coefficientMultiplierEmbedding]
    exact mem_range_coefficientMultiplierEmbedding_of_isQClosedProjection_closedSpectralProjection X hX hq)

theorem coefficientSpectralMultiplier_left_value
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) (a : A) :
    (coefficientProductEmbedding (A := A)) ((coefficientSpectralMultiplier X hX hq).fst a) =
      X * (coefficientProductEmbedding (A := A)) a := by
  exact (coefficientMultiplierEmbedding_mul (coefficientSpectralMultiplier X hX hq) a).symm.trans
    (congrArg (fun y : CoefficientOperatorProduct A => y * (coefficientProductEmbedding (A := A)) a)
      (coefficientMultiplierEmbedding_spectralMultiplier X hX hq))

theorem coefficientSpectralMultiplier_right_value
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) (a : A) :
    (coefficientProductEmbedding (A := A)) ((coefficientSpectralMultiplier X hX hq).snd a) =
      (coefficientProductEmbedding (A := A)) a * X := by
  exact (mul_coefficientMultiplierEmbedding (coefficientSpectralMultiplier X hX hq) a).symm.trans
    (congrArg (fun y : CoefficientOperatorProduct A => (coefficientProductEmbedding (A := A)) a * y)
      (coefficientMultiplierEmbedding_spectralMultiplier X hX hq))

/-- Uniqueness is equality in the original native multiplier type,
not only equality of representations or of induced profiles. -/
theorem existsUnique_coefficientMultiplierEmbedding_eq_of_isQClosedProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    ∃! m : DoubleCentralizer ℂ A, (coefficientMultiplierEmbedding (A := A)) m = X := by
  refine ⟨coefficientSpectralMultiplier X hX hq,
    coefficientMultiplierEmbedding_spectralMultiplier X hX hq, ?_⟩
  intro m hm
  apply coefficientMultiplierEmbedding_injective
  rw [hm, coefficientMultiplierEmbedding_spectralMultiplier]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
