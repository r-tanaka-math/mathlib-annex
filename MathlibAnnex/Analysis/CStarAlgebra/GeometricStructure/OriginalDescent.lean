/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanMultiplierDescent
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.OriginalDescentWrappers
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ReducedPairHypotheses

/-!
# Original-algebra descent from the full and reduced hypotheses

The full supplier and the reduced pair-degeneracy supplier use their
original fixed local implementations. General recognition supplies the
same ambient multiplier equality. Recovery on the original algebra gives the
restriction. The paper-level statements select the compatible spectral
orders internally and take no range or implementation hypotheses.

The reduced output is an isomorphism-class conclusion. It does not assert
that the prescribed filter map has a kernel, BJ, or filter lifting, nor
that it preserves the full second raw closure.

The general spectral recognition supplier is proved in the current source.
All range hypotheses of the existing conditional wrappers are discharged.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open Set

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

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)

section Full

variable (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)

section OrderedMultiplierRange

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- The fixed full supplier has full native multiplier image equality. -/
theorem image_range_coefficientMultiplierEmbedding_of_preservesClosures :
    coefficientProductJordanEquivOfPreservesClosures h hh ''
        Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)) :=
  image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv h hh.1
    (coefficientComponentLocalImplementation h hh)

end OrderedMultiplierRange

/-- Original range equality on the actual algebras. The compatible orders
are chosen inside the proof and are not caller data. -/
theorem image_range_coefficientProductEmbedding_of_preservesClosures :
    coefficientProductJordanEquivOfPreservesClosures h hh ''
        Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact image_range_coefficientProductEmbedding_of_preservesClosures_of_multiplier_image_eq
    h hh (image_range_coefficientMultiplierEmbedding_of_preservesClosures h hh)

/-- The actual original-algebra restriction selected by the fixed
full supplier, with all range obligations supplied by proof. -/
def coefficientJordanRestrictionOfPreservesClosures : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfImageEq h hh.1
    (coefficientComponentLocalImplementation h hh) (image_range_coefficientProductEmbedding_of_preservesClosures h hh)

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPreservesClosures (a : A) :
    (coefficientProductEmbedding (A := B)) (coefficientJordanRestrictionOfPreservesClosures h hh a) =
      coefficientProductJordanEquivOfPreservesClosures h hh ((coefficientProductEmbedding (A := A)) a) :=
  coefficientProductEmbedding_jordanRestriction h hh.1 (coefficientComponentLocalImplementation h hh)
    (image_range_coefficientProductEmbedding_of_preservesClosures h hh) a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPreservesClosures_symm (b : B) :
    (coefficientProductEmbedding (A := A)) ((coefficientJordanRestrictionOfPreservesClosures h hh).symm b) =
      (coefficientProductJordanEquivOfPreservesClosures h hh).symm ((coefficientProductEmbedding (A := B)) b) :=
  coefficientProductEmbedding_jordanRestriction_symm h hh.1 (coefficientComponentLocalImplementation h hh)
    (image_range_coefficientProductEmbedding_of_preservesClosures h hh) b

theorem coefficientJordanRestrictionOfPreservesClosures_star (a : A) :
    coefficientJordanRestrictionOfPreservesClosures h hh (star a) = star (coefficientJordanRestrictionOfPreservesClosures h hh a) :=
  coefficientJordanRestrictionOfImageEq_star h hh.1 (coefficientComponentLocalImplementation h hh)
    (image_range_coefficientProductEmbedding_of_preservesClosures h hh) a

theorem coefficientJordanRestrictionOfPreservesClosures_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfPreservesClosures h hh (a * b + b * a) =
      coefficientJordanRestrictionOfPreservesClosures h hh a * coefficientJordanRestrictionOfPreservesClosures h hh b +
        coefficientJordanRestrictionOfPreservesClosures h hh b * coefficientJordanRestrictionOfPreservesClosures h hh a :=
  coefficientJordanRestrictionOfImageEq_mul_add_mul h hh.1
    (coefficientComponentLocalImplementation h hh)
    (image_range_coefficientProductEmbedding_of_preservesClosures h hh) a b

/-- Pointwise uniqueness for the values of this same ambient Jordan map. -/
theorem coefficientJordanRestrictionOfPreservesClosures_unique (S : A → B)
    (hS : ∀ a, (coefficientProductEmbedding (A := B)) (S a) =
      coefficientProductJordanEquivOfPreservesClosures h hh ((coefficientProductEmbedding (A := A)) a)) :
    S = coefficientJordanRestrictionOfPreservesClosures h hh :=
  coefficientJordanRestrictionOfImageEq_unique h hh.1 (coefficientComponentLocalImplementation h hh)
    (image_range_coefficientProductEmbedding_of_preservesClosures h hh) S hS

theorem coefficientJordanRestrictionOfPreservesClosures_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfPreservesClosures h hh).symm (coefficientJordanRestrictionOfPreservesClosures h hh a) = a ∧
      coefficientJordanRestrictionOfPreservesClosures h hh ((coefficientJordanRestrictionOfPreservesClosures h hh).symm b) = b :=
  ⟨(coefficientJordanRestrictionOfPreservesClosures h hh).symm_apply_apply a,
    (coefficientJordanRestrictionOfPreservesClosures h hh).apply_symm_apply b⟩

theorem coefficientJordanRestrictionOfPreservesClosures_injective :
    Function.Injective (coefficientJordanRestrictionOfPreservesClosures h hh) :=
  (coefficientJordanRestrictionOfPreservesClosures h hh).injective

theorem coefficientJordanRestrictionOfPreservesClosures_surjective :
    Function.Surjective (coefficientJordanRestrictionOfPreservesClosures h hh) :=
  (coefficientJordanRestrictionOfPreservesClosures h hh).surjective

theorem range_coefficientJordanRestrictionOfPreservesClosures :
    Set.range (coefficientJordanRestrictionOfPreservesClosures h hh) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientJordanRestrictionOfPreservesClosures h hh).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfPreservesClosures (a : A) :
    ‖coefficientJordanRestrictionOfPreservesClosures h hh a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfPreservesClosures h hh).norm_map a

include h hh in
/-- The original full assumptions supply an actual complex-linear
Jordan star isometry of the original algebras. -/
theorem exists_linearIsometryEquiv_map_star_map_mul_add_mul_of_preservesClosures :
    ∃ S : A ≃ₗᵢ[ℂ] B,
      (∀ a, S (star a) = star (S a)) ∧
        (∀ a b, S (a * b + b * a) = S a * S b + S b * S a) :=
  ⟨coefficientJordanRestrictionOfPreservesClosures h hh,
    coefficientJordanRestrictionOfPreservesClosures_star h hh,
    coefficientJordanRestrictionOfPreservesClosures_mul_add_mul h hh⟩

include h hh in
/-- The same map viewed algebraically is the paper's Jordan star isomorphism. -/
theorem exists_linearEquiv_map_star_map_mul_add_mul_of_preservesClosures :
    ∃ S : A ≃ₗ[ℂ] B,
      (∀ a, S (star a) = star (S a)) ∧
        (∀ a b, S (a * b + b * a) = S a * S b + S b * S a) :=
  ⟨(coefficientJordanRestrictionOfPreservesClosures h hh).toLinearEquiv,
    coefficientJordanRestrictionOfPreservesClosures_star h hh,
    coefficientJordanRestrictionOfPreservesClosures_mul_add_mul h hh⟩

end Full

section Reduced

variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (hdeg : ∀ q : CoefficientComponentIndex A,
  PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q) h)

section OrderedMultiplierRange

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- The fixed reduced supplier has full native multiplier image equality. -/
theorem image_range_coefficientMultiplierEmbedding_of_pairDegeneracy :
    coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ''
        Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)) :=
  image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end OrderedMultiplierRange

/-- Original range equality on the actual algebras. The compatible orders
are chosen inside the proof and are not caller data. -/
theorem image_range_coefficientProductEmbedding_of_pairDegeneracy :
    coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ''
        Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact image_range_coefficientProductEmbedding_of_pairDegeneracy_of_multiplier_image_eq
    h hj hdeg (image_range_coefficientMultiplierEmbedding_of_pairDegeneracy h hj hdeg)

/-- The actual original-algebra restriction selected by the fixed
reduced supplier, with all range obligations supplied by proof. -/
def coefficientJordanRestrictionOfPairDegeneracy : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfImageEq h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg)

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPairDegeneracy (a : A) :
    (coefficientProductEmbedding (A := B)) (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a) =
      coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ((coefficientProductEmbedding (A := A)) a) :=
  coefficientProductEmbedding_jordanRestriction h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)
    (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg) a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPairDegeneracy_symm (b : B) :
    (coefficientProductEmbedding (A := A)) ((coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).symm b) =
      (coefficientProductJordanEquivOfPairDegeneracy h hj hdeg).symm ((coefficientProductEmbedding (A := B)) b) :=
  coefficientProductEmbedding_jordanRestriction_symm h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)
    (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg) b

theorem coefficientJordanRestrictionOfPairDegeneracy_star (a : A) :
    coefficientJordanRestrictionOfPairDegeneracy h hj hdeg (star a) = star (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a) :=
  coefficientJordanRestrictionOfImageEq_star h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)
    (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg) a

theorem coefficientJordanRestrictionOfPairDegeneracy_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfPairDegeneracy h hj hdeg (a * b + b * a) =
      coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a * coefficientJordanRestrictionOfPairDegeneracy h hj hdeg b +
        coefficientJordanRestrictionOfPairDegeneracy h hj hdeg b * coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a :=
  coefficientJordanRestrictionOfImageEq_mul_add_mul h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)
    (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg) a b

/-- Pointwise uniqueness for the values of this same ambient Jordan map. -/
theorem coefficientJordanRestrictionOfPairDegeneracy_unique (S : A → B)
    (hS : ∀ a, (coefficientProductEmbedding (A := B)) (S a) =
      coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ((coefficientProductEmbedding (A := A)) a)) :
    S = coefficientJordanRestrictionOfPairDegeneracy h hj hdeg :=
  coefficientJordanRestrictionOfImageEq_unique h hj (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)
    (image_range_coefficientProductEmbedding_of_pairDegeneracy h hj hdeg) S hS

theorem coefficientJordanRestrictionOfPairDegeneracy_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).symm (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a) = a ∧
      coefficientJordanRestrictionOfPairDegeneracy h hj hdeg ((coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).symm b) = b :=
  ⟨(coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).symm_apply_apply a,
    (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).apply_symm_apply b⟩

theorem coefficientJordanRestrictionOfPairDegeneracy_injective :
    Function.Injective (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg) :=
  (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).injective

theorem coefficientJordanRestrictionOfPairDegeneracy_surjective :
    Function.Surjective (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg) :=
  (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).surjective

theorem range_coefficientJordanRestrictionOfPairDegeneracy :
    Set.range (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfPairDegeneracy (a : A) :
    ‖coefficientJordanRestrictionOfPairDegeneracy h hj hdeg a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).norm_map a

include h hj hdeg in
/-- The original reduced assumptions supply an actual complex-linear
Jordan star isometry of the original algebras. -/
theorem exists_linearIsometryEquiv_map_star_map_mul_add_mul_of_pairDegeneracy :
    ∃ S : A ≃ₗᵢ[ℂ] B,
      (∀ a, S (star a) = star (S a)) ∧
        (∀ a b, S (a * b + b * a) = S a * S b + S b * S a) :=
  ⟨coefficientJordanRestrictionOfPairDegeneracy h hj hdeg,
    coefficientJordanRestrictionOfPairDegeneracy_star h hj hdeg,
    coefficientJordanRestrictionOfPairDegeneracy_mul_add_mul h hj hdeg⟩

include h hj hdeg in
/-- The same map viewed algebraically is the paper's Jordan star isomorphism. -/
theorem exists_linearEquiv_map_star_map_mul_add_mul_of_pairDegeneracy :
    ∃ S : A ≃ₗ[ℂ] B,
      (∀ a, S (star a) = star (S a)) ∧
        (∀ a b, S (a * b + b * a) = S a * S b + S b * S a) :=
  ⟨(coefficientJordanRestrictionOfPairDegeneracy h hj hdeg).toLinearEquiv,
    coefficientJordanRestrictionOfPairDegeneracy_star h hj hdeg,
    coefficientJordanRestrictionOfPairDegeneracy_mul_add_mul h hj hdeg⟩

end Reduced

section ComponentPairTop

variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (hp : NormedSpace.MaximalBirkhoffJamesFilter.PreservesComponentPairTop h)

/-- The literal paper two-point hypothesis supplies each fixed reduced local
implementation. No full second-closure premise is introduced. -/
def coefficientJordanRestrictionOfComponentPairTop : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfPairDegeneracy h hj (fun q =>
    preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
      h hj hp)

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfComponentPairTop (a : A) :
    (coefficientProductEmbedding (A := B)) (coefficientJordanRestrictionOfComponentPairTop h hj hp a) =
      coefficientProductJordanEquivOfPairDegeneracy h hj
        (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
          (coefficientComponentRepresentation q)
          (isIrreducible_coefficientComponentRepresentation q) h hj hp)
        ((coefficientProductEmbedding (A := A)) a) :=
  coefficientProductEmbedding_jordanRestrictionOfPairDegeneracy h hj
    (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj hp) a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfComponentPairTop_symm (b : B) :
    (coefficientProductEmbedding (A := A))
        ((coefficientJordanRestrictionOfComponentPairTop h hj hp).symm b) =
      (coefficientProductJordanEquivOfPairDegeneracy h hj
        (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
          (coefficientComponentRepresentation q)
          (isIrreducible_coefficientComponentRepresentation q) h hj hp)).symm
        ((coefficientProductEmbedding (A := B)) b) :=
  coefficientProductEmbedding_jordanRestrictionOfPairDegeneracy_symm h hj
    (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj hp) b

theorem coefficientJordanRestrictionOfComponentPairTop_star (a : A) :
    coefficientJordanRestrictionOfComponentPairTop h hj hp (star a) =
      star (coefficientJordanRestrictionOfComponentPairTop h hj hp a) :=
  coefficientJordanRestrictionOfPairDegeneracy_star h hj
    (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj hp) a

theorem coefficientJordanRestrictionOfComponentPairTop_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfComponentPairTop h hj hp (a * b + b * a) =
      coefficientJordanRestrictionOfComponentPairTop h hj hp a *
          coefficientJordanRestrictionOfComponentPairTop h hj hp b +
        coefficientJordanRestrictionOfComponentPairTop h hj hp b *
          coefficientJordanRestrictionOfComponentPairTop h hj hp a :=
  coefficientJordanRestrictionOfPairDegeneracy_mul_add_mul h hj
    (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj hp) a b

theorem coefficientJordanRestrictionOfComponentPairTop_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfComponentPairTop h hj hp).symm
        (coefficientJordanRestrictionOfComponentPairTop h hj hp a) = a ∧
      coefficientJordanRestrictionOfComponentPairTop h hj hp
        ((coefficientJordanRestrictionOfComponentPairTop h hj hp).symm b) = b :=
  ⟨(coefficientJordanRestrictionOfComponentPairTop h hj hp).symm_apply_apply a,
    (coefficientJordanRestrictionOfComponentPairTop h hj hp).apply_symm_apply b⟩

theorem coefficientJordanRestrictionOfComponentPairTop_injective :
    Function.Injective (coefficientJordanRestrictionOfComponentPairTop h hj hp) :=
  (coefficientJordanRestrictionOfComponentPairTop h hj hp).injective

theorem coefficientJordanRestrictionOfComponentPairTop_surjective :
    Function.Surjective (coefficientJordanRestrictionOfComponentPairTop h hj hp) :=
  (coefficientJordanRestrictionOfComponentPairTop h hj hp).surjective

theorem range_coefficientJordanRestrictionOfComponentPairTop :
    Set.range (coefficientJordanRestrictionOfComponentPairTop h hj hp) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientJordanRestrictionOfComponentPairTop h hj hp).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfComponentPairTop (a : A) :
    ‖coefficientJordanRestrictionOfComponentPairTop h hj hp a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfComponentPairTop h hj hp).norm_map a

theorem coefficientJordanRestrictionOfComponentPairTop_unique (S : A → B)
    (hS : ∀ a, (coefficientProductEmbedding (A := B)) (S a) =
      coefficientProductJordanEquivOfPairDegeneracy h hj
        (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
          (coefficientComponentRepresentation q)
          (isIrreducible_coefficientComponentRepresentation q) h hj hp)
        ((coefficientProductEmbedding (A := A)) a)) :
    S = coefficientJordanRestrictionOfComponentPairTop h hj hp :=
  coefficientJordanRestrictionOfPairDegeneracy_unique h hj
    (fun q => preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj hp) S hS

include h hj hp in
/-- Corollary 5.6 from precisely first closure and the original component-pair
top test. This is an isomorphism-class conclusion, not a prescribed lifting. -/
theorem exists_linearEquiv_map_star_map_mul_add_mul_of_isClosureEquiv_of_componentPairTop :
    ∃ S : A ≃ₗ[ℂ] B,
      (∀ a, S (star a) = star (S a)) ∧
        (∀ a b, S (a * b + b * a) = S a * S b + S b * S a) :=
  ⟨(coefficientJordanRestrictionOfComponentPairTop h hj hp).toLinearEquiv,
    coefficientJordanRestrictionOfComponentPairTop_star h hj hp,
    coefficientJordanRestrictionOfComponentPairTop_mul_add_mul h hj hp⟩

end ComponentPairTop

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
