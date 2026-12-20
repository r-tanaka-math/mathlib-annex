/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.NormalJordanMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanDescent

/-!
# The actual multiplier and original ranges of the specified Jordan map

The same `J` and its literal inverse preserve q-closed projections. General
normal Jordan descent therefore gives equality of their full native
multiplier ranges. The already proved generic original recovery then
supplies the original-algebra image equality, and the existing restriction
uses these exact values. No extra range hypothesis is accepted from the
caller.

General spectral multiplier recognition is supplied through the proved
`NormalJordanMultiplier` theorem.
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
variable [NonUnitalCStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- Equality of the full native multiplier images of the existing `J`. -/
theorem image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv :
    coefficientProductJordanEquiv h hj d ''
        Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)) := by
  change coefficientProductJordanHom h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
    Set.range (coefficientMultiplierEmbedding (A := B))
  apply image_range_coefficientMultiplierEmbedding_eq_of_normal_jordan_of_isQClosedProjection
    (coefficientProductJordanHom h hj d) (coefficientProductJordanHom_isNormal h hj d)
    (coefficientProductJordanHom_bijective h hj d)
  · intro P hP
    exact (isQClosedProjection_coefficientProductJordanEquiv_iff h hj d P).mpr hP
  · intro Q hQ
    rw [coefficientProductJordanHom_inverse_apply]
    exact (isQClosedProjection_coefficientProductJordanEquiv_symm_iff h hj d Q).mpr hQ

/-- The reverse image equality uses the literal `.symm` of that `J`. -/
theorem image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv_symm :
    (coefficientProductJordanEquiv h hj d).symm ''
        Set.range (coefficientMultiplierEmbedding (A := B)) =
      Set.range (coefficientMultiplierEmbedding (A := A)) := by
  have hM := image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv h hj d
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hY' : Y ∈ coefficientProductJordanEquiv h hj d ''
        Set.range (coefficientMultiplierEmbedding (A := A)) := by
      rw [hM]
      exact hY
    obtain ⟨Z, hZ, rfl⟩ := hY'
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hZ
  · intro hX
    refine ⟨coefficientProductJordanEquiv h hj d X, ?_,
      (coefficientProductJordanEquiv h hj d).symm_apply_apply X⟩
    rw [← hM]
    exact ⟨X, hX, rfl⟩

/-- Generic recovery (b) now gives the actual original image equality. -/
theorem image_range_coefficientProductEmbedding_coefficientProductJordanEquiv :
    coefficientProductJordanEquiv h hj d ''
        Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) :=
  image_range_coefficientProductEmbedding_jordanEquiv_of_multiplier_image_eq h hj d
    (image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv h hj d)

/-- The original reverse image is taken by the literal same `.symm`. -/
theorem image_range_coefficientProductEmbedding_coefficientProductJordanEquiv_symm :
    (coefficientProductJordanEquiv h hj d).symm ''
        Set.range (coefficientProductEmbedding (A := B)) =
      Set.range (coefficientProductEmbedding (A := A)) := by
  have hR := image_range_coefficientProductEmbedding_coefficientProductJordanEquiv h hj d
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hY' : Y ∈ coefficientProductJordanEquiv h hj d ''
        Set.range (coefficientProductEmbedding (A := A)) := by
      rw [hR]
      exact hY
    obtain ⟨Z, hZ, rfl⟩ := hY'
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hZ
  · intro hX
    refine ⟨coefficientProductJordanEquiv h hj d X, ?_,
      (coefficientProductJordanEquiv h hj d).symm_apply_apply X⟩
    rw [← hR]
    exact ⟨X, hX, rfl⟩

/-- The original algebra equivalence is the existing restriction with the
proved image equality. The caller supplies no multiplier or original range
recognition assumption. -/
def coefficientJordanRestriction : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfMultiplierImageEq h hj d
    (image_range_coefficientMultiplierEmbedding_coefficientProductJordanEquiv h hj d)

@[simp]
theorem coefficientProductEmbedding_coefficientJordanRestriction (a : A) :
    (coefficientProductEmbedding (A := B)) (coefficientJordanRestriction h hj d a) =
      coefficientProductJordanEquiv h hj d ((coefficientProductEmbedding (A := A)) a) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq h hj d _ a

@[simp]
theorem coefficientProductEmbedding_coefficientJordanRestriction_symm (b : B) :
    (coefficientProductEmbedding (A := A)) ((coefficientJordanRestriction h hj d).symm b) =
      (coefficientProductJordanEquiv h hj d).symm ((coefficientProductEmbedding (A := B)) b) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq_symm h hj d _ b

theorem coefficientJordanRestriction_star (a : A) :
    coefficientJordanRestriction h hj d (star a) =
      star (coefficientJordanRestriction h hj d a) :=
  coefficientJordanRestrictionOfMultiplierImageEq_star h hj d _ a

theorem coefficientJordanRestriction_mul_add_mul (a b : A) :
    coefficientJordanRestriction h hj d (a * b + b * a) =
      coefficientJordanRestriction h hj d a * coefficientJordanRestriction h hj d b +
        coefficientJordanRestriction h hj d b * coefficientJordanRestriction h hj d a :=
  coefficientJordanRestrictionOfMultiplierImageEq_mul_add_mul h hj d _ a b

/-- Uniqueness is about the specified ambient values, not uniqueness among
all Jordan equivalences between the two algebras. -/
theorem coefficientJordanRestriction_unique (S : A → B)
    (hS : ∀ a, (coefficientProductEmbedding (A := B)) (S a) =
      coefficientProductJordanEquiv h hj d ((coefficientProductEmbedding (A := A)) a)) :
    S = coefficientJordanRestriction h hj d :=
  coefficientJordanRestrictionOfImageEq_unique h hj d
    (image_range_coefficientProductEmbedding_coefficientProductJordanEquiv h hj d) S hS

theorem coefficientJordanRestriction_inverse (a : A) (b : B) :
    (coefficientJordanRestriction h hj d).symm (coefficientJordanRestriction h hj d a) = a ∧
      coefficientJordanRestriction h hj d ((coefficientJordanRestriction h hj d).symm b) = b :=
  ⟨(coefficientJordanRestriction h hj d).symm_apply_apply a,
    (coefficientJordanRestriction h hj d).apply_symm_apply b⟩

theorem coefficientJordanRestriction_injective :
    Function.Injective (coefficientJordanRestriction h hj d) :=
  (coefficientJordanRestriction h hj d).injective

theorem coefficientJordanRestriction_surjective :
    Function.Surjective (coefficientJordanRestriction h hj d) :=
  (coefficientJordanRestriction h hj d).surjective

theorem range_coefficientJordanRestriction :
    Set.range (coefficientJordanRestriction h hj d) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientJordanRestriction h hj d).surjective

@[simp]
theorem norm_coefficientJordanRestriction (a : A) :
    ‖coefficientJordanRestriction h hj d a‖ = ‖a‖ :=
  (coefficientJordanRestriction h hj d).norm_map a

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
