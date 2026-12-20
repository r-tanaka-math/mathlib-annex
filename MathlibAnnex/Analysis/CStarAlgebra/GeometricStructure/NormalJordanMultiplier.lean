/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.SpectralMultiplierRecognition
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanHom
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierRangeSelfAdjoint

/-!
# Multiplier range transport by an arbitrary normal Jordan homomorphism

This is the generic forward descent statement, with no bijectivity,
isometry, local implementation, or original-range assumption. The proof
uses general self-adjoint spectral recognition on the target, followed by
the existing real/imaginary decomposition of the actual multiplier range.

The general recognition import contains the actual proof from positive
spectral sandwiches and the quadratic multiplier criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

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

local instance coefficientHilbertNontrivial
    (q : CoefficientComponentIndex A) : Nontrivial (CoefficientComponentHilbert q) :=
  nontrivial_of_isNonzero (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q).1

/-- A self-adjoint native multiplier has an actual native image under an
arbitrary normal Jordan map preserving q-closed projections. -/
theorem map_multiplier_mem_range_of_normal_jordan_of_isQClosedProjection_of_isSelfAdjoint
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hq : ∀ P : CoefficientOperatorProduct A,
      IsQClosedProjection P → IsQClosedProjection (Phi P))
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) :
    Phi ((coefficientMultiplierEmbedding (A := A)) m) ∈
      Set.range (coefficientMultiplierEmbedding (A := B)) := by
  apply mem_range_coefficientMultiplierEmbedding_of_isQClosedProjection_closedSpectralProjection
  · exact (isSelfAdjoint_coefficientOperatorProduct_iff _).mp
      (Phi.map_isSelfAdjoint (hm.map (coefficientMultiplierEmbedding (A := A))))
  · intro F hF
    exact isQClosedProjection_closedSpectralProjection_map_multiplier Phi hPhi hq m hm F hF

/-- Lemma 5.4(a) for arbitrary normal unital Jordan star homomorphisms.
All complex multiplier values follow from the self-adjoint statement. -/
theorem image_range_coefficientMultiplierEmbedding_subset_of_normal_jordan_of_isQClosedProjection
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hq : ∀ P : CoefficientOperatorProduct A,
      IsQClosedProjection P → IsQClosedProjection (Phi P)) :
    Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) ⊆
      Set.range (coefficientMultiplierEmbedding (A := B)) :=
  image_multiplier_range_subset_of_selfAdjoint Phi.toLinearMap
    (map_multiplier_mem_range_of_normal_jordan_of_isQClosedProjection_of_isSelfAdjoint
      Phi hPhi hq)

/-- The image inclusion supplies an actual target multiplier at every
source multiplier value. No inverse or uniqueness is needed for this step. -/
theorem exists_multiplier_map_eq_of_normal_jordan_of_isQClosedProjection
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hq : ∀ P : CoefficientOperatorProduct A,
      IsQClosedProjection P → IsQClosedProjection (Phi P))
    (m : DoubleCentralizer ℂ A) :
    ∃ n : DoubleCentralizer ℂ B,
      (coefficientMultiplierEmbedding (A := B)) n = Phi ((coefficientMultiplierEmbedding (A := A)) m) :=
  image_range_coefficientMultiplierEmbedding_subset_of_normal_jordan_of_isQClosedProjection
    Phi hPhi hq ⟨(coefficientMultiplierEmbedding (A := A)) m, ⟨m, rfl⟩, rfl⟩

/-- For one bijective map, q-closed preservation in both directions gives
full multiplier image equality using the literal algebraic inverse. -/
theorem image_range_coefficientMultiplierEmbedding_eq_of_normal_jordan_of_isQClosedProjection
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hq : ∀ P : CoefficientOperatorProduct A,
      IsQClosedProjection P → IsQClosedProjection (Phi P))
    (hqi : ∀ Q : CoefficientOperatorProduct B,
      IsQClosedProjection Q → IsQClosedProjection (Phi.inverse hbij Q)) :
    Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)) := by
  apply Set.Subset.antisymm
    (image_range_coefficientMultiplierEmbedding_subset_of_normal_jordan_of_isQClosedProjection
      Phi hPhi hq)
  intro Y hY
  have hinv :=
    image_range_coefficientMultiplierEmbedding_subset_of_normal_jordan_of_isQClosedProjection
      (Phi.inverse hbij) (isNormal_inverse_coefficientJordanStarHom Phi hPhi hbij) hqi
  exact ⟨Phi.inverse hbij Y, hinv ⟨Y, hY, rfl⟩, Phi.apply_inverse hbij Y⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
