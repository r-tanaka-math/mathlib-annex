/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicNormality
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductJordanSpectral

/-!
# Arbitrary normal Jordan homomorphisms on the actual coefficient products

The general homomorphism type has only linear, unital, star, and square
data. Its normality is continuity on the existing actual preduals. The
canonical fibers are nonzero by their existing irreducibility theorem;
this is proved locally, not added to the public assumptions.

The specified maximal-filter map gives the same previous Jordan map and
literal inverse. Separately, an arbitrary normal Jordan homomorphism
preserving q-closed projections sends the spectral family of each native
self-adjoint multiplier to q-closed projections. Turning that condition
into native multiplier membership remains the reverse-recognition step.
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
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]

local instance coefficientComponentHilbertNontrivial
    (q : CoefficientComponentIndex A) : Nontrivial (CoefficientComponentHilbert q) :=
  nontrivial_of_isNonzero (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q).1

/-- Arbitrary unital Jordan star homomorphisms between the actual atomic
operator products. This is not the type of a prescribed local realization. -/
abbrev CoefficientJordanStarHom (A : Type u) (B : Type v)
    [NonUnitalCStarAlgebra A] [Nontrivial A]
    [NonUnitalCStarAlgebra B] [Nontrivial B] :=
  JordanStarHom ℂ (CoefficientOperatorProduct A) (CoefficientOperatorProduct B)

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- Every coordinate self-adjointness condition has the same bundled value. -/
theorem isSelfAdjoint_coefficientOperatorProduct_iff (X : CoefficientOperatorProduct A) :
    IsSelfAdjoint X ↔ ∀ q, IsSelfAdjoint (X q) :=
  OperatorBoundedProduct.isSelfAdjoint_iff_forall X

/-- The actual normality condition is preserved by the literal inverse. -/
theorem isNormal_inverse_coefficientJordanStarHom (Phi : CoefficientJordanStarHom A B)
    (hPhi : Phi.IsNormal) (hbij : Function.Bijective Phi) : (Phi.inverse hbij).IsNormal :=
  hPhi.inverse hbij

/-- A generic homomorphism transports the actual closed-set kernel formula. -/
theorem coefficientJordanStarHom_closedSpectralProjection (Phi : CoefficientJordanStarHom A B)
    (hPhi : Phi.IsNormal) (X : CoefficientOperatorProduct A)
    (hX : ∀ q, IsSelfAdjoint (X q)) (F : Set ℝ) :
    Phi (OperatorBoundedProduct.closedSpectralProjection X F) =
      OperatorBoundedProduct.closedSpectralProjection (Phi X) F :=
  Phi.map_closedSpectralProjection hPhi X
    ((isSelfAdjoint_coefficientOperatorProduct_iff X).mpr hX) F

/-- This is the spectral part of generic descent (a), for arbitrary `Phi`.
It neither assumes nor asserts the reverse multiplier-recognition theorem. -/
theorem isQClosedProjection_closedSpectralProjection_map_multiplier
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hclosed : ∀ P : CoefficientOperatorProduct A,
      IsQClosedProjection P → IsQClosedProjection (Phi P))
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m)
    (F : Set ℝ) (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (Phi ((coefficientMultiplierEmbedding (A := A)) m)) F) := by
  rw [← Phi.map_closedSpectralProjection hPhi _ (hm.map (coefficientMultiplierEmbedding (A := A))) F]
  exact hclosed _ (isQClosedProjection_closedSpectralProjection_multiplier m hm F hF)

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

/-- The original same-h Jordan map, now as the generic homomorphism input. -/
def coefficientProductJordanHom : CoefficientJordanStarHom A B :=
  OperatorBoundedProduct.jordanHom (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj)
    (fun q => (d q).leftImplementer)

@[simp]
theorem coefficientProductJordanHom_apply (X : CoefficientOperatorProduct A) :
    coefficientProductJordanHom h hj d X = coefficientProductJordanEquiv h hj d X := rfl

theorem coefficientProductJordanHom_bijective :
    Function.Bijective (coefficientProductJordanHom h hj d) :=
  (coefficientProductJordanEquiv h hj d).bijective

/-- Exact inverse values, with no new local choices. -/
theorem coefficientProductJordanHom_inverse_apply (Y : CoefficientOperatorProduct B) :
    (coefficientProductJordanHom h hj d).inverse (coefficientProductJordanHom_bijective h hj d) Y =
      (coefficientProductJordanEquiv h hj d).symm Y :=
  OperatorBoundedProduct.jordanHom_inverse_apply (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) Y

theorem coefficientProductJordanHom_isNormal :
    (coefficientProductJordanHom h hj d).IsNormal :=
  OperatorBoundedProduct.jordanHom_isNormal (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (K := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer)

theorem coefficientProductJordanHom_inverse_isNormal :
    ((coefficientProductJordanHom h hj d).inverse
      (coefficientProductJordanHom_bijective h hj d)).IsNormal :=
  (coefficientProductJordanHom_isNormal h hj d).inverse
    (coefficientProductJordanHom_bijective h hj d)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
