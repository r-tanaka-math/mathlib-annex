/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierSpectral

/-!
# Closed-set kernel-support formulas for the specified coefficient Jordan map

The same first local implementers, the same component permutation and the
literal inverse are used throughout. The q-closed predicate is the existing
Akemann-image predicate. The final multiplier consequence is only the
forward closed-set condition for the image of an actual native multiplier;
no target multiplier or original-algebra descent is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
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

/-- Forward CFC-kernel value for the same coefficient product map. -/
theorem coefficientProductJordanEquiv_functionalKernelProjection
    (f : ℝ → ℝ) (hf : Continuous f) (X : CoefficientOperatorProduct A)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    coefficientProductJordanEquiv h hj d (OperatorBoundedProduct.functionalKernelProjection f X) =
      OperatorBoundedProduct.functionalKernelProjection f (coefficientProductJordanEquiv h hj d X) :=
  OperatorBoundedProduct.jordanEquiv_functionalKernelProjection _ _ f hf X hX

/-- Reverse CFC-kernel value uses `.symm` of that same map. -/
theorem coefficientProductJordanEquiv_symm_functionalKernelProjection
    (f : ℝ → ℝ) (hf : Continuous f) (Y : CoefficientOperatorProduct B)
    (hY : ∀ j, IsSelfAdjoint (Y j)) :
    (coefficientProductJordanEquiv h hj d).symm
        (OperatorBoundedProduct.functionalKernelProjection f Y) =
      OperatorBoundedProduct.functionalKernelProjection f
        ((coefficientProductJordanEquiv h hj d).symm Y) :=
  OperatorBoundedProduct.jordanEquiv_symm_functionalKernelProjection _ _ f hf Y hY

/-- The actual closed-set formula is transported, including the empty set. -/
theorem coefficientProductJordanEquiv_closedSpectralProjection
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) (F : Set ℝ) :
    coefficientProductJordanEquiv h hj d (OperatorBoundedProduct.closedSpectralProjection X F) =
      OperatorBoundedProduct.closedSpectralProjection (coefficientProductJordanEquiv h hj d X) F :=
  OperatorBoundedProduct.jordanEquiv_closedSpectralProjection _ _ X hX F

theorem coefficientProductJordanEquiv_symm_closedSpectralProjection
    (Y : CoefficientOperatorProduct B) (hY : ∀ j, IsSelfAdjoint (Y j)) (F : Set ℝ) :
    (coefficientProductJordanEquiv h hj d).symm
        (OperatorBoundedProduct.closedSpectralProjection Y F) =
      OperatorBoundedProduct.closedSpectralProjection ((coefficientProductJordanEquiv h hj d).symm Y) F :=
  OperatorBoundedProduct.jordanEquiv_symm_closedSpectralProjection _ _ Y hY F

/-- Reflection as well as preservation uses the actual q-closed predicate. -/
theorem isQClosedProjection_closedSpectralProjection_jordanEquiv_iff
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) (F : Set ℝ) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (coefficientProductJordanEquiv h hj d X) F) ↔
        IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F) := by
  rw [← coefficientProductJordanEquiv_closedSpectralProjection h hj d X hX F,
    isQClosedProjection_coefficientProductJordanEquiv_iff]

/-- All actual closed sets, rather than one selected set, use the same map. -/
theorem all_closedSpectralProjections_qClosed_jordanEquiv_iff
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) :
    (∀ F : Set ℝ, IsClosed F → IsQClosedProjection
      (OperatorBoundedProduct.closedSpectralProjection (coefficientProductJordanEquiv h hj d X) F)) ↔
    (∀ F : Set ℝ, IsClosed F → IsQClosedProjection
      (OperatorBoundedProduct.closedSpectralProjection X F)) := by
  constructor
  · intro hF F hclosed
    exact (isQClosedProjection_closedSpectralProjection_jordanEquiv_iff h hj d X hX F).mp
      (hF F hclosed)
  · intro hF F hclosed
    exact (isQClosedProjection_closedSpectralProjection_jordanEquiv_iff h hj d X hX F).mpr
      (hF F hclosed)

/-- Original full hypotheses supply the local maps in this forward formula. -/
theorem coefficientProductJordanEquivOfPreservesClosures_closedSpectralProjection
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) (F : Set ℝ) :
    coefficientProductJordanEquivOfPreservesClosures h hh
        (OperatorBoundedProduct.closedSpectralProjection X F) =
      OperatorBoundedProduct.closedSpectralProjection
        (coefficientProductJordanEquivOfPreservesClosures h hh X) F :=
  coefficientProductJordanEquiv_closedSpectralProjection h hh.1
    (coefficientComponentLocalImplementation h hh) X hX F

/-- The full original supplier uses the literal inverse, without a second choice. -/
theorem coefficientProductJordanEquivOfPreservesClosures_symm_closedSpectralProjection
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (Y : CoefficientOperatorProduct B) (hY : ∀ j, IsSelfAdjoint (Y j)) (F : Set ℝ) :
    (coefficientProductJordanEquivOfPreservesClosures h hh).symm
        (OperatorBoundedProduct.closedSpectralProjection Y F) =
      OperatorBoundedProduct.closedSpectralProjection
        ((coefficientProductJordanEquivOfPreservesClosures h hh).symm Y) F :=
  coefficientProductJordanEquiv_symm_closedSpectralProjection h hh.1
    (coefficientComponentLocalImplementation h hh) Y hY F

theorem coefficientProductJordanEquivOfPairDegeneracy_closedSpectralProjection
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h)
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i)) (F : Set ℝ) :
    coefficientProductJordanEquivOfPairDegeneracy h hj hdeg
        (OperatorBoundedProduct.closedSpectralProjection X F) =
      OperatorBoundedProduct.closedSpectralProjection
        (coefficientProductJordanEquivOfPairDegeneracy h hj hdeg X) F :=
  coefficientProductJordanEquiv_closedSpectralProjection h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) X hX F

theorem coefficientProductJordanEquivOfPairDegeneracy_symm_closedSpectralProjection
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h)
    (Y : CoefficientOperatorProduct B) (hY : ∀ j, IsSelfAdjoint (Y j)) (F : Set ℝ) :
    (coefficientProductJordanEquivOfPairDegeneracy h hj hdeg).symm
        (OperatorBoundedProduct.closedSpectralProjection Y F) =
      OperatorBoundedProduct.closedSpectralProjection
        ((coefficientProductJordanEquivOfPairDegeneracy h hj hdeg).symm Y) F :=
  coefficientProductJordanEquiv_symm_closedSpectralProjection h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) Y hY F

/-- This is the forward closed-set condition on the image of a native
multiplier. It does not conclude that this image is a target multiplier. -/
theorem isQClosedProjection_closedSpectralProjection_jordan_multiplier
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) (F : Set ℝ) (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (coefficientProductJordanEquiv h hj d ((coefficientMultiplierEmbedding (A := A)) m)) F) := by
  have hX : ∀ i, IsSelfAdjoint ((coefficientMultiplierEmbedding (A := A)) m i) := by
    intro i
    exact (hm.map (coefficientMultiplierEmbedding (A := A))).map
      (OperatorBoundedProduct.coordinateEvaluation i)
  exact (isQClosedProjection_closedSpectralProjection_jordanEquiv_iff h hj d _ hX F).mpr
    (isQClosedProjection_closedSpectralProjection_multiplier m hm F hF)

/-- Full original assumptions supply the preceding same-map conclusion. -/
theorem isQClosedProjection_closedSpectralProjection_jordan_multiplier_of_preservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) (F : Set ℝ) (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (coefficientProductJordanEquivOfPreservesClosures h hh ((coefficientMultiplierEmbedding (A := A)) m)) F) :=
  isQClosedProjection_closedSpectralProjection_jordan_multiplier h hh.1
    (coefficientComponentLocalImplementation h hh) m hm F hF

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
