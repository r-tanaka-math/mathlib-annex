/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierKernelHull
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealQClosed
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.FunctionalCalculus
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectral

/-!
# Actual multiplier kernels have q-closed support complements

The kernel projection of a represented native multiplier is recovered from
the hull of its actual original-algebra right-action range. For continuous
real functions this gives the same projection computed by coordinate CFC.
In particular it proves the forward q-closed statement for the explicit
closed-set kernel-support formula, with its separate empty-set value.

No converse multiplier characterization or full Borel functional calculus
is asserted in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The independently constructed orthogonal kernel projection is the
actual q-closed projection of the original right-action range ideal. -/
theorem qClosedProjection_multiplierRange_eq_kernelProjection (m : DoubleCentralizer ℂ A) :
    m.rangeClosedLeftIdeal.qClosedProjection =
      OperatorBoundedProduct.kernelProjection ((coefficientMultiplierEmbedding (A := A)) m) := by
  apply eq_of_forall_coefficientRayProjection_le_iff
    m.rangeClosedLeftIdeal.isQClosedProjection_qClosedProjection.isStarProjection
    (OperatorBoundedProduct.isStarProjection_kernelProjection _)
  intro i p
  have hs : (pureStateProjectionSection (A := A)) m.rangeClosedLeftIdeal.qClosedProjection =
      (pureStateProjectionSection (A := A)) (OperatorBoundedProduct.kernelProjection
        ((coefficientMultiplierEmbedding (A := A)) m)) := by
    rw [← m.rangeClosedLeftIdeal.pureStateHull_eq_projectionSection_qClosedProjection,
      pureStateHull_multiplierRange_eq_kernelProjectionSection]
  simpa only [pureStateOfCoordinates_mem_projectionSection] using
    (Set.ext_iff.mp hs (pureStateOfCoordinates ⟨i, p⟩))

theorem isQClosedProjection_kernelProjection_multiplier (m : DoubleCentralizer ℂ A) :
    IsQClosedProjection (OperatorBoundedProduct.kernelProjection
      ((coefficientMultiplierEmbedding (A := A)) m)) := by
  rw [← qClosedProjection_multiplierRange_eq_kernelProjection]
  exact m.rangeClosedLeftIdeal.isQClosedProjection_qClosedProjection

/-- The CFC kernel is the kernel of the same native multiplier `f(m)`. -/
theorem functionalKernelProjection_coefficientMultiplierEmbedding
    (f : ℝ → ℝ) (hf : Continuous f) (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) :
    OperatorBoundedProduct.functionalKernelProjection f ((coefficientMultiplierEmbedding (A := A)) m) =
      OperatorBoundedProduct.kernelProjection ((coefficientMultiplierEmbedding (A := A)) (cfc f m)) := by
  apply lp.ext
  funext i
  simp only [OperatorBoundedProduct.functionalKernelProjection_apply,
    OperatorBoundedProduct.kernelProjection_apply, coefficientMultiplierEmbedding_apply,
    multiplierExtension_cfc _ _ f hf m hm]

/-- No additional closed-lift witness is assumed: the previous actual
range ideal supplies it for every continuous functional-calculus kernel. -/
theorem isQClosedProjection_functionalKernelProjection_multiplier
    (f : ℝ → ℝ) (hf : Continuous f) (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) :
    IsQClosedProjection (OperatorBoundedProduct.functionalKernelProjection f
      ((coefficientMultiplierEmbedding (A := A)) m)) := by
  rw [functionalKernelProjection_coefficientMultiplierEmbedding f hf m hm]
  exact isQClosedProjection_kernelProjection_multiplier (cfc f m)

/-- The forward closed-set statement for the actual kernel-support formula.
The closedness hypothesis fixes its intended spectral-set interpretation;
the construction itself also applies to nonclosed sets via their closure. -/
theorem isQClosedProjection_closedSpectralProjection_multiplier
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m)
    (F : Set ℝ) (_hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      ((coefficientMultiplierEmbedding (A := A)) m) F) := by
  by_cases hF : F.Nonempty
  · rw [OperatorBoundedProduct.closedSpectralProjection_eq_functionalKernelProjection _ hF]
    exact isQClosedProjection_functionalKernelProjection_multiplier
      (fun t => Metric.infDist t F) (Metric.continuous_infDist_pt F) m hm
  · simp only [OperatorBoundedProduct.closedSpectralProjection, hF, ↓reduceIte]
    exact isQClosedProjection_zero

/-- The closed empty set gives zero even though `infDist` itself uses zero
for the empty set. This is separate from the raw meet-closure exception. -/
theorem closedSpectralProjection_multiplier_empty (m : DoubleCentralizer ℂ A) :
    OperatorBoundedProduct.closedSpectralProjection ((coefficientMultiplierEmbedding (A := A)) m) ∅ = 0 :=
  OperatorBoundedProduct.closedSpectralProjection_empty _

/-- An original element is evaluated through the same original embedding. -/
theorem closedSpectralProjection_coefficientMultiplierEmbedding_coeHom
    (a : A) (F : Set ℝ) :
    OperatorBoundedProduct.closedSpectralProjection
      ((coefficientMultiplierEmbedding (A := A)) (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a)) F =
      OperatorBoundedProduct.closedSpectralProjection ((coefficientProductEmbedding (A := A)) a) F := by
  rw [coefficientMultiplierEmbedding_coeHom]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
