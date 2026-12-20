/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealQClosed
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralPullback

/-!
# The q-closed spectral hypothesis under continuous scalar operations

These are consequences of the proved actual kernel pullback. They do
not use inverse multiplier recognition. In particular the hypothesis for
`X * X` is obtained from that for the same `X`, before applying the
quadratic multiplier criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

theorem isQClosedProjection_closedSpectralProjection_componentCFC
    (g : ℝ → ℝ) (hg : Continuous g) (X : CoefficientOperatorProduct A)
    (hX : IsSelfAdjoint X)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (OperatorBoundedProduct.componentCFC g hg X) F) := by
  have he := OperatorBoundedProduct.closedSpectralProjection_componentCFC g hg X
    (fun i => hX.map (OperatorBoundedProduct.coordinateEvaluation i)) hF
  exact (congrArg (IsQClosedProjection (A := A)) he).mpr <| hq (g ⁻¹' F) (hF.preimage hg)

theorem isQClosedProjection_closedSpectralProjection_mul_self
    (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection (X * X) F) := by
  have he := OperatorBoundedProduct.closedSpectralProjection_mul_self X
    (fun i => hX.map (OperatorBoundedProduct.coordinateEvaluation i)) hF
  exact (congrArg (IsQClosedProjection (A := A)) he).mpr <| hq ((fun t : ℝ => t * t) ⁻¹' F) (hF.preimage (by fun_prop))

theorem isQClosedProjection_closedSpectralProjection_neg
    (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection (-X) F) := by
  have he := OperatorBoundedProduct.closedSpectralProjection_neg X
    (fun i => hX.map (OperatorBoundedProduct.coordinateEvaluation i)) hF
  exact (congrArg (IsQClosedProjection (A := A)) he).mpr <| hq ((fun t : ℝ => -t) ⁻¹' F) (hF.preimage (by fun_prop))

theorem isQClosedProjection_closedSpectralProjection_add_const
    (r : ℝ) (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (X + r • OperatorBoundedProduct.identity (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) F) := by
  have he := OperatorBoundedProduct.closedSpectralProjection_add_const r X
    (fun i => hX.map (OperatorBoundedProduct.coordinateEvaluation i)) hF
  exact (congrArg (IsQClosedProjection (A := A)) he).mpr <| hq ((fun t : ℝ => t + r) ⁻¹' F) (hF.preimage (by fun_prop))

theorem isQClosedProjection_closedSpectralProjection_const_sub
    (r : ℝ) (X : CoefficientOperatorProduct A) (hX : IsSelfAdjoint X)
    (hq : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection
      (r • OperatorBoundedProduct.identity (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) - X) F) := by
  have he := OperatorBoundedProduct.closedSpectralProjection_const_sub r X
    (fun i => hX.map (OperatorBoundedProduct.coordinateEvaluation i)) hF
  exact (congrArg (IsQClosedProjection (A := A)) he).mpr <| hq ((fun t : ℝ => r - t) ⁻¹' F) (hF.preimage (by fun_prop))

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
