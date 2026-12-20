/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterCoordinates

set_option autoImplicit false

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z

/-- Actual coefficient maximal filters at which the bounded operator has a
vanishing coefficient, with Lean's conjugate-first inner-product convention. -/
def coefficientKernelProfile
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (X : H →L[ℂ] H) :
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ A) :=
  {U | ∃ (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1),
    pi.coefficientMaximalBirkhoffJamesFilter hpi xi eta hxi heta = U ∧
      inner ℂ eta (X xi) = 0}

/-- Proof data implementing the specified component action on all operator
coefficient zero profiles. This structure does not assert its own existence.
The inverse used downstream is exactly `operatorEquiv.symm` and `h.symm`. -/
structure CoefficientKernelTransport
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H : Type w} {K : Type z}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) where
  operatorEquiv : (H →L[ℂ] H) ≃ (K →L[ℂ] K)
  conjugatesScalars : Bool
  map_add : ∀ X Y, operatorEquiv (X + Y) = operatorEquiv X + operatorEquiv Y
  map_smul : ∀ (c : ℂ) X,
    operatorEquiv (c • X) =
      (if conjugatesScalars then star c else c) • operatorEquiv X
  norm_map : ∀ X, ‖operatorEquiv X‖ = ‖X‖
  image_coefficientKernelProfile : ∀ X,
    h '' coefficientKernelProfile pi hpi X =
      coefficientKernelProfile rho hrho (operatorEquiv X)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
