/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveKernelLifting

/-!
# The second raw closure recovered from a coefficient transport

The conditional primitive theorem needs the first raw closure and a proved
coefficient transport datum. Its BJ lifting recovers preservation of both raw
closures by the same prescribed maximal-filter equivalence. This is the
descent step for the reduced criterion; existence of reduced transport data
remains a separate supplier theorem.
-/

set_option autoImplicit false

universe u v w z

namespace NormedSpace.MaximalBirkhoffJamesFilter

/-- A proved coefficient transport and first-closure preservation recover the
second raw closure through the BJ lifting of the same equivalence. -/
theorem preservesClosures_of_coefficientKernelTransport
    {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [Nontrivial A]
    [NonUnitalCStarAlgebra B] [Nontrivial B]
    {H : Type w} {K : Type z}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (rho : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation B K)
    (hrho : rho.IsIrreducible)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
    (d : MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.CoefficientKernelTransport
      pi hpi rho hrho h) :
    PreservesClosures h := by
  obtain ⟨_, S, _, _, _, _, _, hBJ, _⟩ :=
    exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective rho hrho h hh d
  exact hBJ.preservesClosures

end NormedSpace.MaximalBirkhoffJamesFilter
