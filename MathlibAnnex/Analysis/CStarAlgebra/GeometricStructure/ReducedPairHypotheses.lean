/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ComponentPairTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveReducedLifting

/-!
# The original component-pair hypothesis supplies the reduced local relation

The first-closure component is the actual coefficient family of every
irreducible representation. Thus the paper's top test on pairs in nontrivial
components supplies the existing reduced coefficient predicate. The existing
adapter treats singleton components separately, retaining the complex
one-dimensional raw-empty exception.

These proofs are independent of general multiplier recognition and make
no assertion that the prescribed map preserves all second closures.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w
variable {A : Type u} {B : Type v} {H : Type w}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual coefficient pairs are points in the same actual first component. -/
theorem pair_meetClosure_eq_univ_iff_of_preservesComponentPairTop
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hp : NormedSpace.MaximalBirkhoffJamesFilter.PreservesComponentPairTop h)
    (hn : (coefficientMaximalBirkhoffJamesFilterFamily pi hpi).Nontrivial)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A)
    (hU : U ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi)
    (V : NormedSpace.MaximalBirkhoffJamesFilter ℂ A)
    (hV : V ∈ coefficientMaximalBirkhoffJamesFilterFamily pi hpi) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A {U, V} = Set.univ ↔
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B {h U, h V} = Set.univ := by
  obtain ⟨xi, eta, hxi, heta, rfl⟩ := hU
  have hc := component_coefficientMaximalBirkhoffJamesFilter_eq_family pi hpi xi eta hxi heta
  apply hp (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta)
  · rw [hc]
    exact hn
  · rw [hc]
    exact hV

/-- The original reduced hypotheses supply the existing coefficient predicate
on every representation, with singleton cases handled by the proved adapter. -/
theorem preservesCoefficientPairDegeneracy_of_preservesComponentPairTop
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hp : NormedSpace.MaximalBirkhoffJamesFilter.PreservesComponentPairTop h) :
    PreservesCoefficientPairDegeneracy pi hpi h :=
  preservesCoefficientPairDegeneracy_of_isClosureEquiv_of_pair_meetClosure_eq_univ
    pi hpi h hj (pair_meetClosure_eq_univ_iff_of_preservesComponentPairTop pi hpi h hp)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
