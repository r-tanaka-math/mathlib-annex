/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientLocalImplementation
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateCoordinates
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveReducedLifting

/-!
# Realizations on the actual selected coefficient components

The choices below retain both actual Hilbert-space maps. Both the full and
reduced entrances use the component equivalence of the same given maximal-
filter map. A reverse realization is obtained by `.symm` on this data, without
choosing an unrelated witness for the inverse maximal-filter map.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]

/-- Retain the actual `U,V`, type, and orientation supplied from the full
closure hypotheses on every actual coefficient component. -/
def coefficientComponentLocalImplementation
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
    (q : CoefficientComponentIndex A) :
    CoefficientLocalImplementation
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q)
      (coefficientComponentRepresentation (coefficientComponentEquiv h hh.1 q))
      (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hh.1 q)) h :=
  Classical.choice (nonempty_coefficientLocalImplementation_iff.mpr
    (hasCoefficientLocalForm_on_coefficientComponents h hh q))

/-- The reduced entrance uses only raw join and the stated actual
coefficient-pair degeneracy in each component. -/
def coefficientComponentLocalImplementationOfPairDegeneracy
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h)
    (q : CoefficientComponentIndex A) :
    CoefficientLocalImplementation
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q)
      (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
      (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h :=
  Classical.choice (nonempty_coefficientLocalImplementation_iff.mpr
    (hasCoefficientLocalForm_of_pairDegeneracy_of_image_family_eq
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q)
      (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
      (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
      h hj (hdeg q) (image_selected_cyclic_coefficient_family h hj q)))

/-- Literal nontrivial-component meet-top preservation supplies the reduced
realizations, including singleton components through the explicit adapter. -/
def coefficientComponentLocalImplementationOfPairMeet
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
    (hj : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
    (hpair : ∀ q : CoefficientComponentIndex A,
      (coefficientMaximalBirkhoffJamesFilterFamily (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q)).Nontrivial →
      ∀ U ∈ coefficientMaximalBirkhoffJamesFilterFamily (coefficientComponentRepresentation q)
          (isIrreducible_coefficientComponentRepresentation q),
        ∀ V ∈ coefficientMaximalBirkhoffJamesFilterFamily (coefficientComponentRepresentation q)
            (isIrreducible_coefficientComponentRepresentation q),
          (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ A {U, V} = Set.univ ↔
            NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ B {h U, h V} = Set.univ))
    (q : CoefficientComponentIndex A) :
    CoefficientLocalImplementation
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q)
      (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
      (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h :=
  coefficientComponentLocalImplementationOfPairDegeneracy h hj
    (fun q => preservesCoefficientPairDegeneracy_of_isClosureEquiv_of_pair_meetClosure_eq_univ
      (coefficientComponentRepresentation q)
      (isIrreducible_coefficientComponentRepresentation q) h hj (hpair q)) q

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
