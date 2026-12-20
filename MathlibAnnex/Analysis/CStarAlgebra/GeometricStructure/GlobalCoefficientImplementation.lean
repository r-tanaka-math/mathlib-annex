/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/

import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientComponentEquiv
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalCoefficientImplementation

/-!
# Local implementations over the actual component quotient

Each class uses its selected actual cyclic representation and the representation
selected at its image under the same component equivalence. The local-form
orientation and scalar type remain component dependent. The fixed supplier is
specialized directly, so no local implementation is assumed as a new premise.
-/


set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)

/-- Every actual component has the local form of the original prescribed map.
The existential type and orientation are chosen inside each component. -/
theorem hasCoefficientLocalForm_on_coefficientComponents
    (q : CoefficientComponentIndex A) :
    let s := cyclicCoefficientComponentData A q
    let t := cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)
    HasCoefficientLocalForm
      (NonUnitalFunctional.cyclicRepresentation s.functional s.functional_ne_zero) s.isIrreducible
      (NonUnitalFunctional.cyclicRepresentation t.functional t.functional_ne_zero) t.isIrreducible h := by
  dsimp only
  exact hasCoefficientLocalForm_of_preservesClosures_of_image_family_eq
    (NonUnitalFunctional.cyclicRepresentation
      (cyclicCoefficientComponentData A q).functional
      (cyclicCoefficientComponentData A q).functional_ne_zero)
    (cyclicCoefficientComponentData A q).isIrreducible
    (NonUnitalFunctional.cyclicRepresentation
      (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).functional
      (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).functional_ne_zero)
    (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).isIrreducible
    h hh (image_selected_cyclic_coefficient_family h hh.1 q)

/-- The actual operator transport supplied at one selected component. -/
def coefficientComponentKernelTransport (q : CoefficientComponentIndex A) :
    let s := cyclicCoefficientComponentData A q
    let t := cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)
    CoefficientKernelTransport
      (NonUnitalFunctional.cyclicRepresentation s.functional s.functional_ne_zero) s.isIrreducible
      (NonUnitalFunctional.cyclicRepresentation t.functional t.functional_ne_zero) t.isIrreducible h := by
  dsimp only
  exact Classical.choice
    (nonempty_coefficientKernelTransport_of_preservesClosures_of_image_family_eq
      (NonUnitalFunctional.cyclicRepresentation
        (cyclicCoefficientComponentData A q).functional
        (cyclicCoefficientComponentData A q).functional_ne_zero)
      (cyclicCoefficientComponentData A q).isIrreducible
      (NonUnitalFunctional.cyclicRepresentation
        (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).functional
        (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).functional_ne_zero)
      (cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)).isIrreducible
      h hh (image_selected_cyclic_coefficient_family h hh.1 q))

/-- The global package retains the original actual profile equation on every
bounded operator at each selected cyclic component. -/
theorem coefficientComponentKernelTransport_image_profile (q : CoefficientComponentIndex A) :
    let s := cyclicCoefficientComponentData A q
    let t := cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)
    ∀ X : NonUnitalFunctional.CyclicSpace s.functional s.functional_ne_zero →L[ℂ]
        NonUnitalFunctional.CyclicSpace s.functional s.functional_ne_zero,
      h '' coefficientKernelProfile
        (NonUnitalFunctional.cyclicRepresentation s.functional s.functional_ne_zero) s.isIrreducible X =
      coefficientKernelProfile
        (NonUnitalFunctional.cyclicRepresentation t.functional t.functional_ne_zero) t.isIrreducible
        ((coefficientComponentKernelTransport h hh q).operatorEquiv X) := by
  dsimp only
  intro X
  exact (coefficientComponentKernelTransport h hh q).image_coefficientKernelProfile X

/-- The reverse profile equation uses the inverse of the same operator
equivalence and the original `h.symm`, not a separately chosen reverse datum. -/
theorem coefficientComponentKernelTransport_symm_image_profile (q : CoefficientComponentIndex A) :
    let s := cyclicCoefficientComponentData A q
    let t := cyclicCoefficientComponentData B (coefficientComponentEquiv h hh.1 q)
    ∀ Y : NonUnitalFunctional.CyclicSpace t.functional t.functional_ne_zero →L[ℂ]
        NonUnitalFunctional.CyclicSpace t.functional t.functional_ne_zero,
      h.symm '' coefficientKernelProfile
        (NonUnitalFunctional.cyclicRepresentation t.functional t.functional_ne_zero) t.isIrreducible Y =
      coefficientKernelProfile
        (NonUnitalFunctional.cyclicRepresentation s.functional s.functional_ne_zero) s.isIrreducible
        ((coefficientComponentKernelTransport h hh q).operatorEquiv.symm Y) := by
  dsimp only
  intro Y
  exact (coefficientComponentKernelTransport h hh q).symm_image_coefficientKernelProfile Y

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
