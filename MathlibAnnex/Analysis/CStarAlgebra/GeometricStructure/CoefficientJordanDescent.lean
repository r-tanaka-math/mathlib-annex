/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.JordanOriginalDescent

/-!
# The specified Jordan map descends after multiplier image equality

Generic original recovery is specialized to the already constructed
same-h map.  Its exact output supplies the `hR` argument of the existing
conditional original-algebra restriction.  This file does not assume
or claim that the still separate reverse spectral recognition has been
proved; multiplier image equality remains the precise input here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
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

/-- The specified same-h Jordan map sends the actual original ranges onto
each other once its actual multiplier image equality is supplied. -/
theorem image_range_coefficientProductEmbedding_jordanEquiv_of_multiplier_image_eq
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) :
    coefficientProductJordanEquiv h hj d '' Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) :=
  image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
    (coefficientProductJordanHom h hj d) (coefficientProductJordanHom_isNormal h hj d)
    (coefficientProductJordanHom_bijective h hj d) hM

/-- Connect the proved original range supplier to the existing same-J
restriction, without selecting another Jordan equivalence. -/
def coefficientJordanRestrictionOfMultiplierImageEq
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfImageEq h hj d
    (image_range_coefficientProductEmbedding_jordanEquiv_of_multiplier_image_eq h hj d hM)

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    coefficientProductEmbedding (A := B) (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a) =
      coefficientProductJordanEquiv h hj d (coefficientProductEmbedding (A := A) a) :=
  coefficientProductEmbedding_jordanRestriction h hj d _ a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq_symm
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (b : B) :
    coefficientProductEmbedding (A := A)
        ((coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).symm b) =
      (coefficientProductJordanEquiv h hj d).symm (coefficientProductEmbedding (A := B) b) :=
  coefficientProductEmbedding_jordanRestriction_symm h hj d _ b

theorem coefficientJordanRestrictionOfMultiplierImageEq_star
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    coefficientJordanRestrictionOfMultiplierImageEq h hj d hM (star a) =
      star (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a) :=
  coefficientJordanRestrictionOfImageEq_star h hj d _ a

theorem coefficientJordanRestrictionOfMultiplierImageEq_mul_add_mul
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (a b : A) :
    coefficientJordanRestrictionOfMultiplierImageEq h hj d hM (a * b + b * a) =
      coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a *
          coefficientJordanRestrictionOfMultiplierImageEq h hj d hM b +
        coefficientJordanRestrictionOfMultiplierImageEq h hj d hM b *
          coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a :=
  coefficientJordanRestrictionOfImageEq_mul_add_mul h hj d _ a b

theorem coefficientJordanRestrictionOfMultiplierImageEq_inverse
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) (b : B) :
    (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).symm
        (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a) = a ∧
      coefficientJordanRestrictionOfMultiplierImageEq h hj d hM
        ((coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).symm b) = b :=
  ⟨(coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).symm_apply_apply a,
    (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).apply_symm_apply b⟩

theorem coefficientJordanRestrictionOfMultiplierImageEq_injective
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Injective (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM) :=
  (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).injective

theorem coefficientJordanRestrictionOfMultiplierImageEq_surjective
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Surjective (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM) :=
  (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfMultiplierImageEq
    (hM : coefficientProductJordanEquiv h hj d ''
      Set.range (coefficientMultiplierEmbedding (A := A)) =
        Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    ‖coefficientJordanRestrictionOfMultiplierImageEq h hj d hM a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfMultiplierImageEq h hj d hM).norm_map a

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
