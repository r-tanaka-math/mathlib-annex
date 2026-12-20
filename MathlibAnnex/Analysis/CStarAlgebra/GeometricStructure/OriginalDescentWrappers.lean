/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanDescent

/-!
# Original-hypothesis wrappers after the precise multiplier image input

The fixed full and reduced suppliers construct the same local data from
the given maximal-filter equivalence.  The caller does not supply local
unitary data or a second Jordan map.  Original image equality is proved
by the generic normal-Jordan descent in this bundle and supplies the old
actual restriction API.

Actual multiplier image equality for the corresponding canonical `J`
remains an explicit input.  Thus these wrappers do not count the general
original-hypothesis Theorem 1.1 or Corollary 5.6 as complete.  In particular
the reduced wrapper does not assert that its specified maximal-filter map
admits all three liftings or preserves the full second raw closure.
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

section Full

variable (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h)
variable (hM : coefficientProductJordanEquivOfPreservesClosures h hh ''
  Set.range (coefficientMultiplierEmbedding (A := A)) =
    Set.range (coefficientMultiplierEmbedding (A := B)))

include hM in
/-- The full supplier supplies the actual local data for this original image equality. -/
theorem image_range_coefficientProductEmbedding_of_preservesClosures_of_multiplier_image_eq :
    coefficientProductJordanEquivOfPreservesClosures h hh ''
      Set.range (coefficientProductEmbedding (A := A)) =
        Set.range (coefficientProductEmbedding (A := B)) :=
  image_range_coefficientProductEmbedding_jordanEquiv_of_multiplier_image_eq h hh.1
    (coefficientComponentLocalImplementation h hh) hM

/-- Restriction of the canonical full-supplier Jordan map; only its remaining
multiplier image equality is supplied separately. -/
def coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfMultiplierImageEq h hh.1
    (coefficientComponentLocalImplementation h hh) hM

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPreservesClosuresOfMultiplierImageEq
    (a : A) :
    coefficientProductEmbedding (A := B)
        (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a) =
      coefficientProductJordanEquivOfPreservesClosures h hh (coefficientProductEmbedding (A := A) a) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq h hh.1
    (coefficientComponentLocalImplementation h hh) hM a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPreservesClosuresOfMultiplierImageEq_symm
    (b : B) :
    coefficientProductEmbedding (A := A)
        ((coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).symm b) =
      (coefficientProductJordanEquivOfPreservesClosures h hh).symm (coefficientProductEmbedding (A := B) b) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq_symm h hh.1
    (coefficientComponentLocalImplementation h hh) hM b

theorem coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq_star (a : A) :
    coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM (star a) =
      star (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a) :=
  coefficientJordanRestrictionOfMultiplierImageEq_star h hh.1
    (coefficientComponentLocalImplementation h hh) hM a

theorem coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM (a * b + b * a) =
      coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a *
          coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM b +
        coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM b *
          coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a :=
  coefficientJordanRestrictionOfMultiplierImageEq_mul_add_mul h hh.1
    (coefficientComponentLocalImplementation h hh) hM a b

theorem coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).symm
        (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a) = a ∧
      coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM
        ((coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).symm b) = b :=
  coefficientJordanRestrictionOfMultiplierImageEq_inverse h hh.1
    (coefficientComponentLocalImplementation h hh) hM a b

theorem coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq_injective :
    Function.Injective (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM) :=
  (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).injective

theorem coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq_surjective :
    Function.Surjective (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM) :=
  (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).surjective

theorem range_coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq :
    Set.range (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM) =
      Set.univ :=
  Set.range_eq_univ.mpr
    (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq (a : A) :
    ‖coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfPreservesClosuresOfMultiplierImageEq h hh hM).norm_map a

end Full

section Reduced

variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (hdeg : ∀ q : CoefficientComponentIndex A,
  PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q) h)
variable (hM : coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ''
  Set.range (coefficientMultiplierEmbedding (A := A)) =
    Set.range (coefficientMultiplierEmbedding (A := B)))

include hM in
/-- The reduced supplier supplies local data; full second-closure preservation
of the given maximal-filter equivalence is not an input or an output. -/
theorem image_range_coefficientProductEmbedding_of_pairDegeneracy_of_multiplier_image_eq :
    coefficientProductJordanEquivOfPairDegeneracy h hj hdeg ''
      Set.range (coefficientProductEmbedding (A := A)) =
        Set.range (coefficientProductEmbedding (A := B)) :=
  image_range_coefficientProductEmbedding_jordanEquiv_of_multiplier_image_eq h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM

/-- Actual original Jordan isometry from the same reduced-supplier ambient map. -/
def coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq : A ≃ₗᵢ[ℂ] B :=
  coefficientJordanRestrictionOfMultiplierImageEq h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPairDegeneracyOfMultiplierImageEq
    (a : A) :
    coefficientProductEmbedding (A := B)
        (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a) =
      coefficientProductJordanEquivOfPairDegeneracy h hj hdeg (coefficientProductEmbedding (A := A) a) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM a

@[simp]
theorem coefficientProductEmbedding_jordanRestrictionOfPairDegeneracyOfMultiplierImageEq_symm
    (b : B) :
    coefficientProductEmbedding (A := A)
        ((coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).symm b) =
      (coefficientProductJordanEquivOfPairDegeneracy h hj hdeg).symm (coefficientProductEmbedding (A := B) b) :=
  coefficientProductEmbedding_jordanRestrictionOfMultiplierImageEq_symm h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM b

theorem coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq_star (a : A) :
    coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM (star a) =
      star (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a) :=
  coefficientJordanRestrictionOfMultiplierImageEq_star h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM a

theorem coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM (a * b + b * a) =
      coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a *
          coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM b +
        coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM b *
          coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a :=
  coefficientJordanRestrictionOfMultiplierImageEq_mul_add_mul h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM a b

theorem coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).symm
        (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a) = a ∧
      coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM
        ((coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).symm b) = b :=
  coefficientJordanRestrictionOfMultiplierImageEq_inverse h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) hM a b

theorem coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq_injective :
    Function.Injective (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM) :=
  (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).injective

theorem coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq_surjective :
    Function.Surjective (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM) :=
  (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).surjective

theorem range_coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq :
    Set.range (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM) =
      Set.univ :=
  Set.range_eq_univ.mpr
    (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq (a : A) :
    ‖coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfPairDegeneracyOfMultiplierImageEq h hj hdeg hM).norm_map a

end Reduced

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
