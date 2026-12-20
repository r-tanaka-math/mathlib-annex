/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientOperatorProduct
import MathlibAnnex.Analysis.CStarAlgebra.Representation.Atomic
import MathlibAnnex.Analysis.CStarAlgebra.Representation.BidualProduct

/-!
# The actual coefficient-class atomic sum and bidual coordinate map

The index comprises all irreducible unitary classes. The completed Hilbert
sum reuses the existing atomic representation after unitization and literal
restriction to the original nonunital algebra. Joint faithfulness comes from
the actual coefficient classes, with no faithful irreducible summand required.

The bidual coordinate map is the existing represented extension on every
class. Surjectivity and the atomic central-summand identification remain
separate assertions from these proved representation and coefficient laws.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section
open MathlibAnnex.Analysis.InnerProductSpace MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- The completed Hilbert sum over the actual coefficient classes. -/
abbrev CoefficientAtomicHilbertSpace (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] :=
  HilbertSum (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)

/-- Unitization is used only to reuse the existing direct-sum construction. -/
def coefficientAtomicRepresentation :
    NonUnitalCStarRepresentation A (CoefficientAtomicHilbertSpace A) :=
  (atomicRepresentation (fun q : CoefficientComponentIndex A =>
    (coefficientComponentRepresentation q).unitization)).toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)

@[simp]
theorem coefficientAtomicRepresentation_apply
    (a : A) (x : CoefficientAtomicHilbertSpace A) (q : CoefficientComponentIndex A) :
    coefficientAtomicRepresentation (A := A) a x q = coefficientComponentRepresentation q a (x q) := by
  simp [coefficientAtomicRepresentation, atomicRepresentation_apply, unitization_inr]

@[simp]
theorem coefficientAtomicRepresentation_single
    [DecidableEq (CoefficientComponentIndex A)] (a : A) (q : CoefficientComponentIndex A)
    (xi : CoefficientComponentHilbert q) :
    coefficientAtomicRepresentation (A := A) a (lp.single 2 q xi) =
      lp.single 2 q (coefficientComponentRepresentation q a xi) := by
  classical
  apply lp.ext
  funext r
  by_cases hr : r = q
  · subst r
    simp [coefficientAtomicRepresentation_apply, lp.coeFn_single]
  · simp [coefficientAtomicRepresentation_apply, lp.coeFn_single, hr, Ne.symm hr]

/-- Faithfulness is joint across all unitary classes. -/
theorem coefficientAtomicRepresentation_injective :
    Function.Injective (coefficientAtomicRepresentation (A := A)) := by
  classical
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_coefficientComponentRepresentation_eq_zero
  intro q
  apply ContinuousLinearMap.ext
  intro xi
  have h := congrArg (fun T : CoefficientAtomicHilbertSpace A →L[ℂ]
      CoefficientAtomicHilbertSpace A => T (lp.single 2 q xi) q) hab
  have hcoord : coefficientComponentRepresentation q a xi =
      coefficientComponentRepresentation q b xi := by
    simpa [coefficientAtomicRepresentation_apply, lp.coeFn_single] using h
  simpa only [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    sub_eq_zero] using hcoord

@[simp]
theorem norm_coefficientAtomicRepresentation (a : A) :
    ‖coefficientAtomicRepresentation (A := A) a‖ = ‖a‖ := by
  simpa only [map_zero, dist_zero_right] using
    (NonUnitalStarAlgHom.isometry (coefficientAtomicRepresentation (A := A))
      (coefficientAtomicRepresentation_injective (A := A))).dist_eq a 0

/-- Nondegeneracy holds on the original algebra, coordinate by coordinate. -/
theorem isNondegenerate_coefficientAtomicRepresentation :
    (coefficientAtomicRepresentation (A := A)).IsNondegenerate := by
  intro x hx
  apply lp.ext
  funext q
  apply isNondegenerate_of_isIrreducible (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q) (x q)
  intro a
  have h := congrArg (fun y : CoefficientAtomicHilbertSpace A => y q) (hx a)
  simpa only [coefficientAtomicRepresentation_apply, lp.coeFn_zero, Pi.zero_apply] using h

/-- The actual bidual coordinate map, not an assumed quotient realization. -/
def coefficientProductBidualExtension :
    StrongDual ℂ (StrongDual ℂ A) →L[ℂ] CoefficientOperatorProduct A :=
  OperatorBoundedProduct.bidualExtension (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q)

@[simp]
theorem coefficientProductBidualExtension_apply
    (F : StrongDual ℂ (StrongDual ℂ A)) (q : CoefficientComponentIndex A) :
    coefficientProductBidualExtension (A := A) F q = extension (coefficientComponentRepresentation q) F := rfl

@[simp]
theorem coefficientProductBidualExtension_canonical (a : A) :
    coefficientProductBidualExtension (A := A) (NormedSpace.inclusionInDoubleDual ℂ A a) =
      coefficientProductEmbedding (A := A) a :=
  OperatorBoundedProduct.bidualExtension_canonical (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q) a

theorem norm_coefficientProductBidualExtension_apply_le
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    ‖coefficientProductBidualExtension (A := A) F‖ ≤ ‖F‖ :=
  OperatorBoundedProduct.norm_bidualExtension_apply_le (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q) F

theorem coefficientProductBidualExtension_arensProduct
    (F G : StrongDual ℂ (StrongDual ℂ A)) :
    coefficientProductBidualExtension (A := A) (arensProduct F G) =
      coefficientProductBidualExtension (A := A) F * coefficientProductBidualExtension (A := A) G :=
  OperatorBoundedProduct.bidualExtension_arensProduct (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q) F G

@[simp]
theorem coefficientProductBidualExtension_bidualStar (F : StrongDual ℂ (StrongDual ℂ A)) :
    coefficientProductBidualExtension (A := A) (bidualStar F) = star (coefficientProductBidualExtension (A := A) F) :=
  OperatorBoundedProduct.bidualExtension_bidualStar (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q) F

/-- The kernel is the annihilator of the actual selected irreducible coefficients. -/
theorem coefficientProductBidualExtension_eq_zero_iff (F : StrongDual ℂ (StrongDual ℂ A)) :
    coefficientProductBidualExtension (A := A) F = 0 ↔
      ∀ q : CoefficientComponentIndex A, ∀ xi : CoefficientComponentHilbert q,
        ∀ g : StrongDual ℂ (CoefficientComponentHilbert q),
          F (coefficient (coefficientComponentRepresentation q) xi g) = 0 :=
  OperatorBoundedProduct.bidualExtension_eq_zero_iff (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q) F

theorem coefficientProductBidualExtension_weakStar_piWotContinuous :
    Continuous (fun F : WeakDual ℂ (StrongDual ℂ A) =>
      fun q : CoefficientComponentIndex A => ContinuousLinearMapWOT.ofCLM
        (coefficientProductBidualExtension (A := A) (WeakDual.toStrongDual F) q)) :=
  OperatorBoundedProduct.bidualExtension_weakStar_piWotContinuous (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
