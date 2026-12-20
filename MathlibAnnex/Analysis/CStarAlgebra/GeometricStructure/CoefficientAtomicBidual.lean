/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomic
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductDiagonal
import MathlibAnnex.Analysis.CStarAlgebra.Enveloping.Surjectivity
import MathlibAnnex.Analysis.InnerProductSpace.HilbertSumCoordinates

/-!
# The actual central support of the full coefficient representation

The existing represented bidual extension commutes with every coordinate
projection. Its actual central support is therefore the kernel support of
the bounded-product map constructed earlier. The existing envelope theorem
supplies sharp norm lifts precisely for diagonal operators in the generated
von Neumann algebra.

The remaining all-product assertion is that every bounded diagonal family
belongs to this generated algebra. It is not assumed or built into a model.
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

/-- The literal represented extension commutes with each actual coordinate. -/
theorem extension_coefficientAtomicRepresentation_apply
    (F : StrongDual ℂ (StrongDual ℂ A)) (x : CoefficientAtomicHilbertSpace A)
    (q : CoefficientComponentIndex A) :
    extension (coefficientAtomicRepresentation (A := A)) F x q =
      extension (coefficientComponentRepresentation q) F (x q) := by
  classical
  apply ext_inner_left ℂ
  intro eta
  calc
    inner ℂ eta (extension (coefficientAtomicRepresentation (A := A)) F x q) =
        F (coefficient (coefficientAtomicRepresentation (A := A)) x
          ((innerSL ℂ eta).comp (coordinateProjection q))) :=
      coefficient_extension (coefficientAtomicRepresentation (A := A)) F x
        ((innerSL ℂ eta).comp (coordinateProjection q))
    _ = F (coefficient (coefficientComponentRepresentation q) (x q) (innerSL ℂ eta)) := by
      congr 1
      ext a
      simp only [coefficient_apply, ContinuousLinearMap.comp_apply,
        coordinateProjection_apply, coefficientAtomicRepresentation_apply]
    _ = inner ℂ eta (extension (coefficientComponentRepresentation q) F (x q)) :=
      (coefficient_extension (coefficientComponentRepresentation q) F (x q) (innerSL ℂ eta)).symm

/-- The Hilbert-sum operator and bounded-product extension are the same map
in their actual concrete models. -/
theorem extension_coefficientAtomicRepresentation_eq_diagonal
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    extension (coefficientAtomicRepresentation (A := A)) F =
      OperatorBoundedProduct.diagonalRepresentation ((coefficientProductBidualExtension (A := A)) F) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext q
  exact extension_coefficientAtomicRepresentation_apply F x q

variable [PartialOrder A] [StarOrderedRing A]

/-- The constructed central support on the original Banach bidual. -/
def coefficientBidualSupportProjection : StrongDual ℂ (StrongDual ℂ A) :=
  bidualRepresentationSupportProjection (coefficientAtomicRepresentation (A := A))
    isNondegenerate_coefficientAtomicRepresentation

@[simp]
theorem coefficientBidualSupportProjection_star :
    bidualStar (coefficientBidualSupportProjection (A := A)) = coefficientBidualSupportProjection :=
  bidualRepresentationSupportProjection_star _ _

@[simp]
theorem coefficientBidualSupportProjection_idem :
    arensProduct (coefficientBidualSupportProjection (A := A)) coefficientBidualSupportProjection =
      coefficientBidualSupportProjection :=
  bidualRepresentationSupportProjection_idem _ _

theorem coefficientBidualSupportProjection_central (F : StrongDual ℂ (StrongDual ℂ A)) :
    arensProduct coefficientBidualSupportProjection F = arensProduct F coefficientBidualSupportProjection :=
  bidualRepresentationSupportProjection_central _ _ F

theorem norm_coefficientBidualSupportProjection_le :
    ‖coefficientBidualSupportProjection (A := A)‖ ≤ 1 :=
  norm_bidualRepresentationSupportProjection_le _ _

/-- The central support has the actual identity operator on every class. -/
theorem coefficientProductBidualExtension_supportProjection :
    (coefficientProductBidualExtension (A := A)) (coefficientBidualSupportProjection (A := A)) =
      OperatorBoundedProduct.identity
        (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) := by
  apply OperatorBoundedProduct.diagonalRepresentation_injective
  calc
    OperatorBoundedProduct.diagonalRepresentation
        ((coefficientProductBidualExtension (A := A)) coefficientBidualSupportProjection) =
        extension (coefficientAtomicRepresentation (A := A)) coefficientBidualSupportProjection :=
      (extension_coefficientAtomicRepresentation_eq_diagonal _).symm
    _ = 1 := extension_bidualRepresentationSupportProjection _ _
    _ = _ := OperatorBoundedProduct.diagonalRepresentation_identity.symm

/-- The product kernel is exactly annihilation by the same actual central
support projection on the literal bidual. -/
theorem coefficientProductBidualExtension_eq_zero_iff_arensProduct_supportProjection
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientProductBidualExtension (A := A)) F = 0 ↔
      arensProduct coefficientBidualSupportProjection F = 0 := by
  rw [← OperatorBoundedProduct.diagonalRepresentation_eq_zero_iff,
    ← extension_coefficientAtomicRepresentation_eq_diagonal]
  exact extension_eq_zero_iff_arensProduct_supportProjection _ _ F

@[simp]
theorem coefficientProductBidualExtension_arensProduct_supportProjection
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientProductBidualExtension (A := A)) (arensProduct coefficientBidualSupportProjection F) =
      (coefficientProductBidualExtension (A := A)) F := by
  rw [coefficientProductBidualExtension_arensProduct,
    coefficientProductBidualExtension_supportProjection,
    OperatorBoundedProduct.identity_mul]

set_option maxHeartbeats 2400000 in
set_option backward.synthInstance.canonInstances false in
/-- Compression to the actual support has exactly the represented norm. -/
theorem norm_arensProduct_coefficientBidualSupportProjection
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    ‖arensProduct coefficientBidualSupportProjection F‖ = ‖(coefficientProductBidualExtension (A := A)) F‖ := by
  let p := envelopingRepresentationSupportProjection (coefficientAtomicRepresentation (A := A))
    isNondegenerate_coefficientAtomicRepresentation
  have hmap := bidualEnvelopingEquiv_arensProduct (A := A)
    ((bidualEnvelopingEquiv (A := A)).symm p) F
  have hp := (bidualEnvelopingEquiv (A := A)).apply_symm_apply p
  have he := (bidualEnvelopingEquiv (A := A)).norm_map
    (arensProduct ((bidualEnvelopingEquiv (A := A)).symm p) F)
  have hval := (envelopingRepresentationExtension_apply_coe (coefficientAtomicRepresentation (A := A))
    isNondegenerate_coefficientAtomicRepresentation
    (bidualEnvelopingEquiv (A := A) F)).trans
    (congrArg (extension (coefficientAtomicRepresentation (A := A))) ((bidualEnvelopingEquiv (A := A)).symm_apply_apply F))
  have hnorm := norm_envelopingRepresentationSupportProjection_mul (coefficientAtomicRepresentation (A := A))
    isNondegenerate_coefficientAtomicRepresentation
    (bidualEnvelopingEquiv (A := A) F)
  have hm := congrArg (fun y => y * bidualEnvelopingEquiv (A := A) F) hp
  have ht := hmap.trans hm
  have hh := he.symm.trans (congrArg norm ht)
  have hv := congrArg (fun T : CoefficientAtomicHilbertSpace A →L[ℂ] CoefficientAtomicHilbertSpace A => ‖T‖) hval
  have hi := hnorm.trans hv
  have hdiag := (congrArg norm (extension_coefficientAtomicRepresentation_eq_diagonal F)).trans
    (OperatorBoundedProduct.norm_diagonalRepresentation _)
  exact hh.trans (hi.trans hdiag)

/-- The precise current range criterion, using the actual generated algebra. -/
theorem mem_range_coefficientProductBidualExtension_iff
    (X : CoefficientOperatorProduct A) :
    X ∈ Set.range (coefficientProductBidualExtension (A := A)) ↔
      OperatorBoundedProduct.diagonalRepresentation X ∈
        VonNeumannAlgebra.generated (coefficientAtomicRepresentation (A := A)).unitization.range := by
  constructor
  · rintro ⟨F, rfl⟩
    rw [← extension_coefficientAtomicRepresentation_eq_diagonal]
    change extension (coefficientAtomicRepresentation (A := A)) F ∈
      (VonNeumannAlgebra.generated (coefficientAtomicRepresentation (A := A)).unitization.range :
        Set (CoefficientAtomicHilbertSpace A →L[ℂ] CoefficientAtomicHilbertSpace A))
    rw [← range_extension_of_isNondegenerate (coefficientAtomicRepresentation (A := A))
      isNondegenerate_coefficientAtomicRepresentation]
    exact ⟨F, rfl⟩
  · intro hX
    obtain ⟨F, hF, _⟩ := exists_extension_preimage_norm_eq_of_isNondegenerate
      (coefficientAtomicRepresentation (A := A)) isNondegenerate_coefficientAtomicRepresentation
      (OperatorBoundedProduct.diagonalRepresentation X) hX
    refine ⟨F, OperatorBoundedProduct.diagonalRepresentation_injective ?_⟩
    exact (extension_coefficientAtomicRepresentation_eq_diagonal F).symm.trans hF

/-- Existing sharp envelope lifts give a norm-exact bidual preimage whenever
the displayed diagonal family lies in the actual generated algebra. -/
theorem exists_coefficientProductBidualExtension_preimage_norm_eq
    (X : CoefficientOperatorProduct A)
    (hX : OperatorBoundedProduct.diagonalRepresentation X ∈
      VonNeumannAlgebra.generated (coefficientAtomicRepresentation (A := A)).unitization.range) :
    ∃ F : StrongDual ℂ (StrongDual ℂ A), (coefficientProductBidualExtension (A := A)) F = X ∧ ‖F‖ = ‖X‖ := by
  obtain ⟨F, hF, hn⟩ := exists_extension_preimage_norm_eq_of_isNondegenerate
    (coefficientAtomicRepresentation (A := A)) isNondegenerate_coefficientAtomicRepresentation
    (OperatorBoundedProduct.diagonalRepresentation X) hX
  exact ⟨F, OperatorBoundedProduct.diagonalRepresentation_injective
    ((extension_coefficientAtomicRepresentation_eq_diagonal F).symm.trans hF),
    hn.trans (OperatorBoundedProduct.norm_diagonalRepresentation X)⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
