/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import MathlibAnnex.Analysis.InnerProductSpace.HilbertSum

/-!
# The actual diagonal representation of the bounded operator product

Every uniformly bounded operator family acts on the completed dependent
Hilbert sum. This is an isometric nonunital star homomorphism. Empty index
and zero fibers are allowed; countability and separability are not assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MathlibAnnex.Analysis.InnerProductSpace

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- Diagonal action on the actual `lp H 2`, with its proved uniform bound. -/
def diagonalRepresentation : OperatorBoundedProduct H →⋆ₙₐ[ℂ] (HilbertSum H →L[ℂ] HilbertSum H) where
  toFun X := diagonal (fun i => X i) ‖X‖ (norm_nonneg X)
    (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero X i)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    rfl
  map_add' X Y := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    rfl
  map_mul' X Y := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    rfl
  map_smul' c X := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    rfl
  map_star' X := by
    have hstar : ∀ i, ‖ContinuousLinearMap.adjoint (X i)‖ ≤ ‖star X‖ := by
      intro i
      simpa only [lp.star_apply, ContinuousLinearMap.star_eq_adjoint] using
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (star X) i)
    simpa only [ContinuousLinearMap.star_eq_adjoint] using!
      (diagonal_adjoint (fun i => X i) ‖X‖ ‖star X‖
        (norm_nonneg X) (norm_nonneg (star X))
        (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero X i) hstar)

@[simp]
theorem diagonalRepresentation_apply (X : OperatorBoundedProduct H) (x : HilbertSum H) (i : ι) :
    diagonalRepresentation X x i = X i (x i) := rfl

/-- Testing one actual coordinate vector recovers each operator. -/
theorem diagonalRepresentation_injective :
    Function.Injective (diagonalRepresentation (H := H)) := by
  classical
  intro X Y h
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  have hi := congrArg (fun T : HilbertSum H →L[ℂ] HilbertSum H => T (lp.single 2 i xi) i) h
  simpa [diagonalRepresentation_apply, lp.coeFn_single] using hi

@[simp]
theorem norm_diagonalRepresentation (X : OperatorBoundedProduct H) :
    ‖diagonalRepresentation X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map diagonalRepresentation diagonalRepresentation_injective X

theorem diagonalRepresentation_eq_zero_iff (X : OperatorBoundedProduct H) :
    diagonalRepresentation X = 0 ↔ X = 0 := by
  rw [← map_zero (diagonalRepresentation (H := H))]
  exact diagonalRepresentation_injective.eq_iff

@[simp]
theorem diagonalRepresentation_identity :
    diagonalRepresentation (identity H) = (1 : HilbertSum H →L[ℂ] HilbertSum H) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  rfl

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
