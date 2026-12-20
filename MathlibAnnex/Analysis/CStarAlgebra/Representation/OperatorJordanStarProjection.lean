/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordanOrder
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Order and actual projections for both local Jordan constructions

The source is the actual sum of unitary and antiunitary implementers.
The antiunitary branch uses the complex-linear, product-reversing Jordan
map, including its adjoint. No dimension or nonzero-space condition is used.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v
variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem operatorJordan_le_iff
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) (X Y : H →L[ℂ] H) :
    operatorJordan U X ≤ operatorJordan U Y ↔ X ≤ Y := by
  cases U with
  | inl U =>
      change U.operatorCongr U X ≤ U.operatorCongr U Y ↔ X ≤ Y
      rw [U.operatorCongr_self_eq_conjStarAlgEquiv,
        U.operatorCongr_self_eq_conjStarAlgEquiv]
      exact NonUnitalStarAlgHom.map_le_map_iff U.conjStarAlgEquiv
        U.conjStarAlgEquiv.injective
  | inr U => exact U.operatorJordanConj_le_iff X Y

theorem operatorJordan_mul_self
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) (X : H →L[ℂ] H) :
    operatorJordan U (X * X) = operatorJordan U X * operatorJordan U X := by
  cases U with
  | inl U =>
      change U.operatorCongr U (X * X) = U.operatorCongr U X * U.operatorCongr U X
      simp only [U.operatorCongr_self_eq_conjStarAlgEquiv, map_mul]
  | inr U => exact U.operatorJordanConj_mul_self X

/-- Projection preservation and reflection for the same actual map. -/
theorem isStarProjection_operatorJordan_iff
    (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) (P : H →L[ℂ] H) :
    IsStarProjection (operatorJordan U P) ↔ IsStarProjection P := by
  constructor
  · intro hp
    constructor
    · rw [isIdempotentElem_iff]
      apply (operatorJordan U).injective
      rw [operatorJordan_mul_self]
      exact hp.isIdempotentElem.eq
    · rw [isSelfAdjoint_iff]
      apply (operatorJordan U).injective
      rw [operatorJordan_star]
      exact hp.isSelfAdjoint
  · intro hp
    constructor
    · rw [isIdempotentElem_iff]
      rw [← operatorJordan_mul_self, hp.isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff]
      rw [← operatorJordan_star, hp.isSelfAdjoint]

end LinearIsometryEquiv
