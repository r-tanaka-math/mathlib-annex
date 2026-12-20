/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorJordanStarProjection

/-!
# Actual projection families under componentwise Jordan equivalences

The arbitrary index families may be empty and any Hilbert fiber may be zero.
Both projection equations are checked on the original coordinate maps.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v w z
variable {ι : Type u} {κ : Type v} {H : ι → Type w} {K : κ → Type z}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
variable [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)]

theorem isStarProjection_iff_forall (P : OperatorBoundedProduct H) :
    IsStarProjection P ↔ ∀ i, IsStarProjection (P i) := by
  constructor
  · intro hP i
    exact hP.map (coordinateEvaluation i)
  · intro hP
    constructor
    · rw [isIdempotentElem_iff]
      apply lp.ext
      funext i
      exact (hP i).isIdempotentElem.eq
    · rw [isSelfAdjoint_iff]
      apply lp.ext
      funext i
      exact (hP i).isSelfAdjoint

theorem isStarProjection_jordanEquiv_iff (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (P : OperatorBoundedProduct H) :
    IsStarProjection (jordanEquiv e U P) ↔ IsStarProjection P := by
  rw [isStarProjection_iff_forall, isStarProjection_iff_forall]
  constructor
  · intro hP i
    have hi := hP (e i)
    rw [jordanEquiv_apply_apply, LinearIsometryEquiv.isStarProjection_operatorJordan_iff] at hi
    exact hi
  · intro hP j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [jordanEquiv_apply_apply, LinearIsometryEquiv.isStarProjection_operatorJordan_iff]
    exact hP i

theorem isStarProjection_jordanEquiv_symm_iff (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (Q : OperatorBoundedProduct K) :
    IsStarProjection ((jordanEquiv e U).symm Q) ↔ IsStarProjection Q := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (isStarProjection_jordanEquiv_iff e U ((jordanEquiv e U).symm Q)).symm

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
