/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Two-sided isometric changes of operator coordinates

Both constructions act on all bounded operators.  The two Hilbert spaces
have independent universes, and no separability or dimension assumption is
used.  In the conjugate-linear case the two conjugations on vector arguments
cancel, so the output operator is still complex-linear.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The operator map `X ↦ V ∘ X ∘ U⁻¹` associated with two complex-linear
isometric equivalences. -/
def operatorCongr (U V : H ≃ₗᵢ[ℂ] K) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] K) where
  toLinearEquiv :=
    (U.toContinuousLinearEquiv.arrowCongr V.toContinuousLinearEquiv).toLinearEquiv
  norm_map' X := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
      intro y
      change ‖V (X (U.symm y))‖ ≤ ‖X‖ * ‖y‖
      rw [V.norm_map]
      simpa only [U.symm.norm_map] using X.le_opNorm (U.symm y)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hx :=
        (U.toContinuousLinearEquiv.arrowCongr V.toContinuousLinearEquiv X).le_opNorm (U x)
      change ‖V (X (U.symm (U x)))‖ ≤ _ at hx
      simpa only [U.symm_apply_apply, V.norm_map, U.norm_map] using! hx

@[simp] theorem operatorCongr_apply (U V : H ≃ₗᵢ[ℂ] K)
    (X : H →L[ℂ] H) (y : K) :
    U.operatorCongr V X y = V (X (U.symm y)) := rfl

@[simp] theorem operatorCongr_symm_apply (U V : H ≃ₗᵢ[ℂ] K)
    (Y : K →L[ℂ] K) (x : H) :
    (U.operatorCongr V).symm Y x = V.symm (Y (U x)) := rfl

/-- The same operator formula for two antiunitaries.  It is conjugate-linear
as a map of operator spaces and complex-linear on each vector argument. -/
def operatorCongrConj (U V : H ≃ₗᵢ⋆[ℂ] K) :
    (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (K →L[ℂ] K) where
  toLinearEquiv :=
    (U.toContinuousLinearEquiv.arrowCongrSL V.toContinuousLinearEquiv :
      (H →L[ℂ] H) ≃L⋆[ℂ] (K →L[ℂ] K)).toLinearEquiv
  norm_map' X := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
      intro y
      change ‖V (X (U.symm y))‖ ≤ ‖X‖ * ‖y‖
      rw [V.norm_map]
      simpa only [U.symm.norm_map] using X.le_opNorm (U.symm y)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hx :=
        ((U.toContinuousLinearEquiv.arrowCongrSL V.toContinuousLinearEquiv :
          (H →L[ℂ] H) ≃L⋆[ℂ] (K →L[ℂ] K)) X).le_opNorm (U x)
      change ‖V (X (U.symm (U x)))‖ ≤ _ at hx
      simpa only [U.symm_apply_apply, V.norm_map, U.norm_map] using! hx

@[simp] theorem operatorCongrConj_apply (U V : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) (y : K) :
    U.operatorCongrConj V X y = V (X (U.symm y)) := rfl

@[simp] theorem operatorCongrConj_symm_apply (U V : H ≃ₗᵢ⋆[ℂ] K)
    (Y : K →L[ℂ] K) (x : H) :
    (U.operatorCongrConj V).symm Y x = V.symm (Y (U x)) := rfl

end LinearIsometryEquiv

namespace Equiv

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Restrict a norm-preserving equivalence to the norm-one sphere, keeping its
literal forward and inverse values. -/
def normOne (e : E ≃ F) (he : ∀ x, ‖e x‖ = ‖x‖) :
    {x : E // ‖x‖ = 1} ≃ {y : F // ‖y‖ = 1} where
  toFun x := ⟨e x, (he x).trans x.property⟩
  invFun y := ⟨e.symm y, by
    have h := he (e.symm y)
    rw [e.apply_symm_apply] at h
    exact h.symm.trans y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

@[simp] theorem normOne_apply (e : E ≃ F) (he : ∀ x, ‖e x‖ = ‖x‖)
    (x : {x : E // ‖x‖ = 1}) :
    (e.normOne he x).val = e x := rfl

@[simp] theorem normOne_symm_apply (e : E ≃ F) (he : ∀ x, ‖e x‖ = ‖x‖)
    (y : {y : F // ‖y‖ = 1}) :
    ((e.normOne he).symm y).val = e.symm y := rfl

end Equiv
