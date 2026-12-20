/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-! # Pullback of continuous functionals along the same isometry

The inverse is precomposition with the actual inverse map.  The final
homeomorphism uses the existing `WeakDual` topology, rather than a newly
transported topology on a normed carrier.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v
variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A surjective linear isometry preserves the norm of a pulled-back functional. -/
theorem norm_comp_isometry (e : E ≃ₗᵢ[ℂ] F) (f : StrongDual ℂ F) :
    ‖f.comp (e : E →L[ℂ] F)‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    simpa only [ContinuousLinearMap.comp_apply, e.norm_map] using! f.le_opNorm (e x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have h := (f.comp (e : E →L[ℂ] F)).le_opNorm (e.symm y)
    change ‖f (e (e.symm y))‖ ≤ _ at h
    simpa only [e.apply_symm_apply,
      e.symm.norm_map] using h

/-- The full norm-dual pullback, retaining the specified isometry and inverse. -/
def strongDualCongr (e : E ≃ₗᵢ[ℂ] F) : StrongDual ℂ F ≃ₗᵢ[ℂ] StrongDual ℂ E where
  toLinearEquiv :=
    { toFun := fun f => f.comp (e : E →L[ℂ] F)
      invFun := fun g => g.comp (e.symm : F →L[ℂ] E)
      left_inv := by
        intro f
        ext y
        change f (e (e.symm y)) = f y
        rw [e.apply_symm_apply]
      right_inv := by
        intro g
        ext x
        change g (e.symm (e x)) = g x
        rw [e.symm_apply_apply]
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro c f; ext x; rfl }
  norm_map' := e.norm_comp_isometry

@[simp]
theorem strongDualCongr_apply (e : E ≃ₗᵢ[ℂ] F) (f : StrongDual ℂ F) (x : E) :
    e.strongDualCongr f x = f (e x) := rfl

@[simp]
theorem strongDualCongr_symm_apply (e : E ≃ₗᵢ[ℂ] F)
    (g : StrongDual ℂ E) (y : F) :
    e.strongDualCongr.symm g y = g (e.symm y) := rfl

/-- Pullback of duals is a homeomorphism for the actual weak-star topologies. -/
def weakDualCongr (e : E ≃ₗᵢ[ℂ] F) : WeakDual ℂ F ≃ₜ WeakDual ℂ E where
  toEquiv :=
    (WeakDual.toStrongDual.toEquiv.trans e.strongDualCongr.toEquiv).trans
      StrongDual.toWeakDual.toEquiv
  continuous_toFun := by
    apply WeakDual.continuous_of_continuous_eval
    intro x
    exact WeakDual.eval_continuous (e x)
  continuous_invFun := by
    apply WeakDual.continuous_of_continuous_eval
    intro y
    exact WeakDual.eval_continuous (e.symm y)

@[simp]
theorem weakDualCongr_apply (e : E ≃ₗᵢ[ℂ] F) (f : WeakDual ℂ F) (x : E) :
    e.weakDualCongr f x = f (e x) := rfl

@[simp]
theorem weakDualCongr_symm_apply (e : E ≃ₗᵢ[ℂ] F) (g : WeakDual ℂ E) (y : F) :
    e.weakDualCongr.symm g y = g (e.symm y) := rfl

end LinearIsometryEquiv
