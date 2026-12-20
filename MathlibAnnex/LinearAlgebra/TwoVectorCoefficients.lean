/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic

/-!
# Coefficient comparison for two vectors

This result has no additive homomorphism argument. It is stated in the general
vector-space layer and uses the existing scalar cancellation theorem.
-/

set_option autoImplicit false

universe u v

variable {K : Type u} [Field K]
variable {E : Type v} [AddCommGroup E] [Module K E]

/-- A coefficient comparison for two vectors, expressed without choosing a
basis or imposing finite dimensionality. -/
theorem coefficients_eq_of_not_exists_smul
    {x y : E} (hx : x ≠ 0) (hy : ¬ ∃ c : K, y = c • x)
    {a b c d : K} (h : a • x + b • y = c • x + d • y) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    have hsub : b - d ≠ 0 := sub_ne_zero.mpr hne
    have heq : (b - d) • y = (c - a) • x := by
      simp only [sub_smul]
      calc
        b • y - d • y = (a • x + b • y) - (a • x + d • y) := by abel
        _ = (c • x + d • y) - (a • x + d • y) := by rw [h]
        _ = c • x - a • x := by abel
    apply hy
    refine ⟨(b - d)⁻¹ * (c - a), ?_⟩
    calc
      y = (b - d)⁻¹ • ((b - d) • y) := by
        rw [smul_smul, inv_mul_cancel₀ hsub, one_smul]
      _ = (b - d)⁻¹ • ((c - a) • x) := congrArg _ heq
      _ = ((b - d)⁻¹ * (c - a)) • x := by rw [smul_smul]
  refine ⟨smul_left_injective K hx ?_, hbd⟩
  have heq : a • x + d • y = c • x + d • y := by
    simpa only [hbd] using h
  exact add_right_cancel heq
