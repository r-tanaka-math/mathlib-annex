/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Norm-preserved vectors of a contraction

A contraction acts isometrically on each vector whose norm it preserves.
The adjoint product fixes such a vector, so inner products with that vector
are preserved even when the other vector is arbitrary.
-/

@[expose] public section

set_option autoImplicit false

namespace ContinuousLinearMap

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a contraction preserves the norm of a vector, its adjoint product fixes that vector. -/
theorem adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (x : H) (hx : ‖R x‖ = ‖x‖) :
    R.adjoint (R x) = x := by
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
  · calc
      ‖R.adjoint (R x)‖ ≤ ‖R.adjoint‖ * ‖R x‖ := R.adjoint.le_opNorm (R x)
      _ = ‖R‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map, hx]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  · rw [R.adjoint_inner_left x (R x), inner_self_eq_norm_sq, hx]

/-- A contraction preserves inner products against every vector whose norm it preserves. -/
theorem inner_map_map_eq_of_norm_le_one_of_norm_map_eq
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (x y : H) (hy : ‖R y‖ = ‖y‖) :
    inner ℂ (R x) (R y) = inner ℂ x y := by
  rw [← R.adjoint_inner_right x (R y),
    R.adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq hR y hy]

end ContinuousLinearMap
