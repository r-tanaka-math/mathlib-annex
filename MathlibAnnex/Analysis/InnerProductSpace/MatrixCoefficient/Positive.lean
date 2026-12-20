/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Zero diagonal coefficients of positive bounded operators

The square root is the existing nonunital functional-calculus square root
`CFC.sqrt`. Positivity is explicit. Its vector kernel is identified separately
with the vector kernel of the original operator; these two steps must not be
confused. The Hilbert space may be nonseparable, infinite dimensional, or zero.
-/

set_option autoImplicit false

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

/-- A diagonal coefficient of `T* T` is zero exactly on the actual vector
kernel of `T`. No positivity premise is needed for this Gram identity. -/
theorem inner_apply_star_mul_self_eq_zero_iff (T : H →L[ℂ] H) (xi : H) :
    inner ℂ xi ((star T * T) xi) = 0 ↔ T xi = 0 := by
  change inner ℂ xi ((star T) (T xi)) = 0 ↔ T xi = 0
  rw [star_eq_adjoint, adjoint_inner_right]
  exact inner_self_eq_zero

/-- For a positive operator, diagonal vanishing is vanishing of the actual
functional-calculus square root on the same vector. -/
theorem IsPositive.inner_apply_eq_zero_iff_sqrt_apply_eq_zero
    {T : H →L[ℂ] H} (hT : T.IsPositive) (xi : H) :
    inner ℂ xi (T xi) = 0 ↔ CFC.sqrt T xi = 0 := by
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hstar : star (CFC.sqrt T) = CFC.sqrt T :=
    (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq
  calc
    inner ℂ xi (T xi) = 0 ↔
        inner ℂ xi ((star (CFC.sqrt T) * CFC.sqrt T) xi) = 0 := by
      rw [hstar, CFC.sqrt_mul_sqrt_self T hT0]
    _ ↔ CFC.sqrt T xi = 0 := inner_apply_star_mul_self_eq_zero_iff (CFC.sqrt T) xi

/-- The actual square root and the positive operator have the same vector
kernel. The forward direction uses the square-root product identity; the
reverse direction uses the preceding diagonal identity. -/
theorem IsPositive.sqrt_apply_eq_zero_iff_apply_eq_zero
    {T : H →L[ℂ] H} (hT : T.IsPositive) (xi : H) :
    CFC.sqrt T xi = 0 ↔ T xi = 0 := by
  constructor
  · intro hxi
    rw [← CFC.sqrt_mul_sqrt_self T (nonneg_iff_isPositive.mpr hT)]
    change CFC.sqrt T (CFC.sqrt T xi) = 0
    rw [hxi, map_zero]
  · intro hxi
    apply (hT.inner_apply_eq_zero_iff_sqrt_apply_eq_zero xi).mp
    rw [hxi, inner_zero_right]

/-- Diagonal vanishing of a positive operator is equivalent to membership
in the actual kernel of the operator itself. -/
theorem IsPositive.inner_apply_eq_zero_iff_apply_eq_zero
    {T : H →L[ℂ] H} (hT : T.IsPositive) (xi : H) :
    inner ℂ xi (T xi) = 0 ↔ T xi = 0 :=
  (hT.inner_apply_eq_zero_iff_sqrt_apply_eq_zero xi).trans
    (hT.sqrt_apply_eq_zero_iff_apply_eq_zero xi)

/-- The actual continuous-linear-map kernels, as submodules, coincide. -/
theorem IsPositive.ker_sqrt_eq
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    (CFC.sqrt T).ker = T.ker := by
  ext xi
  exact hT.sqrt_apply_eq_zero_iff_apply_eq_zero xi

/-- The zero set of the diagonal coefficient is the actual operator kernel. -/
theorem IsPositive.setOf_inner_apply_eq_zero_eq_ker
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    {xi : H | inner ℂ xi (T xi) = 0} = (T.ker : Set H) := by
  ext xi
  exact hT.inner_apply_eq_zero_iff_apply_eq_zero xi

end ContinuousLinearMap

namespace InnerProductSpace

/-- The operator result in terms of the existing coefficient functional. -/
theorem matrixCoefficient_self_eq_zero_iff_sqrt_apply_eq_zero
    (T : H →L[ℂ] H) (hT : T.IsPositive) (xi : H) :
    matrixCoefficient ℂ xi xi T = 0 ↔ CFC.sqrt T xi = 0 :=
  hT.inner_apply_eq_zero_iff_sqrt_apply_eq_zero xi

/-- Diagonal coefficient vanishing detects the same actual vector kernel. -/
theorem matrixCoefficient_self_eq_zero_iff_apply_eq_zero
    (T : H →L[ℂ] H) (hT : T.IsPositive) (xi : H) :
    matrixCoefficient ℂ xi xi T = 0 ↔ T xi = 0 :=
  hT.inner_apply_eq_zero_iff_apply_eq_zero xi

end InnerProductSpace
