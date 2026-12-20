/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Positive

/-!
# Kernels decrease under positive operator order

This is an order statement for actual bounded operators on an arbitrary
complex Hilbert space. Completeness is used only by the positive square-root
criterion already supplied by `MatrixCoefficient.Positive`. A zero Hilbert
space is allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator below another operator vanishes on the latter's
kernel. The kernel is the existing continuous-linear-map submodule. -/
theorem ker_le_ker_of_nonneg_of_le {S T : H →L[ℂ] H}
    (hS : 0 ≤ S) (hST : S ≤ T) : T.ker ≤ S.ker := by
  intro xi hxi
  have hSpos : S.IsPositive := nonneg_iff_isPositive.mp hS
  have hDpos : (T - S).IsPositive := nonneg_iff_isPositive.mp (sub_nonneg.mpr hST)
  have hnonneg : 0 ≤ inner ℂ xi (S xi) := hSpos.inner_nonneg_right xi
  have hnonpos : inner ℂ xi (S xi) ≤ 0 := by
    have h := hDpos.inner_nonneg_right xi
    change T xi = 0 at hxi
    rw [sub_apply, hxi, zero_sub, inner_neg_right] at h
    exact neg_nonneg.mp h
  exact (hSpos.inner_apply_eq_zero_iff_apply_eq_zero xi).mp
    (le_antisymm hnonpos hnonneg)

end ContinuousLinearMap
