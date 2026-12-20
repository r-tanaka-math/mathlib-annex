/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Explicit arbitrarily long finite families of distinct unit phases -/

set_option autoImplicit false
noncomputable section

namespace Complex

/-- A rational parametrization of the circle. Its denominator never vanishes
on the real axis, so no periodicity or choice of arguments is involved. -/
def cayleyUnitPhase (t : ℝ) : ℂ := star ((t : ℂ) + I) / ((t : ℂ) + I)

theorem ofReal_add_I_ne_zero (t : ℝ) : (t : ℂ) + I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

@[simp] theorem norm_cayleyUnitPhase (t : ℝ) : ‖cayleyUnitPhase t‖ = 1 := by
  rw [cayleyUnitPhase, norm_div, norm_star,
    div_self (norm_ne_zero_iff.mpr (ofReal_add_I_ne_zero t))]

theorem cayleyUnitPhase_injective : Function.Injective cayleyUnitPhase := by
  intro t s h
  have hcross := (div_eq_div_iff (ofReal_add_I_ne_zero t) (ofReal_add_I_ne_zero s)).1 h
  have hi := congrArg Complex.im hcross
  simp [Complex.star_def, Complex.mul_im] at hi
  linarith

/-- A concrete distinct unit phase for every index of a finite matrix block. -/
def finiteUnitPhase {n : ℕ} (i : Fin n) : ℂ := cayleyUnitPhase (i.val : ℝ)

@[simp] theorem norm_finiteUnitPhase {n : ℕ} (i : Fin n) : ‖finiteUnitPhase i‖ = 1 :=
  norm_cayleyUnitPhase _

theorem finiteUnitPhase_injective (n : ℕ) :
    Function.Injective (finiteUnitPhase : Fin n → ℂ) := by
  intro i j hij
  apply Fin.ext
  have hreal : (i.val : ℝ) = (j.val : ℝ) := cayleyUnitPhase_injective hij
  exact_mod_cast hreal

end Complex
