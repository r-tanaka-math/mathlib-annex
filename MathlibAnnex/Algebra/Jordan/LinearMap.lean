/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Jordan identities for linear maps on nonunital rings

These are algebraic consequences of the square identity. Neither a unit
nor a continuity, norm, positivity, or range assumption is required.
-/

set_option autoImplicit false

namespace LinearMap

universe u v w
variable {R : Type u} {A : Type v} {B : Type w}
variable [Field R] [CharZero R] [NonUnitalRing A] [NonUnitalRing B]
variable [Module R A] [Module R B]

/-- Polarization of the square identity in a nonunital ring. -/
theorem map_mul_add_mul_of_map_mul_self (f : A →ₗ[R] B)
    (hsq : ∀ a, f (a * a) = f a * f a) (a b : A) :
    f (a * b + b * a) = f a * f b + f b * f a := by
  have h : f (a * a) + (f (a * b + b * a) + f (b * b)) =
      f (a * a) + (f a * f b + f b * f a + f (b * b)) := by
    calc
      _ = f ((a + b) * (a + b)) := by
        simp only [add_mul, mul_add, map_add]
        abel
      _ = _ := by
        rw [hsq, map_add]
        simp only [add_mul, mul_add, hsq]
        abel
  exact add_right_cancel (add_left_cancel h)

/-- In characteristic zero the symmetrized-product identity implies the
same square identity, also in the absence of a unit. -/
theorem map_mul_self_of_map_mul_add_mul (f : A →ₗ[R] B)
    (hJordan : ∀ a b, f (a * b + b * a) = f a * f b + f b * f a) (a : A) :
    f (a * a) = f a * f a := by
  have h := hJordan a a
  rw [← two_smul R, map_smul, ← two_smul R] at h
  have hi := congrArg (fun z : B => (2 : R)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), one_smul] using hi

/-- The quadratic Jordan identity uses the actual two arguments of the
linear map. It requires no product-preservation hypothesis. -/
theorem map_mul_mul_of_map_mul_self (f : A →ₗ[R] B)
    (hsq : ∀ a, f (a * a) = f a * f a) (a b : A) :
    f (a * b * a) = f a * f b * f a := by
  have h : (2 : R) • f (a * b * a) = (2 : R) • (f a * f b * f a) := by
    calc
      _ = f ((a * (a * b + b * a) + (a * b + b * a) * a) -
          (a * a * b + b * (a * a))) := by
        rw [show (a * (a * b + b * a) + (a * b + b * a) * a) -
            (a * a * b + b * (a * a)) = (2 : R) • (a * b * a) by
          simp only [two_smul, add_mul, mul_add, mul_assoc]
          abel, map_smul]
      _ = _ := by
        rw [map_sub, f.map_mul_add_mul_of_map_mul_self hsq,
          f.map_mul_add_mul_of_map_mul_self hsq,
          f.map_mul_add_mul_of_map_mul_self hsq, hsq]
        simp only [two_smul, add_mul, mul_add, mul_assoc]
        abel
  have hi := congrArg (fun z : B => (2 : R)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : R) ≠ 0), one_smul] using hi

end LinearMap
