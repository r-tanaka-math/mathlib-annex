/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Quaternion
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochUnitary

/-!
# The actual unit imaginary quaternion sphere

This is a subtype of Mathlib's real quaternion algebra. Its equivalence with
the actual Bloch coordinate sphere uses the imaginary coordinates and the
native quaternion norm; it does not postulate a rotation supplier.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

abbrev ImaginaryUnit := {q : ℍ // q.re = 0 ∧ ‖q‖ = 1}

theorem normSq_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : normSq q = 1 := by
  rw [normSq_eq_norm_mul_self, hq, one_mul]

theorem mul_star_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [self_mul_star, normSq_eq_one_of_norm_eq_one hq]
  rfl

theorem star_mul_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [star_mul_self, normSq_eq_one_of_norm_eq_one hq]
  rfl

namespace ImaginaryUnit

@[simp] theorem re_eq_zero (x : ImaginaryUnit) : (x : ℍ).re = 0 := x.property.1
@[simp] theorem norm_eq_one (x : ImaginaryUnit) : ‖(x : ℍ)‖ = 1 := x.property.2
@[simp] theorem normSq_eq_one (x : ImaginaryUnit) : normSq (x : ℍ) = 1 :=
  normSq_eq_one_of_norm_eq_one x.property.2

theorem ne_zero (x : ImaginaryUnit) : (x : ℍ) ≠ 0 := by
  intro h
  have hn := x.norm_eq_one
  rw [h, norm_zero] at hn
  norm_num at hn

@[simp] theorem star_eq_neg (x : ImaginaryUnit) : star (x : ℍ) = -(x : ℍ) :=
  Quaternion.star_eq_neg.mpr x.re_eq_zero

@[simp] theorem mul_self (x : ImaginaryUnit) : (x : ℍ) * x = -1 := by
  have h := Quaternion.sq_eq_neg_normSq.mpr x.re_eq_zero
  simpa only [sq, x.normSq_eq_one, Quaternion.coe_one] using h

def antipode (x : ImaginaryUnit) : ImaginaryUnit :=
  ⟨-(x : ℍ), by simp only [Quaternion.re_neg, x.re_eq_zero, neg_zero],
    by rw [norm_neg, x.norm_eq_one]⟩

@[simp] theorem coe_antipode (x : ImaginaryUnit) : (x.antipode : ℍ) = -(x : ℍ) := rfl

@[simp] theorem antipode_antipode (x : ImaginaryUnit) : x.antipode.antipode = x := by
  apply Subtype.ext
  simp

theorem imaginary_sq_sum (x : ImaginaryUnit) :
    (x : ℍ).imI ^ 2 + (x : ℍ).imJ ^ 2 + (x : ℍ).imK ^ 2 = 1 := by
  have h := x.normSq_eq_one
  simpa only [Quaternion.normSq_def', x.re_eq_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] using h

/-- The actual Bloch coordinate point associated to a pure imaginary unit. -/
def toBlochSphere (x : ImaginaryUnit) : Projectivization.BlochSphere :=
  ⟨(x : ℍ).imI, (x : ℍ).imJ, (x : ℍ).imK, x.imaginary_sq_sum⟩

def ofBlochSphere (p : Projectivization.BlochSphere) : ImaginaryUnit := by
  let q : ℍ := ⟨0, p.x, p.y, p.z⟩
  refine ⟨q, rfl, ?_⟩
  have hq : normSq q = 1 := by
    simpa [q, Quaternion.normSq_def'] using p.sq_norm
  rw [Quaternion.normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg q]

@[simp] theorem ofBlochSphere_val (p : Projectivization.BlochSphere) :
    (ofBlochSphere p : ℍ) = ⟨0, p.x, p.y, p.z⟩ := rfl

@[simp] theorem toBlochSphere_ofBlochSphere (p : Projectivization.BlochSphere) :
    toBlochSphere (ofBlochSphere p) = p := by
  ext <;> rfl

@[simp] theorem ofBlochSphere_toBlochSphere (x : ImaginaryUnit) :
    ofBlochSphere (toBlochSphere x) = x := by
  apply Subtype.ext
  apply Quaternion.ext
  · exact x.re_eq_zero.symm
  · rfl
  · rfl
  · rfl

def blochSphereEquiv : ImaginaryUnit ≃ Projectivization.BlochSphere where
  toFun := toBlochSphere
  invFun := ofBlochSphere
  left_inv := ofBlochSphere_toBlochSphere
  right_inv := toBlochSphere_ofBlochSphere

@[simp] theorem toBlochSphere_antipode (x : ImaginaryUnit) :
    toBlochSphere x.antipode = (toBlochSphere x).antipode := by
  ext <;> rfl

@[simp] theorem ofBlochSphere_antipode (p : Projectivization.BlochSphere) :
    ofBlochSphere p.antipode = (ofBlochSphere p).antipode := by
  apply Subtype.ext
  ext <;> simp [ofBlochSphere_val, ImaginaryUnit.antipode,
    Projectivization.BlochSphere.antipode]

/-- Centralizing a unit imaginary quaternion is exactly lying in its real
complex line. The coefficient is explicit, so no spanning assertion is an
input assumption. -/
theorem eq_re_smul_one_add_imaginary_smul_of_commute (y : ImaginaryUnit) (q : ℍ)
    (hq : (y : ℍ) * q = q * y) :
    q = q.re • (1 : ℍ) +
      ((y : ℍ).imI * q.imI + (y : ℍ).imJ * q.imJ + (y : ℍ).imK * q.imK) • (y : ℍ) := by
  have hi := congrArg QuaternionAlgebra.imI hq
  have hj := congrArg QuaternionAlgebra.imJ hq
  have hk := congrArg QuaternionAlgebra.imK hq
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    y.re_eq_zero, zero_mul, mul_zero, zero_add, add_zero] at hi hj hk
  have hcI : (y : ℍ).imJ * q.imK - (y : ℍ).imK * q.imJ = 0 := by nlinarith [hi]
  have hcJ : (y : ℍ).imK * q.imI - (y : ℍ).imI * q.imK = 0 := by nlinarith [hj]
  have hcK : (y : ℍ).imI * q.imJ - (y : ℍ).imJ * q.imI = 0 := by nlinarith [hk]
  have hn := y.imaginary_sq_sum
  ext
  · simp [y.re_eq_zero]
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one,
      smul_eq_mul, mul_zero, zero_add]
    linear_combination -(q.imI * hn) - (y : ℍ).imJ * hcK + (y : ℍ).imK * hcJ
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_one,
      smul_eq_mul, mul_zero, zero_add]
    linear_combination -(q.imJ * hn) + (y : ℍ).imI * hcK - (y : ℍ).imK * hcI
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_one,
      smul_eq_mul, mul_zero, zero_add]
    linear_combination -(q.imK * hn) - (y : ℍ).imI * hcJ + (y : ℍ).imJ * hcI

theorem commute_iff_exists_real_span (y : ImaginaryUnit) (q : ℍ) :
    (y : ℍ) * q = q * y ↔ ∃ a b : ℝ, q = a • (1 : ℍ) + b • (y : ℍ) := by
  constructor
  · intro h
    exact ⟨q.re, (y : ℍ).imI * q.imI + (y : ℍ).imJ * q.imJ + (y : ℍ).imK * q.imK,
      eq_re_smul_one_add_imaginary_smul_of_commute y q h⟩
  · rintro ⟨a, b, rfl⟩
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]

end ImaginaryUnit

end Quaternion
