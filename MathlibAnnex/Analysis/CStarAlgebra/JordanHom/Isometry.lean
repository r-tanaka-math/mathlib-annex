/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Algebra.Jordan.LinearMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Ring

/-!
# Automatic contractivity and isometry for nonunital Jordan star maps

A complex-linear map preserving star and squares is positive and therefore
bounded. The quadratic Jordan identity preserves `a * star a * a`.
Its norm is the cube of the norm of `a`; iterating this identity forces
contractivity. For an algebraic linear equivalence the literal inverse
has the same identities, and the two inequalities give an isometry.

No unit, continuity, norm bound, order instance, dimension, or nontriviality
is added to the public contractivity and isometry statements.
-/

set_option autoImplicit false
open scoped NNReal
noncomputable section

universe u v

namespace CStarRing

variable {A : Type u} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]

/-- The norm of the quadratic Jordan expression with the adjoint argument. -/
theorem norm_mul_star_mul_self (a : A) : ‖a * star a * a‖ = ‖a‖ ^ 3 := by
  apply le_antisymm
  · calc
      ‖a * star a * a‖ ≤ ‖a * star a‖ * ‖a‖ := norm_mul_le _ _
      _ = ‖a‖ ^ 3 := by rw [norm_self_mul_star]; ring
  · by_cases ha : a = 0
    · simp [ha]
    have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hself : IsSelfAdjoint (star a * a) := by
      simp only [IsSelfAdjoint, star_mul, star_star]
    have hfour : ‖star a * (a * star a * a)‖ = ‖a‖ ^ 4 := by
      calc
        _ = ‖(star a * a) * (star a * a)‖ := by simp only [mul_assoc]
        _ = ‖star a * a‖ ^ 2 := hself.norm_mul_self
        _ = ‖a‖ ^ 4 := by rw [norm_star_mul_self]; ring
    have hbound := norm_mul_le (star a) (a * star a * a)
    rw [hfour, norm_star] at hbound
    have hpow : ‖a‖ ^ 4 = ‖a‖ * ‖a‖ ^ 3 := by ring
    rw [hpow] at hbound
    exact (mul_le_mul_iff_right₀ ha').mp hbound

end CStarRing

namespace LinearMap

variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

section Ordered

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- Positivity of a nonunital star- and square-preserving linear map follows
from the actual positive square root of the source element. -/
theorem map_nonneg_of_map_star_of_map_mul_self (f : A →ₗ[ℂ] B)
    (hstar : ∀ a, f (star a) = star (f a))
    (hsq : ∀ a, f (a * a) = f a * f a) {a : A} (ha : 0 ≤ a) : 0 ≤ f a := by
  rw [← CFC.sqrt_mul_sqrt_self a ha, hsq]
  have hs : star (f (CFC.sqrt a)) = f (CFC.sqrt a) := by
    rw [← hstar, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
  simpa only [hs] using star_mul_self_nonneg (f (CFC.sqrt a))

/-- The same linear map is monotone; no continuity assumption is used. -/
theorem monotone_of_map_star_of_map_mul_self (f : A →ₗ[ℂ] B)
    (hstar : ∀ a, f (star a) = star (f a))
    (hsq : ∀ a, f (a * a) = f a * f a) : Monotone f := by
  intro a b hab
  have h := f.map_nonneg_of_map_star_of_map_mul_self hstar hsq (sub_nonneg.mpr hab)
  simpa only [map_sub, sub_nonneg] using h

end Ordered

/-- Automatic boundedness for genuinely nonunital Jordan star maps. The
spectral orders are chosen internally. -/
theorem exists_norm_apply_le_of_map_star_of_map_mul_self (f : A →ₗ[ℂ] B)
    (hstar : ∀ a, f (star a) = star (f a))
    (hsq : ∀ a, f (a * a) = f a * f a) :
    ∃ C : ℝ≥0, ∀ a, ‖f a‖ ≤ C * ‖a‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let g : A →ₚ[ℂ] B :=
    { toLinearMap := f
      monotone' := f.monotone_of_map_star_of_map_mul_self hstar hsq }
  exact g.exists_norm_apply_le

/-- Nonunital Jordan star maps are contractive. Boundedness is proved
above, and cubic iteration removes the initial arbitrary bound. -/
theorem norm_apply_le_of_map_star_of_map_mul_self (f : A →ₗ[ℂ] B)
    (hstar : ∀ a, f (star a) = star (f a))
    (hsq : ∀ a, f (a * a) = f a * f a) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  obtain ⟨C, hC⟩ := f.exists_norm_apply_le_of_map_star_of_map_mul_self hstar hsq
  by_contra! ha
  have hane : a ≠ 0 := by intro hz; simpa [hz] using ha
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr hane
  let x : A := ‖a‖⁻¹ • a
  have hx : ‖x‖ = 1 := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hapos),
      inv_mul_cancel₀ hapos.ne']
  have hfx : 1 < ‖f x‖ := by
    calc
      1 = ‖a‖⁻¹ * ‖a‖ := (inv_mul_cancel₀ hapos.ne').symm
      _ < ‖a‖⁻¹ * ‖f a‖ := mul_lt_mul_of_pos_left ha (inv_pos.mpr hapos)
      _ = ‖f x‖ := by
        rw [show f x = ‖a‖⁻¹ • f a from (f.restrictScalars ℝ).map_smul _ _]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hapos)]
  let z : ℕ → A := fun n => Nat.rec x (fun _ b => b * star b * b) n
  have hz (n : ℕ) : ‖z n‖ = 1 := by
    induction n with
    | zero => exact hx
    | succ n hn =>
        change ‖z n * star (z n) * z n‖ = 1
        rw [CStarRing.norm_mul_star_mul_self, hn, one_pow]
  have hfz (n : ℕ) : ‖f (z n)‖ = ‖f x‖ ^ (3 ^ n) := by
    induction n with
    | zero => change ‖f x‖ = ‖f x‖ ^ (3 ^ 0); simp
    | succ n hn =>
        change ‖f (z n * star (z n) * z n)‖ = ‖f x‖ ^ (3 ^ (n + 1))
        rw [f.map_mul_mul_of_map_mul_self hsq, hstar,
          CStarRing.norm_mul_star_mul_self, hn, ← pow_mul, pow_succ]
  have hbound (n : ℕ) : ‖f x‖ ^ (3 ^ n) ≤ C := by
    rw [← hfz]
    simpa only [hz, mul_one] using hC (z n)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C : ℝ) hfx
  have hnpow : n ≤ 3 ^ n := by
    clear hn
    induction n with
    | zero => simp
    | succ n hn =>
        have hp : 0 < 3 ^ n := pow_pos (by norm_num) n
        rw [pow_succ]
        omega
  have hmon := (pow_right_mono₀ hfx.le) hnpow
  exact (not_lt_of_ge (hmon.trans (hbound n))) hn

end LinearMap

namespace LinearEquiv

variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The literal algebraic inverse preserves star. -/
theorem symm_map_star_of_map_star (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a)) (b : B) :
    e.symm (star b) = star (e.symm b) := by
  apply e.injective
  rw [e.apply_symm_apply, hstar, e.apply_symm_apply]

/-- The literal algebraic inverse preserves squares. -/
theorem symm_map_mul_self_of_map_mul_self (e : A ≃ₗ[ℂ] B)
    (hsq : ∀ a, e (a * a) = e a * e a) (b : B) :
    e.symm (b * b) = e.symm b * e.symm b := by
  apply e.injective
  rw [e.apply_symm_apply, hsq, e.apply_symm_apply]

/-- The norm is forced by the algebraic Jordan star identities. -/
theorem norm_map_of_map_star_of_map_mul_self (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a))
    (hsq : ∀ a, e (a * a) = e a * e a) (a : A) : ‖e a‖ = ‖a‖ := by
  apply le_antisymm
    (e.toLinearMap.norm_apply_le_of_map_star_of_map_mul_self hstar hsq a)
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using!
    e.symm.toLinearMap.norm_apply_le_of_map_star_of_map_mul_self
      (e.symm_map_star_of_map_star hstar) (e.symm_map_mul_self_of_map_mul_self hsq) (e a)

/-- The isometric equivalence is the original algebraic equivalence. -/
def toLinearIsometryEquivOfMapStarOfMapMulSelf (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a))
    (hsq : ∀ a, e (a * a) = e a * e a) : A ≃ₗᵢ[ℂ] B where
  toLinearEquiv := e
  norm_map' := e.norm_map_of_map_star_of_map_mul_self hstar hsq

@[simp]
theorem toLinearIsometryEquivOfMapStarOfMapMulSelf_apply (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a))
    (hsq : ∀ a, e (a * a) = e a * e a) (a : A) :
    e.toLinearIsometryEquivOfMapStarOfMapMulSelf hstar hsq a = e a := rfl

@[simp]
theorem toLinearIsometryEquivOfMapStarOfMapMulSelf_symm_apply (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a))
    (hsq : ∀ a, e (a * a) = e a * e a) (b : B) :
    (e.toLinearIsometryEquivOfMapStarOfMapMulSelf hstar hsq).symm b = e.symm b := rfl

/-- The symmetric-product formulation of a Jordan star isomorphism has
the same automatic norm equality. -/
theorem norm_map_of_map_star_of_map_mul_add_mul (e : A ≃ₗ[ℂ] B)
    (hstar : ∀ a, e (star a) = star (e a))
    (hJordan : ∀ a b, e (a * b + b * a) = e a * e b + e b * e a) (a : A) :
    ‖e a‖ = ‖a‖ :=
  e.norm_map_of_map_star_of_map_mul_self hstar
    (e.toLinearMap.map_mul_self_of_map_mul_add_mul hJordan) a

end LinearEquiv
