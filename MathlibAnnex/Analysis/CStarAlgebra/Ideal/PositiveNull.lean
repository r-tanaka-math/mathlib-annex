/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import MathlibAnnex.Analysis.CStarAlgebra.State.NonUnitalApproximation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The null left ideal of a positive functional

Cauchy--Schwarz is used before any GNS choice. The carrier is precisely
`{x | phi (star x * x) = 0}`. Multiplication is allowed on the left only;
the proof does not assert that the represented operator is zero.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ComplexOrder Topology

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- A positive functional vanishes at `x* x` precisely when all sesquilinear
coefficients with `x` in the second slot vanish. -/
theorem apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a) (x : A) :
    phi (star x * x) = 0 ↔ ∀ y : A, phi (star y * x) = 0 := by
  constructor
  · intro hx y
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hx, Complex.zero_re, Real.sqrt_zero, mul_zero] using
      norm_apply_star_mul_le phi hphi y x
  · intro hx
    exact hx x

/-- The actual null carrier of a positive continuous functional is a closed
left ideal, without a norm-one, unit, or nonzero hypothesis. -/
def positiveFunctionalNullIdeal
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a) :
    ClosedLeftIdeal A where
  toSubmodule :=
    { carrier := {x : A | phi (star x * x) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        apply (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
          phi hphi (x + y)).mpr
        intro z
        rw [mul_add, map_add,
          (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
            phi hphi x).mp hx z,
          (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
            phi hphi y).mp hy z, add_zero]
      smul_mem' := by
        intro c x hx
        apply (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
          phi hphi (c • x)).mpr
        intro z
        rw [mul_smul_comm, map_smul,
          (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
            phi hphi x).mp hx z, smul_zero] }
  mul_mem_left' := by
    intro a x hx
    apply (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
      phi hphi (a * x)).mpr
    intro y
    have hz := (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero
      phi hphi x).mp hx (star a * y)
    simpa only [star_mul, star_star, mul_assoc] using hz
  isClosed' := by
    exact isClosed_eq
      (phi.continuous.comp (continuous_star.mul continuous_id)) continuous_const

@[simp]
theorem mem_positiveFunctionalNullIdeal
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a) (x : A) :
    x ∈ positiveFunctionalNullIdeal phi hphi ↔ phi (star x * x) = 0 := Iff.rfl

/-- Norm closure is proved for the actual quadratic zero set. -/
theorem isClosed_setOf_apply_star_mul_self_eq_zero
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a) :
    IsClosed {x : A | phi (star x * x) = 0} :=
  (positiveFunctionalNullIdeal phi hphi).isClosed

/-- A positive functional vanishes on its null left ideal. The nonunital
step is supplied by the actual increasing approximate unit. -/
theorem apply_eq_zero_of_mem_positiveFunctionalNullIdeal
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a)
    {x : A} (hx : x ∈ positiveFunctionalNullIdeal phi hphi) : phi x = 0 := by
  have hcross :=
    (apply_star_mul_self_eq_zero_iff_forall_apply_star_mul_eq_zero phi hphi x).mp hx
  have hleft := (CStarAlgebra.increasingApproximateUnit A).tendsto_mul_right x
  have ht : Tendsto (fun e : A => phi (e * x))
      (CStarAlgebra.approximateUnit A) (𝓝 (phi x)) :=
    (phi.continuous.tendsto _).comp hleft
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [(CStarAlgebra.increasingApproximateUnit A).eventually_nonneg]
    with e he
  simpa only [he.isSelfAdjoint.star_eq] using (hcross e).symm

/-- The square root of a positive element belongs to the null ideal exactly
when the functional vanishes at that element. -/
theorem sqrt_mem_positiveFunctionalNullIdeal_iff
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a)
    (a : A) (ha : 0 ≤ a) :
    CFC.sqrt a ∈ positiveFunctionalNullIdeal phi hphi ↔ phi a = 0 := by
  change phi (star (CFC.sqrt a) * CFC.sqrt a) = 0 ↔ phi a = 0
  rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]

/-- Positivity alone makes the null ideal independent of its proof argument. -/
theorem positiveFunctionalNullIdeal_congr
    {phi psi : A →L[ℂ] ℂ}
    (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a)
    (hpsi : ∀ a : A, 0 ≤ a → 0 ≤ psi a) (h : phi = psi) :
    positiveFunctionalNullIdeal phi hphi = positiveFunctionalNullIdeal psi hpsi := by
  apply ClosedLeftIdeal.ext
  intro x
  simp only [mem_positiveFunctionalNullIdeal, h]

end MathlibAnnex.Analysis.CStarAlgebra
