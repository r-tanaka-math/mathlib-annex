/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.NormPreservingSubmodule

/-! # The same phase on two nonorthogonal norm-preserved vectors -/

set_option autoImplicit false
noncomputable section

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem smul_coefficients_eq_of_norm_preserving
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (U : H ≃ₗᵢ[ℂ] H)
    (x y : H) (hx : ‖x‖ = 1) (hxy : inner ℂ x y ≠ 0)
    (hRx : ‖R x‖ = ‖x‖) (hRy : ‖R y‖ = ‖y‖)
    (a b : ℂ) (ha : R x = a • U x) (hb : R y = b • U y) : a = b := by
  have hself : starRingEnd ℂ a * a = 1 := by
    have h := R.inner_map_map_eq_of_norm_le_one_of_norm_map_eq hR x x hRx
    rw [ha, inner_smul_left, inner_smul_right, U.inner_map_map,
      inner_self_eq_one_of_norm_eq_one hx, mul_one] at h
    exact h
  have hstar : starRingEnd ℂ a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hself
    exact zero_ne_one hself
  have hcross := R.inner_map_map_eq_of_norm_le_one_of_norm_map_eq hR x y hRy
  rw [ha, hb, inner_smul_left, inner_smul_right, U.inner_map_map] at hcross
  have hab : starRingEnd ℂ a * b = 1 := by
    apply mul_right_cancel₀ hxy
    simpa only [mul_assoc, one_mul] using hcross
  exact (mul_left_cancel₀ hstar (hab.trans hself.symm)).symm

theorem eq_smul_on_span_of_two_norm_preserving
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (U : H ≃ₗᵢ[ℂ] H)
    (x y : H) (hx : ‖x‖ = 1) (hxy : inner ℂ x y ≠ 0)
    (hRx : ‖R x‖ = ‖x‖) (hRy : ‖R y‖ = ‖y‖)
    (a b : ℂ) (ha : R x = a • U x) (hb : R y = b • U y)
    {z : H} (hz : z ∈ Submodule.span ℂ ({x,y} : Set H)) :
    R z = a • U z := by
  have hab := R.smul_coefficients_eq_of_norm_preserving hR U x y hx hxy hRx hRy a b ha hb
  have hspan : Submodule.span ℂ ({x,y} : Set H) ≤
      LinearMap.ker (R.toLinearMap - a • U.toLinearEquiv.toLinearMap) := by
    apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw <;> subst w
    · change R x - a • U x = 0
      exact sub_eq_zero.mpr ha
    · change R y - a • U y = 0
      rw [hb, hab, sub_self]
  have h := hspan hz
  change R z - a • U z = 0 at h
  exact sub_eq_zero.mp h

end ContinuousLinearMap
