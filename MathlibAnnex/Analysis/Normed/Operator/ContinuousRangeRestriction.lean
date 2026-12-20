/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Restricting a bounded linear equivalence to two specified isometric images

The ambient map need not be an isometry.  The restriction and its actual
inverse have operator norm bounds inherited from the same ambient map
and its inverse.  The actual image equality is an explicit input.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometry

universe u v w z t
variable {𝕜 : Type t} [NontriviallyNormedField 𝕜]
variable {E : Type u} {F : Type v} {X : Type w} {Y : Type z}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem exists_target_of_continuous_image_eq
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f) (a : E) :
    ∃ b : F, f b = T (e a) := by
  have hm : T (e a) ∈ T '' Set.range e := ⟨e a, ⟨a, rfl⟩, rfl⟩
  rw [hR] at hm
  exact hm

private theorem exists_source_of_continuous_image_eq
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f) (b : F) :
    ∃ a : E, e a = T.symm (f b) := by
  have hm : f b ∈ T '' Set.range e := by rw [hR]; exact ⟨b, rfl⟩
  obtain ⟨x, ⟨a, rfl⟩, ha⟩ := hm
  refine ⟨a, T.injective ?_⟩
  rw [T.apply_symm_apply]
  exact ha

/-- The actual restriction of the same ambient bounded equivalence. -/
def continuousRangeEquivOfImageEq
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f) : E ≃L[𝕜] F := by
  classical
  let S : E → F := fun a => Classical.choose (exists_target_of_continuous_image_eq e f T hR a)
  let R : F → E := fun b => Classical.choose (exists_source_of_continuous_image_eq e f T hR b)
  have hS (a : E) : f (S a) = T (e a) :=
    Classical.choose_spec (exists_target_of_continuous_image_eq e f T hR a)
  have hR' (b : F) : e (R b) = T.symm (f b) :=
    Classical.choose_spec (exists_source_of_continuous_image_eq e f T hR b)
  let L : E ≃ₗ[𝕜] F :=
    { toFun := S
      invFun := R
      left_inv := fun a => e.injective (by rw [hR', hS, T.symm_apply_apply])
      right_inv := fun b => f.injective (by rw [hS, hR', T.apply_symm_apply])
      map_add' := fun a b => f.injective (by rw [hS, map_add, map_add, map_add, hS, hS])
      map_smul' := fun c a => f.injective (by
        simp only [hS, map_smul, RingHom.id_apply]) }
  refine
    { toLinearEquiv := L
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact (L.toLinearMap.mkContinuous ‖T.toContinuousLinearMap‖ (fun a => by
      change ‖S a‖ ≤ ‖T.toContinuousLinearMap‖ * ‖a‖
      rw [← f.norm_map, hS]
      simpa only [e.norm_map] using! T.toContinuousLinearMap.le_opNorm (e a))).continuous
  · exact (L.symm.toLinearMap.mkContinuous ‖T.symm.toContinuousLinearMap‖ (fun b => by
      change ‖R b‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖b‖
      rw [← e.norm_map, hR']
      simpa only [f.norm_map] using! T.symm.toContinuousLinearMap.le_opNorm (f b))).continuous

@[simp]
theorem apply_continuousRangeEquivOfImageEq
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f) (a : E) :
    f (continuousRangeEquivOfImageEq e f T hR a) = T (e a) :=
  Classical.choose_spec (exists_target_of_continuous_image_eq e f T hR a)

@[simp]
theorem apply_continuousRangeEquivOfImageEq_symm
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f) (b : F) :
    e ((continuousRangeEquivOfImageEq e f T hR).symm b) = T.symm (f b) :=
  Classical.choose_spec (exists_source_of_continuous_image_eq e f T hR b)

theorem continuousRangeEquivOfImageEq_unique
    (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y) (T : X ≃L[𝕜] Y)
    (hR : T '' Set.range e = Set.range f)
    (S : E → F) (hS : ∀ a, f (S a) = T (e a)) :
    S = continuousRangeEquivOfImageEq e f T hR := by
  funext a
  apply f.injective
  exact (hS a).trans (apply_continuousRangeEquivOfImageEq e f T hR a).symm

end LinearIsometry
