/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Restricting an ambient linear isometry to two specified actual images

The image equality is an explicit hypothesis. Both functions are chosen
only in those actual images and are uniquely determined by the two
inclusion diagrams. The inverse diagram uses the same ambient inverse.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometry

universe u v w z t
variable {𝕜 : Type t} [NormedField 𝕜]
variable {E : Type u} {F : Type v} {X : Type w} {Y : Type z}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem exists_target_of_image_eq (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f) (a : E) :
    ∃ b : F, f b = T (e a) := by
  have hm : T (e a) ∈ T '' Set.range e := ⟨e a, ⟨a, rfl⟩, rfl⟩
  rw [hR] at hm
  exact hm

private theorem exists_source_of_image_eq (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f) (b : F) :
    ∃ a : E, e a = T.symm (f b) := by
  have hm : f b ∈ T '' Set.range e := by
    rw [hR]
    exact ⟨b, rfl⟩
  obtain ⟨x, ⟨a, rfl⟩, ha⟩ := hm
  refine ⟨a, ?_⟩
  apply T.injective
  rw [T.apply_symm_apply]
  exact ha

/-- An actual image equality supplies the restriction and its actual inverse. -/
def rangeEquivOfImageEq (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f) : E ≃ₗᵢ[𝕜] F := by
  classical
  let S : E → F := fun a => Classical.choose (exists_target_of_image_eq e f T hR a)
  let R : F → E := fun b => Classical.choose (exists_source_of_image_eq e f T hR b)
  have hS (a : E) : f (S a) = T (e a) :=
    Classical.choose_spec (exists_target_of_image_eq e f T hR a)
  have hT (b : F) : e (R b) = T.symm (f b) :=
    Classical.choose_spec (exists_source_of_image_eq e f T hR b)
  exact {
    toFun := S
    invFun := R
    left_inv := fun a => e.injective (by rw [hT, hS, T.symm_apply_apply])
    right_inv := fun b => f.injective (by rw [hS, hT, T.apply_symm_apply])
    map_add' := fun a b => f.injective (by rw [hS, map_add, map_add, map_add, hS, hS])
    map_smul' := fun c a => f.injective (by
      simp only [hS, map_smul, RingHom.id_apply])
    norm_map' := fun a => by
      calc
        ‖S a‖ = ‖f (S a)‖ := (f.norm_map _).symm
        _ = ‖T (e a)‖ := by rw [hS]
        _ = ‖a‖ := (T.norm_map _).trans (e.norm_map a) }

/-- The forward diagram characterizes the actual chosen function. -/
theorem apply_rangeEquivOfImageEq (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f) (a : E) :
    f (rangeEquivOfImageEq e f T hR a) = T (e a) :=
  Classical.choose_spec (exists_target_of_image_eq e f T hR a)

/-- The reverse diagram uses the literal inverse of the same `T`. -/
theorem apply_rangeEquivOfImageEq_symm (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f) (b : F) :
    e ((rangeEquivOfImageEq e f T hR).symm b) = T.symm (f b) :=
  Classical.choose_spec (exists_source_of_image_eq e f T hR b)

theorem rangeEquivOfImageEq_unique (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR : T '' Set.range e = Set.range f)
    (S : E → F) (hS : ∀ a, f (S a) = T (e a)) :
    S = rangeEquivOfImageEq e f T hR := by
  funext a
  apply f.injective
  exact (hS a).trans (apply_rangeEquivOfImageEq e f T hR a).symm

/-- The constructed function is independent of a proof of the same image equality. -/
theorem rangeEquivOfImageEq_congr (e : E →ₗᵢ[𝕜] X) (f : F →ₗᵢ[𝕜] Y)
    (T : X ≃ₗᵢ[𝕜] Y) (hR hR' : T '' Set.range e = Set.range f) :
    rangeEquivOfImageEq e f T hR = rangeEquivOfImageEq e f T hR' := by
  ext a
  apply f.injective
  rw [apply_rangeEquivOfImageEq]

end LinearIsometry
