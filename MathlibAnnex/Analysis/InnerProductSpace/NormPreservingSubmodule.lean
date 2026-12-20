/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Contraction
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith

/-!
# The linear subspace on which a contraction preserves norms

The subspace is the actual kernel of `R†R - 1`. No spectral decomposition or
finite-dimensional hypothesis is required.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def normPreservingSubmodule (R : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.ker ((R.adjoint.comp R).toLinearMap - LinearMap.id)

theorem mem_normPreservingSubmodule_iff_adjoint_apply (R : H →L[ℂ] H) (x : H) :
    x ∈ R.normPreservingSubmodule ↔ R.adjoint (R x) = x := by
  change R.adjoint (R x) - x = 0 ↔ _
  exact sub_eq_zero

theorem norm_map_eq_of_mem_normPreservingSubmodule
    (R : H →L[ℂ] H) {x : H} (hx : x ∈ R.normPreservingSubmodule) :
    ‖R x‖ = ‖x‖ := by
  have hfix := (R.mem_normPreservingSubmodule_iff_adjoint_apply x).1 hx
  have hsq := congrArg (RCLike.re (K := ℂ)) (congrArg (inner ℂ x) hfix)
  rw [R.adjoint_inner_right, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hsq
  nlinarith [norm_nonneg x, norm_nonneg (R x)]

theorem mem_normPreservingSubmodule_iff_norm_map_eq
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (x : H) :
    x ∈ R.normPreservingSubmodule ↔ ‖R x‖ = ‖x‖ := by
  constructor
  · exact R.norm_map_eq_of_mem_normPreservingSubmodule
  · intro hx
    apply (R.mem_normPreservingSubmodule_iff_adjoint_apply x).2
    exact R.adjoint_apply_apply_eq_of_norm_le_one_of_norm_map_eq hR x hx

theorem span_le_normPreservingSubmodule
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) {S : Set H}
    (hS : ∀ x ∈ S, ‖R x‖ = ‖x‖) : Submodule.span ℂ S ≤ R.normPreservingSubmodule := by
  apply Submodule.span_le.mpr
  intro x hx
  exact (R.mem_normPreservingSubmodule_iff_norm_map_eq hR x).2 (hS x hx)

theorem norm_map_eq_of_mem_span
    (R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) {S : Set H}
    (hS : ∀ x ∈ S, ‖R x‖ = ‖x‖) {x : H} (hx : x ∈ Submodule.span ℂ S) :
    ‖R x‖ = ‖x‖ :=
  R.norm_map_eq_of_mem_normPreservingSubmodule ((R.span_le_normPreservingSubmodule hR hS) hx)

theorem inner_map_map_eq_of_mem_normPreservingSubmodule
    (R : H →L[ℂ] H) (x y : H) (hy : y ∈ R.normPreservingSubmodule) :
    inner ℂ (R x) (R y) = inner ℂ x y := by
  rw [← R.adjoint_inner_right x (R y),
    (R.mem_normPreservingSubmodule_iff_adjoint_apply y).1 hy]

/-- Restriction to the actual fixed subspace is a linear isometry. -/
def normPreservingSubmoduleIsometry (R : H →L[ℂ] H) :
    R.normPreservingSubmodule →ₗᵢ[ℂ] H where
  toLinearMap := R.toLinearMap.comp R.normPreservingSubmodule.subtype
  norm_map' x := R.norm_map_eq_of_mem_normPreservingSubmodule x.property

@[simp] theorem normPreservingSubmoduleIsometry_apply
    (R : H →L[ℂ] H) (x : R.normPreservingSubmodule) :
    R.normPreservingSubmoduleIsometry x = R x.val := rfl

end ContinuousLinearMap
