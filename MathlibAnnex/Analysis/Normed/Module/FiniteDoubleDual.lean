/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The literal Banach bidual of a finite-dimensional space

The inverse of evaluation on the algebraic double dual supplies a preimage
of each continuous bidual functional. The conclusion concerns the existing
`inclusionInDoubleDual`, with no alternative bidual carrier.
-/

set_option autoImplicit false
noncomputable section

namespace NormedSpace

universe u v
variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]

theorem inclusionInDoubleDual_surjective_of_finiteDimensional :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro F
  let e : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E :=
    LinearMap.toContinuousLinearMap
  let G : Module.Dual 𝕜 (Module.Dual 𝕜 E) :=
    F.toLinearMap.comp e.toLinearMap
  let x : E := (Module.evalEquiv 𝕜 E).symm G
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change f x = F f
  have hx := Module.apply_evalEquiv_symm_apply 𝕜 E (e.symm f) G
  change (e.symm f) x = F (e (e.symm f)) at hx
  simpa only [e.apply_symm_apply] using! hx

/-- The actual canonical inclusion, bundled together with its actual inverse. -/
def finiteDoubleDualEquiv : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi (E := E) 𝕜)
    inclusionInDoubleDual_surjective_of_finiteDimensional

@[simp] theorem finiteDoubleDualEquiv_apply (x : E) :
    finiteDoubleDualEquiv (𝕜 := 𝕜) x = inclusionInDoubleDual 𝕜 E x := rfl

@[simp] theorem inclusionInDoubleDual_finiteDoubleDualEquiv_symm
    (F : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    inclusionInDoubleDual 𝕜 E ((finiteDoubleDualEquiv (𝕜 := 𝕜)).symm F) = F :=
  (finiteDoubleDualEquiv (𝕜 := 𝕜)).apply_symm_apply F

end NormedSpace
