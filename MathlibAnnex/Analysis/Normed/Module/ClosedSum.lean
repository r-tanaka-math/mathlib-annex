/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Closed sums with a quantitative splitting bound

The sum map on two closed subspaces has closed range when its two
components are bounded by the norm of their sum. The statement includes
zero spaces and does not require a Hilbert structure or a C*-algebra.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal

namespace Submodule

universe u v

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- A norm bound on both summands makes the addition map have closed
range. This is a sufficient condition for the algebraic submodule sum
itself, with no closure silently inserted into its carrier. -/
theorem isClosed_sup_of_norm_add_bound (S T : Submodule 𝕜 E)
    (hS : IsClosed (S : Set E)) (hT : IsClosed (T : Set E))
    (C : ℝ≥0)
    (hC : ∀ (x : S) (y : T), max ‖(x : E)‖ ‖(y : E)‖ ≤ C * ‖(x : E) + (y : E)‖) :
    IsClosed ((S ⊔ T : Submodule 𝕜 E) : Set E) := by
  letI : CompleteSpace S := hS.completeSpace_coe
  letI : CompleteSpace T := hT.completeSpace_coe
  let f : S × T →L[𝕜] E := S.subtypeL.coprod T.subtypeL
  have hf : AntilipschitzWith C f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have h := hC (x.1 - y.1) (x.2 - y.2)
    change max ‖(x.1 : E) - (y.1 : E)‖ ‖(x.2 : E) - (y.2 : E)‖ ≤
      C * ‖((x.1 : E) - (y.1 : E)) + ((x.2 : E) - (y.2 : E))‖ at h
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    simpa only [dist_eq_norm, f,
      ContinuousLinearMap.coprod_apply, Submodule.subtypeL_apply,
      show ∀ a b c d : E, (a - b) + (c - d) = (a + c) - (b + d) by
        intros; abel] using h
  have hr : Set.range f = ((S ⊔ T : Submodule 𝕜 E) : Set E) := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨x, x.property, y, y.property, rfl⟩
    · intro hz
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  rw [← hr]
  exact hf.isClosed_range f.uniformContinuous

end Submodule
