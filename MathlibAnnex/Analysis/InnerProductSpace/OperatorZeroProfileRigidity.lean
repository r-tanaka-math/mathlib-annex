/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Proportionality
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Nonzero scalar rigidity from actual coefficient-zero profiles

These results concern the same specified bounded operators. In particular,
the scalar is not chosen independently for different vector coefficients.
It may nevertheless depend on the algebra element when the theorem is used
pointwise for a set-theoretic lifting.
-/

set_option autoImplicit false
noncomputable section

universe u v

namespace ContinuousLinearMap

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Equality of all coefficient-zero tests preserves the zero operator. -/
theorem eq_zero_iff_of_forall_inner_eq_zero_iff (A B : E →L[ℂ] F)
    (h : ∀ x y, inner ℂ y (A x) = 0 ↔ inner ℂ y (B x) = 0) :
    A = 0 ↔ B = 0 := by
  constructor
  · intro hA
    ext x
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact (h x (B x)).1 (by simp [hA])
  · intro hB
    ext x
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact (h x (A x)).2 (by simp [hB])

/-- A nonzero operator and its complete zero profile determine a unique
nonzero complex scalar multiple. No finite-dimensional or closed-range
assumption is required. -/
theorem existsUnique_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
    (A B : E →L[ℂ] F) (hA : A ≠ 0)
    (h : ∀ x y, inner ℂ y (A x) = 0 ↔ inner ℂ y (B x) = 0) :
    ∃! c : ℂ, c ≠ 0 ∧ B = c • A := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_inner_eq_zero_imp A B
    (fun x y => (h x y).1)
  have hB : B ≠ 0 := fun hB => hA ((eq_zero_iff_of_forall_inner_eq_zero_iff A B h).2 hB)
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hB
    simpa [hc0] using hc
  refine ⟨c, ⟨hc0, hc⟩, ?_⟩
  intro d hd
  exact (smul_left_injective ℂ hA) (hd.2.symm.trans hc)

/-- The existence-only form is useful when the scalar may vary with the
point being lifted. -/
theorem exists_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
    (A B : E →L[ℂ] F) (hA : A ≠ 0)
    (h : ∀ x y, inner ℂ y (A x) = 0 ↔ inner ℂ y (B x) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ B = c • A :=
  (existsUnique_ne_zero_eq_smul_of_forall_inner_eq_zero_iff A B hA h).exists

end ContinuousLinearMap
