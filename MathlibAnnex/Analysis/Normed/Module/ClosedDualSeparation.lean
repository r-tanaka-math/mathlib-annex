/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Complex.Basic

/-! # Membership in a norm-closed submodule by continuous annihilators -/

set_option autoImplicit false
noncomputable section

namespace Submodule

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuous annihilators detect a closed complex subspace.  Separation
is performed on the actual normed quotient, so no finite-dimensional or
reflexivity hypothesis is needed. -/
theorem mem_iff_forall_continuous_annihilator (P : Submodule ℂ E)
    (hP : IsClosed (P : Set E)) (x : E) :
    x ∈ P ↔ ∀ f : StrongDual ℂ E, (∀ y ∈ P, f y = 0) → f x = 0 := by
  constructor
  · intro hx f hf
    exact hf x hx
  · intro hx
    letI : IsClosed (P : Set E) := hP
    let q : E →L[ℂ] (E ⧸ P) :=
      { toLinearMap := P.mkQ
        cont := P.continuous_mkQ }
    by_contra hnot
    have hq : q x ≠ 0 := by
      intro hzero
      apply hnot
      exact (Submodule.Quotient.mk_eq_zero P).mp hzero
    obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hq
    have hv : ∀ y ∈ P, (g.comp q) y = 0 := by
      intro y hy
      have hzero : q y = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hy
      simp only [ContinuousLinearMap.comp_apply, hzero, map_zero]
    exact hg (hx (g.comp q) hv)

end Submodule
