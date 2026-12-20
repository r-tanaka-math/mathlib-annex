/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.MatrixCoefficient.Kernel
import Mathlib.Tactic

/-!
# Zero tests for matrix coefficients under changes of representative

The operator is arbitrary. These facts do not depend on a C-star algebra,
representation, irreducibility, or completeness of the Hilbert space.
-/

set_option autoImplicit false

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Vanishing is unchanged when each vector is replaced on its own complex
line. No nonzero assumption is needed for this statement about equal spans. -/
theorem inner_eq_zero_iff_of_span_eq_and_span_eq
    (X : H →L[ℂ] H) {xi eta zeta theta : H}
    (hxi : Submodule.span ℂ {xi} = Submodule.span ℂ {zeta})
    (heta : Submodule.span ℂ {eta} = Submodule.span ℂ {theta}) :
    inner ℂ eta (X xi) = 0 ↔ inner ℂ theta (X zeta) = 0 := by
  have aux : ∀ (x y z t : H),
      Submodule.span ℂ {x} = Submodule.span ℂ {z} →
      Submodule.span ℂ {y} = Submodule.span ℂ {t} →
      inner ℂ t (X z) = 0 → inner ℂ y (X x) = 0 := by
    intro x y z t hx hy hzero
    have hxmem : x ∈ Submodule.span ℂ {z} := by
      rw [← hx]
      exact Submodule.mem_span_singleton_self x
    have hymem : y ∈ Submodule.span ℂ {t} := by
      rw [← hy]
      exact Submodule.mem_span_singleton_self y
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hymem
    simp only [map_smul, inner_smul_left, inner_smul_right, hzero, mul_zero]
  exact ⟨aux zeta theta xi eta hxi.symm heta.symm,
    aux xi eta zeta theta hxi heta⟩

/-- Both coefficients can be normalized without changing their zero test.
The zero-vector cases are handled separately when this is used below. -/
theorem inner_smul_inv_norm_eq_zero_iff (X : H →L[ℂ] H)
    {xi eta : H} (hxi : xi ≠ 0) (heta : eta ≠ 0) :
    inner ℂ ((‖eta‖⁻¹ : ℂ) • eta) (X ((‖xi‖⁻¹ : ℂ) • xi)) = 0 ↔
      inner ℂ eta (X xi) = 0 := by
  have hxiC : (‖xi‖⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hxi)
  have hetaC : (‖eta‖⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr heta)
  change X ∈ (InnerProductSpace.matrixCoefficient ℂ
      ((‖xi‖⁻¹ : ℂ) • xi) ((‖eta‖⁻¹ : ℂ) • eta)).ker ↔
    X ∈ (InnerProductSpace.matrixCoefficient ℂ xi eta).ker
  rw [InnerProductSpace.ker_matrixCoefficient_smul_left hxiC,
    InnerProductSpace.ker_matrixCoefficient_smul_right hetaC]

end ContinuousLinearMap
