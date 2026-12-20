/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith

/-! # Inner products under conjugate-linear isometric equivalences -/

@[expose] public section

set_option autoImplicit false

namespace LinearIsometryEquiv

universe u v
variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- An antiunitary conjugates the complex inner product. The proof uses only
additivity, norm preservation and conjugate scalar action. -/
theorem inner_map_map_conj (U : H ≃ₗᵢ⋆[ℂ] K) (x y : H) :
    inner ℂ (U x) (U y) = star (inner ℂ x y) := by
  have hre (a b : H) :
      (inner ℂ (U a) (U b)).re = (inner ℂ a b).re := by
    have h := norm_add_sq (𝕜 := ℂ) (U a) (U b)
    rw [← map_add, U.norm_map, U.norm_map, U.norm_map] at h
    linarith! [norm_add_sq (𝕜 := ℂ) a b]
  apply Complex.ext
  · simpa only [Complex.star_def, Complex.conj_re] using hre x y
  · have h := hre x (Complex.I • y)
    rw [map_smulₛₗ, starRingEnd_apply] at h
    simp only [inner_smul_right,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at h
    simpa only [Complex.star_def, Complex.conj_im] using h

end LinearIsometryEquiv
