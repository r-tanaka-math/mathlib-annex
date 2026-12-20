/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.Orthogonality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # BJ orthogonality under complex-linear and conjugate-linear isometries -/

set_option autoImplicit false

universe u v

namespace LinearIsometry

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Surjectivity of the vector map is unnecessary for the linear isometric
embedding form. The scalar quantifier remains all of `ℂ`. -/
theorem birkhoffJamesOrthogonal_map_iff (f : E →ₗᵢ[ℂ] F) (x y : E) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ (f x) (f y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y := by
  unfold NormedSpace.BirkhoffJamesOrthogonal
  simp only [← f.map_smul, ← f.map_add, f.norm_map]

/-- Conjugation is a bijection of the complex scalar field, so a
conjugate-linear isometric embedding also preserves and reflects complex BJ. -/
theorem birkhoffJamesOrthogonal_map_conj_iff (f : E →ₗᵢ⋆[ℂ] F) (x y : E) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ (f x) (f y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y := by
  constructor
  · intro h c
    calc
      ‖x‖ = ‖f x‖ := (f.norm_map x).symm
      _ ≤ ‖f x + star c • f y‖ := h (star c)
      _ = ‖f (x + c • y)‖ := by
        simp only [f.map_add, f.map_smulₛₗ, starRingEnd_apply]
      _ = ‖x + c • y‖ := f.norm_map _
  · intro h c
    have hc := h (star c)
    calc
      ‖f x‖ = ‖x‖ := f.norm_map x
      _ ≤ ‖x + star c • y‖ := hc
      _ = ‖f (x + star c • y)‖ := (f.norm_map _).symm
      _ = ‖f x + c • f y‖ := by
        simp only [f.map_add, f.map_smulₛₗ, starRingEnd_apply, star_star]

end LinearIsometry

namespace LinearIsometryEquiv

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem birkhoffJamesOrthogonal_map_iff (f : E ≃ₗᵢ[ℂ] F) (x y : E) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ (f x) (f y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y :=
  f.toLinearIsometry.birkhoffJamesOrthogonal_map_iff x y

theorem birkhoffJamesOrthogonal_map_conj_iff (f : E ≃ₗᵢ⋆[ℂ] F) (x y : E) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ (f x) (f y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y :=
  f.toLinearIsometry.birkhoffJamesOrthogonal_map_conj_iff x y

end LinearIsometryEquiv
