/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Unit representatives of complex projective rays

The representative is chosen from the existing projectivization quotient and
then normalized. Neither a basis nor completeness is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A norm-one representative of an actual complex projective ray. -/
def unitRepresentative (p : ℙ ℂ H) : H :=
  (‖p.rep‖⁻¹ : ℂ) • p.rep

@[simp]
theorem norm_unitRepresentative (p : ℙ ℂ H) : ‖p.unitRepresentative‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℂ) p.rep_nonzero

theorem unitRepresentative_ne_zero (p : ℙ ℂ H) : p.unitRepresentative ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitRepresentative]; exact one_ne_zero)

@[simp]
theorem mk_unitRepresentative (p : ℙ ℂ H) :
    Projectivization.mk ℂ p.unitRepresentative p.unitRepresentative_ne_zero = p := by
  apply Eq.trans _ p.mk_rep
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    ⟨(‖p.rep‖⁻¹ : ℂ), rfl⟩

/-- Normalizing a ray representative does not change its one-dimensional submodule. -/
@[simp]
theorem span_unitRepresentative (p : ℙ ℂ H) :
    Submodule.span ℂ {p.unitRepresentative} = p.submodule := by
  simpa only [Projectivization.submodule_mk] using
    congrArg Projectivization.submodule p.mk_unitRepresentative

/-- Two chosen unit representatives determine the same ray precisely when
their one-dimensional submodules agree. -/
theorem span_unitRepresentative_eq_iff (p q : ℙ ℂ H) :
    Submodule.span ℂ {p.unitRepresentative} =
      Submodule.span ℂ {q.unitRepresentative} ↔ p = q := by
  rw [span_unitRepresentative, span_unitRepresentative]
  exact Projectivization.submodule_injective.eq_iff

/-- The ray of the normalized version of any nonzero vector is unchanged. -/
theorem mk_normalized (x : H) (hx : x ≠ 0) :
    Projectivization.mk ℂ ((‖x‖⁻¹ : ℂ) • x)
        (norm_ne_zero_iff.mp (ne_of_eq_of_ne (norm_smul_inv_norm (𝕜 := ℂ) hx) one_ne_zero)) =
      Projectivization.mk ℂ x hx := by
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    ⟨(‖x‖⁻¹ : ℂ), rfl⟩

theorem span_normalized (x : H) (hx : x ≠ 0) :
    Submodule.span ℂ {((‖x‖⁻¹ : ℂ) • x)} = Submodule.span ℂ {x} := by
  simpa only [Projectivization.submodule_mk] using
    congrArg Projectivization.submodule (mk_normalized x hx)

end Projectivization
