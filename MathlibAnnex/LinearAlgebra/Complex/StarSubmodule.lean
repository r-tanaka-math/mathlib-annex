/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Complex ranges determined by self-adjoint values

The real and imaginary parts are the actual existing Mathlib maps. These
lemmas need only star modules, not completeness, a norm, or a C*-algebra.
-/

set_option autoImplicit false
noncomputable section

universe u v
variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

namespace Submodule

/-- A complex submodule closed under star contains the real part of each
of its elements, on the same ambient carrier. -/
theorem realPart_mem_of_star_mem (S : Submodule ℂ A)
    (hstar : ∀ a ∈ S, star a ∈ S) {a : A} (ha : a ∈ S) :
    (realPart a : A) ∈ S := by
  rw [realPart_apply_coe, ← Complex.coe_smul]
  exact S.smul_mem _ (S.add_mem ha (hstar a ha))

theorem imaginaryPart_mem_of_star_mem (S : Submodule ℂ A)
    (hstar : ∀ a ∈ S, star a ∈ S) {a : A} (ha : a ∈ S) :
    (imaginaryPart a : A) ∈ S := by
  rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
  exact S.smul_mem _ (S.smul_mem _ (S.sub_mem ha (hstar a ha)))

/-- Real and imaginary part membership is equivalent to original
membership when the complex submodule is closed under star. -/
theorem mem_iff_realPart_and_imaginaryPart (S : Submodule ℂ A)
    (hstar : ∀ a ∈ S, star a ∈ S) (a : A) :
    a ∈ S ↔ (realPart a : A) ∈ S ∧ (imaginaryPart a : A) ∈ S := by
  constructor
  · intro ha
    exact ⟨S.realPart_mem_of_star_mem hstar ha, S.imaginaryPart_mem_of_star_mem hstar ha⟩
  · rintro ⟨hr, hi⟩
    rw [← realPart_add_I_smul_imaginaryPart a]
    exact S.add_mem hr (S.smul_mem Complex.I hi)

end Submodule

namespace LinearMap

variable {B : Type v} [AddCommGroup B] [Module ℂ B]

/-- A linear-map range inclusion follows from the actual self-adjoint
values by the real/imaginary decomposition, with no topological hypothesis. -/
theorem range_le_of_forall_isSelfAdjoint (f : A →ₗ[ℂ] B) (S : Submodule ℂ B)
    (h : ∀ a : A, IsSelfAdjoint a → f a ∈ S) : f.range ≤ S := by
  rintro _ ⟨a, rfl⟩
  rw [← realPart_add_I_smul_imaginaryPart a, map_add, map_smul]
  exact S.add_mem (h _ (realPart a).property)
    (S.smul_mem Complex.I (h _ (imaginaryPart a).property))

end LinearMap
