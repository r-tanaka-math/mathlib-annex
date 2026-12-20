/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Module

/-!
# Mixed range values from diagonal quadratic values

Complex polarization is applied to the actual range of the specified
nonunital star-algebra homomorphism. No density, faithfulness, unit, or
selfadjointness of the inserted operator is required for this algebraic
range statement.
-/

set_option autoImplicit false
noncomputable section

namespace NonUnitalStarAlgHom

universe u v
variable {A : Type u} {D : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- Polarization recovers each mixed value from four actual original
diagonal preimages, with the same homomorphism and inserted operator. -/
theorem mul_mul_mem_range_of_quadratic (f : A →⋆ₙₐ[ℂ] D) (X : D)
    (hquad : ∀ a : A, star (f a) * X * f a ∈ Set.range f) (a b : A) :
    f a * X * f b ∈ Set.range f := by
  obtain ⟨c₁, hc₁⟩ := hquad (star a + b)
  obtain ⟨c₂, hc₂⟩ := hquad (star a - b)
  obtain ⟨c₃, hc₃⟩ := hquad (star a + Complex.I • b)
  obtain ⟨c₄, hc₄⟩ := hquad (star a - Complex.I • b)
  refine ⟨(1 / 4 : ℂ) • ((c₁ - c₂) - Complex.I • (c₃ - c₄)), ?_⟩
  rw [map_smul, map_sub, map_sub, map_smul, map_sub, hc₁, hc₂, hc₃, hc₄]
  simp only [map_add, map_sub, map_smul, map_star, star_add, star_sub, star_smul,
    star_star, Complex.star_def, Complex.conj_I, mul_add, mul_sub, add_mul, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
    neg_mul, mul_neg, Complex.I_mul_I, one_smul, neg_smul, mul_assoc]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

end NonUnitalStarAlgHom
