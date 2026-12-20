/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Algebra.Jordan.Submodule
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Associative ideal membership from a Jordan-stable range

The algebraic identity
`x * (y * x - x * y) + (y * x - x * y) * x = y * x² - x² * y`
shows that a complex submodule stable under Jordan multiplication contains
every left multiple of the square of one of its elements.  For the range
of a square-preserving linear map from a C-star algebra, the four-positive-
elements decomposition and actual positive square roots remove the square.

Thus an isometric, square-preserving map whose actual range is a Jordan
ideal has an actual norm-closed associative left-ideal range.  No central
decomposition of a Jordan map and no ideal-preservation field is used.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped BigOperators

namespace LinearMap

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section AlgebraicRange

variable [NonUnitalRing B] [Module ℂ B] [SMulCommClass ℂ B B]

/-- The square-preserving range of a C-star algebra is a left ideal as
soon as its actual carrier is a Jordan ideal.  The proof uses positive
square roots in the source, rather than assuming them in the range. -/
theorem mul_mem_range_of_map_mul_self_of_jordanStable
    (f : A →ₗ[ℂ] B)
    (hsq : ∀ a : A, f (a * a) = f a * f a)
    (hJ : ∀ y : B, ∀ x ∈ f.range, y * x + x * y ∈ f.range)
    (y : B) (a : A) : y * f a ∈ f.range := by
  obtain ⟨x, hx, _hnorm, ha⟩ := CStarAlgebra.exists_sum_four_nonneg a
  rw [ha, map_sum, Finset.mul_sum]
  apply f.range.sum_mem
  intro i _hi
  rw [map_smul, mul_smul_comm]
  apply f.range.smul_mem
  have heq : f (x i) = f (CFC.sqrt (x i)) * f (CFC.sqrt (x i)) := by
    rw [← hsq, CFC.sqrt_mul_sqrt_self (x i) (hx i)]
  rw [heq]
  exact f.range.mul_mul_self_mem_of_jordanStable hJ y
    (show f (CFC.sqrt (x i)) ∈ f.range from ⟨CFC.sqrt (x i), rfl⟩)

end AlgebraicRange

variable [NonUnitalCStarAlgebra B]

/-- The proved associative left-ideal structure on the same literal range.
Norm closedness follows from the given actual isometry and source completeness. -/
def rangeClosedLeftIdealOfJordanStable
    (f : A →ₗ[ℂ] B) (hf : Isometry f)
    (hsq : ∀ a : A, f (a * a) = f a * f a)
    (hJ : ∀ y : B, ∀ x ∈ f.range, y * x + x * y ∈ f.range) :
    MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal B where
  toSubmodule := f.range
  mul_mem_left' y x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact f.mul_mem_range_of_map_mul_self_of_jordanStable hsq hJ y a
  isClosed' := hf.isClosedEmbedding.isClosed_range

@[simp]
theorem mem_rangeClosedLeftIdealOfJordanStable
    (f : A →ₗ[ℂ] B) (hf : Isometry f)
    (hsq : ∀ a : A, f (a * a) = f a * f a)
    (hJ : ∀ y : B, ∀ x ∈ f.range, y * x + x * y ∈ f.range) (b : B) :
    b ∈ f.rangeClosedLeftIdealOfJordanStable hf hsq hJ ↔
      ∃ a : A, f a = b := Iff.rfl

end LinearMap
