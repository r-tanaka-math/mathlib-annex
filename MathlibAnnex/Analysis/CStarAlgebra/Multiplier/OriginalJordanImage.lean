/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.EssentialIdeal
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.JordanRange
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The original ideal under an actual multiplier Jordan equivalence

The map in this file is the specified continuous linear equivalence of
native multiplier algebras.  Its original-algebra image is proved to be
an associative closed left ideal using Jordan polarization and the
four-positive-elements decomposition.  Star preservation then gives
the right ideal law separately.  No ideal preservation is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set
open MathlibAnnex.Analysis.CStarAlgebra

namespace DoubleCentralizer

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B]

/-- The actual original inclusion followed by the specified multiplier map. -/
def originalJordanMap
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B) :
    A →ₗ[ℂ] DoubleCentralizer ℂ B :=
  S.toLinearEquiv.toLinearMap.comp (coeHom (𝕜 := ℂ) (A := A) : A →ₗ[ℂ] DoubleCentralizer ℂ A)

@[simp]
theorem originalJordanMap_apply
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B) (a : A) :
    originalJordanMap S a = S (coeHom (𝕜 := ℂ) (A := A) a) := rfl

theorem originalJordanMap_injective
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B) :
    Function.Injective (originalJordanMap S) := S.injective.comp coeHom_injective

theorem range_originalJordanMap
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B) :
    Set.range (originalJordanMap S) = S '' Set.range (coeHom (𝕜 := ℂ) (A := A)) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨coeHom a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨m, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

theorem isClosed_range_originalJordanMap
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B) :
    IsClosed (Set.range (originalJordanMap S)) := by
  rw [range_originalJordanMap]
  exact S.toHomeomorph.isClosedMap _ isometry_coeHom.isClosedEmbedding.isClosed_range

/-- The Jordan identity on the given multiplier map proves stability of
the actual original image under all multiplier Jordan products. -/
theorem originalJordanMap_range_jordanStable
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hS : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m) :
    ∀ y : DoubleCentralizer ℂ B, ∀ x ∈ (originalJordanMap S).range,
      y * x + x * y ∈ (originalJordanMap S).range := by
  intro y x hx
  obtain ⟨m, rfl⟩ := S.surjective y
  obtain ⟨a, rfl⟩ := hx
  refine ⟨m.fst a + m.snd a, ?_⟩
  change S (coeHom (m.fst a + m.snd a)) =
    S m * S (coeHom a) + S (coeHom a) * S m
  rw [map_add, ← mul_coeHom, ← coeHom_mul, hS]

/-- The square identity is stated separately for direct use by a Jordan
homomorphism; it is a genuine algebraic input, not an ideal conclusion. -/
theorem originalJordanMap_mul_self
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hS : ∀ m, S (m * m) = S m * S m) (a : A) :
    originalJordanMap S (a * a) = originalJordanMap S a * originalJordanMap S a := by
  change S (coeHom (a * a)) = S (coeHom a) * S (coeHom a)
  rw [map_mul, hS]

/-- Associative closed left ideal carried by the image of the original
algebra under this same multiplier Jordan map. -/
def originalJordanClosedLeftIdeal
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hsq : ∀ m, S (m * m) = S m * S m)
    (hJ : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m) :
    ClosedLeftIdeal (DoubleCentralizer ℂ B) where
  toSubmodule := (originalJordanMap S).range
  mul_mem_left' y x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact (originalJordanMap S).mul_mem_range_of_map_mul_self_of_jordanStable
      (originalJordanMap_mul_self S hsq) (originalJordanMap_range_jordanStable S hJ) y a
  isClosed' := isClosed_range_originalJordanMap S

@[simp]
theorem mem_originalJordanClosedLeftIdeal
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hsq : ∀ m, S (m * m) = S m * S m)
    (hJ : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m)
    (n : DoubleCentralizer ℂ B) :
    n ∈ originalJordanClosedLeftIdeal S hsq hJ ↔
      ∃ a : A, S (coeHom (𝕜 := ℂ) (A := A) a) = n := Iff.rfl

theorem originalJordanClosedLeftIdeal_star_mem
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hsq : ∀ m, S (m * m) = S m * S m)
    (hJ : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m)
    (hstar : ∀ m, S (star m) = star (S m))
    {n : DoubleCentralizer ℂ B} (hn : n ∈ originalJordanClosedLeftIdeal S hsq hJ) :
    star n ∈ originalJordanClosedLeftIdeal S hsq hJ := by
  obtain ⟨a, rfl⟩ := hn
  refine ⟨star a, ?_⟩
  change S (coeHom (star a)) = star (S (coeHom a))
  rw [map_star, hstar]

/-- Right stability follows from the proved left ideal and star laws. -/
theorem originalJordanClosedLeftIdeal_mul_mem_right
    (S : DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B)
    (hsq : ∀ m, S (m * m) = S m * S m)
    (hJ : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m)
    (hstar : ∀ m, S (star m) = star (S m))
    {n : DoubleCentralizer ℂ B} (hn : n ∈ originalJordanClosedLeftIdeal S hsq hJ)
    (m : DoubleCentralizer ℂ B) : n * m ∈ originalJordanClosedLeftIdeal S hsq hJ := by
  have hs := originalJordanClosedLeftIdeal_star_mem S hsq hJ hstar hn
  have hm := (originalJordanClosedLeftIdeal S hsq hJ).mul_mem_left (star m) hs
  simpa only [star_mul, star_star] using
    originalJordanClosedLeftIdeal_star_mem S hsq hJ hstar hm

end DoubleCentralizer
