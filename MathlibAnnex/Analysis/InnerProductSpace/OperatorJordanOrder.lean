/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordan
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The actual operator order under antiunitary Jordan conjugation

Order preservation is proved from star-square factorization in the existing
Loewner order.  In particular arbitrary least upper bounds, when present,
are transported.  This is an order statement on actual operators; a weak*
normality theorem needs the separate order/normality identification and is
not asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Antiunitary Jordan conjugation sends actual positive operators to
positive operators, by reversing a star-square. -/
theorem operatorJordanConj_nonneg (U : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) (hX : 0 ≤ X) : 0 ≤ U.operatorJordanConj X := by
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  rw [operatorJordanConj_mul, operatorJordanConj_star]
  simpa only [star_star] using star_mul_self_nonneg (star (U.operatorJordanConj Y))

/-- Positivity is reflected by the same inverse antiunitary. -/
theorem operatorJordanConj_nonneg_iff (U : H ≃ₗᵢ⋆[ℂ] K) (X : H →L[ℂ] H) :
    0 ≤ U.operatorJordanConj X ↔ 0 ≤ X := by
  constructor
  · intro hX
    have hi := U.symm.operatorJordanConj_nonneg (U.operatorJordanConj X) hX
    rw [← U.operatorJordanConj_symm, (U.operatorJordanConj).symm_apply_apply] at hi
    exact hi
  · exact U.operatorJordanConj_nonneg X

/-- The existing Loewner order, not a transported replacement order, is preserved. -/
theorem operatorJordanConj_le_iff (U : H ≃ₗᵢ⋆[ℂ] K) (X Y : H →L[ℂ] H) :
    U.operatorJordanConj X ≤ U.operatorJordanConj Y ↔ X ≤ Y := by
  rw [← sub_nonneg, ← map_sub, operatorJordanConj_nonneg_iff, sub_nonneg]

/-- Antiunitary Jordan conjugation as an order isomorphism of actual operators. -/
def operatorJordanConjOrderIso (U : H ≃ₗᵢ⋆[ℂ] K) :
    (H →L[ℂ] H) ≃o (K →L[ℂ] K) where
  toEquiv := U.operatorJordanConj.toEquiv
  map_rel_iff' := fun {X Y} => U.operatorJordanConj_le_iff X Y

/-- Arbitrary least upper bounds are transported in both directions.  No
countability, finite dimension or existence of a bound is postulated. -/
theorem operatorJordanConj_isLUB_image_iff (U : H ≃ₗᵢ⋆[ℂ] K)
    (S : Set (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    IsLUB (U.operatorJordanConj '' S) (U.operatorJordanConj X) ↔ IsLUB S X := by
  constructor
  · rintro ⟨hupper, hleast⟩
    constructor
    · intro Y hY
      apply (U.operatorJordanConj_le_iff Y X).1
      exact hupper ⟨Y, hY, rfl⟩
    · intro Z hZ
      apply (U.operatorJordanConj_le_iff X Z).1
      apply hleast
      rintro _ ⟨Y, hY, rfl⟩
      exact (U.operatorJordanConj_le_iff Y Z).2 (hZ hY)
  · rintro ⟨hupper, hleast⟩
    constructor
    · rintro _ ⟨Y, hY, rfl⟩
      exact (U.operatorJordanConj_le_iff Y X).2 (hupper hY)
    · intro Z hZ
      obtain ⟨Y, rfl⟩ := (U.operatorJordanConj).surjective Z
      apply (U.operatorJordanConj_le_iff X Y).2
      apply hleast
      intro W hW
      apply (U.operatorJordanConj_le_iff W Y).1
      exact hZ ⟨W, hW, rfl⟩

end LinearIsometryEquiv
