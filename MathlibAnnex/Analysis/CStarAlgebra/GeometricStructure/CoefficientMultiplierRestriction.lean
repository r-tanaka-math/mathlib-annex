/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplier
import MathlibAnnex.Analysis.Normed.Operator.ContinuousRangeRestriction

/-!
# Restriction of the same ambient map to native multipliers

This is the actual native multiplier restriction after an explicit image
equality.  Its inverse is the restriction of the same ambient inverse.
No second local implementation or unrelated multiplier isomorphism is
selected.  The image equality is the input in Ding--Ng part (b), and is
not claimed here from q-closed projection preservation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]

/-- The already proved actual multiplier embedding, bundled isometrically. -/
def coefficientMultiplierLinearIsometry :
    DoubleCentralizer ℂ A →ₗᵢ[ℂ] CoefficientOperatorProduct A where
  toLinearMap := ({ toFun := (coefficientMultiplierEmbedding (A := A))
                    map_add' := (coefficientMultiplierEmbedding (A := A)).map_add'
                    map_smul' := (coefficientMultiplierEmbedding (A := A)).map_smul' } : DoubleCentralizer ℂ A →ₗ[ℂ] CoefficientOperatorProduct A)
  norm_map' := norm_coefficientMultiplierEmbedding (A := A)

@[simp]
theorem coefficientMultiplierLinearIsometry_apply (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierLinearIsometry (A := A)) m = (coefficientMultiplierEmbedding (A := A)) m := rfl

/-- Restrict the specified bounded ambient equivalence to the actual
native multiplier images. -/
def coefficientMultiplierRestrictionOfImageEq
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    DoubleCentralizer ℂ A ≃L[ℂ] DoubleCentralizer ℂ B :=
  LinearIsometry.continuousRangeEquivOfImageEq
    (coefficientMultiplierLinearIsometry (A := A)) (coefficientMultiplierLinearIsometry (A := B)) T hR

@[simp]
theorem coefficientMultiplierEmbedding_restrictionOfImageEq
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (m : DoubleCentralizer ℂ A) :
    (coefficientMultiplierEmbedding (A := B)) (coefficientMultiplierRestrictionOfImageEq T hR m) =
      T ((coefficientMultiplierEmbedding (A := A)) m) :=
  LinearIsometry.apply_continuousRangeEquivOfImageEq (coefficientMultiplierLinearIsometry (A := A)) (coefficientMultiplierLinearIsometry (A := B)) T hR m

@[simp]
theorem coefficientMultiplierEmbedding_restrictionOfImageEq_symm
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (n : DoubleCentralizer ℂ B) :
    (coefficientMultiplierEmbedding (A := A)) ((coefficientMultiplierRestrictionOfImageEq T hR).symm n) =
      T.symm ((coefficientMultiplierEmbedding (A := B)) n) :=
  LinearIsometry.apply_continuousRangeEquivOfImageEq_symm (coefficientMultiplierLinearIsometry (A := A)) (coefficientMultiplierLinearIsometry (A := B)) T hR n

theorem coefficientMultiplierRestrictionOfImageEq_injective
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Injective (coefficientMultiplierRestrictionOfImageEq T hR) :=
  (coefficientMultiplierRestrictionOfImageEq T hR).injective

theorem coefficientMultiplierRestrictionOfImageEq_surjective
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Surjective (coefficientMultiplierRestrictionOfImageEq T hR) :=
  (coefficientMultiplierRestrictionOfImageEq T hR).surjective

theorem coefficientMultiplierRestrictionOfImageEq_inverse
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)))
    (m : DoubleCentralizer ℂ A) (n : DoubleCentralizer ℂ B) :
    (coefficientMultiplierRestrictionOfImageEq T hR).symm
        (coefficientMultiplierRestrictionOfImageEq T hR m) = m ∧
      coefficientMultiplierRestrictionOfImageEq T hR
        ((coefficientMultiplierRestrictionOfImageEq T hR).symm n) = n :=
  ⟨(coefficientMultiplierRestrictionOfImageEq T hR).symm_apply_apply m,
    (coefficientMultiplierRestrictionOfImageEq T hR).apply_symm_apply n⟩

theorem coefficientMultiplierRestrictionOfImageEq_star
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)))
    (hstar : ∀ X, T (star X) = star (T X)) (m : DoubleCentralizer ℂ A) :
    coefficientMultiplierRestrictionOfImageEq T hR (star m) =
      star (coefficientMultiplierRestrictionOfImageEq T hR m) := by
  apply coefficientMultiplierEmbedding_injective (A := B)
  have h := coefficientMultiplierEmbedding_restrictionOfImageEq T hR
  exact (h (star m)).trans <| (congrArg T ((coefficientMultiplierEmbedding (A := A)).map_star' m)).trans <|
    (hstar _).trans ((congrArg star (h m)).symm.trans
      ((coefficientMultiplierEmbedding (A := B)).map_star' ((coefficientMultiplierRestrictionOfImageEq T hR) m)).symm)

theorem coefficientMultiplierRestrictionOfImageEq_mul_self
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)))
    (hsq : ∀ X, T (X * X) = T X * T X) (m : DoubleCentralizer ℂ A) :
    coefficientMultiplierRestrictionOfImageEq T hR (m * m) =
      coefficientMultiplierRestrictionOfImageEq T hR m *
        coefficientMultiplierRestrictionOfImageEq T hR m := by
  apply coefficientMultiplierEmbedding_injective (A := B)
  have h := coefficientMultiplierEmbedding_restrictionOfImageEq T hR
  exact (h (m * m)).trans <| (congrArg T ((coefficientMultiplierEmbedding (A := A)).map_mul' m m)).trans <|
    (hsq _).trans ((congrArg₂ (· * ·) (h m) (h m)).symm.trans
      ((coefficientMultiplierEmbedding (A := B)).map_mul' ((coefficientMultiplierRestrictionOfImageEq T hR) m) ((coefficientMultiplierRestrictionOfImageEq T hR) m)).symm)

theorem coefficientMultiplierRestrictionOfImageEq_mul_add_mul
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)))
    (hJ : ∀ X Y, T (X * Y + Y * X) = T X * T Y + T Y * T X)
    (m n : DoubleCentralizer ℂ A) :
    coefficientMultiplierRestrictionOfImageEq T hR (m * n + n * m) =
      coefficientMultiplierRestrictionOfImageEq T hR m *
          coefficientMultiplierRestrictionOfImageEq T hR n +
        coefficientMultiplierRestrictionOfImageEq T hR n *
          coefficientMultiplierRestrictionOfImageEq T hR m := by
  apply coefficientMultiplierEmbedding_injective (A := B)
  have h := coefficientMultiplierEmbedding_restrictionOfImageEq T hR
  have ha := ((coefficientMultiplierEmbedding (A := A)).map_add' (m * n) (n * m)).trans
    (congrArg₂ (· + ·) ((coefficientMultiplierEmbedding (A := A)).map_mul' m n) ((coefficientMultiplierEmbedding (A := A)).map_mul' n m))
  let S := (coefficientMultiplierRestrictionOfImageEq T hR)
  have hb := ((coefficientMultiplierEmbedding (A := B)).map_add' (S m * S n) (S n * S m)).trans
    (congrArg₂ (· + ·) ((coefficientMultiplierEmbedding (A := B)).map_mul' (S m) (S n)) ((coefficientMultiplierEmbedding (A := B)).map_mul' (S n) (S m)))
  have hx := congrArg₂ (· + ·) (congrArg₂ (· * ·) (h m) (h n))
    (congrArg₂ (· * ·) (h n) (h m))
  exact (h _).trans <| (congrArg T ha).trans <| (hJ _ _).trans (hb.trans hx).symm

/-- Restriction is compatible with the actual original inclusions. -/
theorem coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hR : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    (coefficientMultiplierEmbedding (A := B))
        (coefficientMultiplierRestrictionOfImageEq T hR
          (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a)) =
      T ((coefficientProductEmbedding (A := A)) a) := by
  rw [coefficientMultiplierEmbedding_restrictionOfImageEq,
    coefficientMultiplierEmbedding_coeHom]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
