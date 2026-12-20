/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientOperatorProduct
import MathlibAnnex.Analysis.Normed.Operator.RangeRestriction

/-!
# Restriction of the specified Jordan map after an actual image equality

This is an explicitly conditional restriction API. The image equality
is a named input and is not supplied here by the original closure
hypotheses. In particular this file does not complete Ding--Ng descent
or the general classification theorem. All resulting values and the
inverse are nevertheless fixed by the original specified `J`.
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
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- The existing original embedding with its already proved norm equation. -/
def coefficientProductLinearIsometry : A →ₗᵢ[ℂ] CoefficientOperatorProduct A where
  toLinearMap := ({ toFun := (coefficientProductEmbedding (A := A))
                    map_add' := (coefficientProductEmbedding (A := A)).map_add'
                    map_smul' := (coefficientProductEmbedding (A := A)).map_smul' } : A →ₗ[ℂ] CoefficientOperatorProduct A)
  norm_map' a := norm_coefficientProductEmbedding (A := A) a

@[simp]
theorem coefficientProductLinearIsometry_apply (a : A) :
    coefficientProductLinearIsometry (A := A) a = coefficientProductEmbedding (A := A) a := rfl

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)
variable (hR : coefficientProductJordanEquiv h hj d ''
  Set.range (coefficientProductEmbedding (A := A)) =
    Set.range (coefficientProductEmbedding (A := B)))

/-- The literal restriction of the specified `J`, conditional on its
actual original-algebra image equality. -/
def coefficientJordanRestrictionOfImageEq : A ≃ₗᵢ[ℂ] B :=
  LinearIsometry.rangeEquivOfImageEq (coefficientProductLinearIsometry (A := A))
    (coefficientProductLinearIsometry (A := B)) (coefficientProductJordanEquiv h hj d) hR

@[simp]
theorem coefficientProductEmbedding_jordanRestriction (a : A) :
    coefficientProductEmbedding (A := B) (coefficientJordanRestrictionOfImageEq h hj d hR a) =
      coefficientProductJordanEquiv h hj d (coefficientProductEmbedding (A := A) a) :=
  LinearIsometry.apply_rangeEquivOfImageEq (coefficientProductLinearIsometry (A := A))
    (coefficientProductLinearIsometry (A := B)) (coefficientProductJordanEquiv h hj d) hR a

/-- The inverse uses `.symm` of the same ambient Jordan map. -/
@[simp]
theorem coefficientProductEmbedding_jordanRestriction_symm (b : B) :
    coefficientProductEmbedding (A := A) ((coefficientJordanRestrictionOfImageEq h hj d hR).symm b) =
      (coefficientProductJordanEquiv h hj d).symm (coefficientProductEmbedding (A := B) b) :=
  LinearIsometry.apply_rangeEquivOfImageEq_symm (coefficientProductLinearIsometry (A := A))
    (coefficientProductLinearIsometry (A := B)) (coefficientProductJordanEquiv h hj d) hR b

theorem coefficientJordanRestrictionOfImageEq_star (a : A) :
    coefficientJordanRestrictionOfImageEq h hj d hR (star a) =
      star (coefficientJordanRestrictionOfImageEq h hj d hR a) := by
  apply coefficientProductEmbedding_injective (A := B)
  have hval := coefficientProductEmbedding_jordanRestriction h hj d hR
  exact (hval (star a)).trans <| (congrArg (coefficientProductJordanEquiv h hj d) ((coefficientProductEmbedding (A := A)).map_star' a)).trans <|
    (coefficientProductJordanEquiv_star h hj d _).trans ((congrArg star (hval a)).symm.trans
      ((coefficientProductEmbedding (A := B)).map_star' ((coefficientJordanRestrictionOfImageEq h hj d hR) a)).symm)

theorem coefficientJordanRestrictionOfImageEq_mul_add_mul (a b : A) :
    coefficientJordanRestrictionOfImageEq h hj d hR (a * b + b * a) =
      coefficientJordanRestrictionOfImageEq h hj d hR a *
          coefficientJordanRestrictionOfImageEq h hj d hR b +
        coefficientJordanRestrictionOfImageEq h hj d hR b *
          coefficientJordanRestrictionOfImageEq h hj d hR a := by
  apply coefficientProductEmbedding_injective (A := B)
  have hval := coefficientProductEmbedding_jordanRestriction h hj d hR
  have ha := ((coefficientProductEmbedding (A := A)).map_add' (a * b) (b * a)).trans
    (congrArg₂ (· + ·) ((coefficientProductEmbedding (A := A)).map_mul' a b) ((coefficientProductEmbedding (A := A)).map_mul' b a))
  let S := (coefficientJordanRestrictionOfImageEq h hj d hR)
  have hb := ((coefficientProductEmbedding (A := B)).map_add' (S a * S b) (S b * S a)).trans
    (congrArg₂ (· + ·) ((coefficientProductEmbedding (A := B)).map_mul' (S a) (S b)) ((coefficientProductEmbedding (A := B)).map_mul' (S b) (S a)))
  have hx := congrArg₂ (· + ·) (congrArg₂ (· * ·) (hval a) (hval b))
    (congrArg₂ (· * ·) (hval b) (hval a))
  exact (hval _).trans <| (congrArg (coefficientProductJordanEquiv h hj d) ha).trans <| (coefficientProductJordanEquiv_mul_add_mul h hj d _ _).trans (hb.trans hx).symm

/-- No additional choice of a Jordan equivalence can change these values. -/
theorem coefficientJordanRestrictionOfImageEq_unique (S : A → B)
    (hS : ∀ a, coefficientProductEmbedding (A := B) (S a) =
      coefficientProductJordanEquiv h hj d (coefficientProductEmbedding (A := A) a)) :
    S = coefficientJordanRestrictionOfImageEq h hj d hR := by
  funext a
  apply coefficientProductEmbedding_injective (A := B)
  exact (hS a).trans (coefficientProductEmbedding_jordanRestriction h hj d hR a).symm

theorem coefficientJordanRestrictionOfImageEq_injective :
    Function.Injective (coefficientJordanRestrictionOfImageEq h hj d hR) :=
  (coefficientJordanRestrictionOfImageEq h hj d hR).injective

theorem coefficientJordanRestrictionOfImageEq_surjective :
    Function.Surjective (coefficientJordanRestrictionOfImageEq h hj d hR) :=
  (coefficientJordanRestrictionOfImageEq h hj d hR).surjective

theorem range_coefficientJordanRestrictionOfImageEq :
    Set.range (coefficientJordanRestrictionOfImageEq h hj d hR) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientJordanRestrictionOfImageEq h hj d hR).surjective

@[simp]
theorem norm_coefficientJordanRestrictionOfImageEq (a : A) :
    ‖coefficientJordanRestrictionOfImageEq h hj d hR a‖ = ‖a‖ :=
  (coefficientJordanRestrictionOfImageEq h hj d hR).norm_map a

/-- These inverse equations concern the actual functions supplied above. -/
theorem coefficientJordanRestrictionOfImageEq_inverse (a : A) (b : B) :
    (coefficientJordanRestrictionOfImageEq h hj d hR).symm
        (coefficientJordanRestrictionOfImageEq h hj d hR a) = a ∧
      coefficientJordanRestrictionOfImageEq h hj d hR
        ((coefficientJordanRestrictionOfImageEq h hj d hR).symm b) = b :=
  ⟨(coefficientJordanRestrictionOfImageEq h hj d hR).symm_apply_apply a,
    (coefficientJordanRestrictionOfImageEq h hj d hR).apply_symm_apply b⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
