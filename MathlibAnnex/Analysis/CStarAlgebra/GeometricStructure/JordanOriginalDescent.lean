/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.OriginalAlgebraRecovery
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanHom
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientJordanRestriction
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.OriginalZero

/-!
# Generic Jordan original-algebra descent

For an arbitrary weak-star continuous unital Jordan star homomorphism,
bijectivity and actual multiplier image equality imply actual original
image equality.  Norm continuity is proved by the generic Jordan API;
inverse weak-star continuity is proved by the actual preadjoint API.
No spatial implementation or norm-isometry premise is added.

This file states the generic nonzero coefficient-model branch of paper
Lemma 5.4(b).  `Multiplier.OriginalZero` separately supplies both zero-
algebra alternatives for faithful actual multiplier realizations.  The
coefficient model's pre-existing `Nontrivial` requirement is not used to
erase those alternatives or to add an irreducible state to the zero algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]

local instance originalRecoveryCoefficientHilbertNontrivial
    (q : CoefficientComponentIndex A) : Nontrivial (CoefficientComponentHilbert q) :=
  nontrivial_of_isNonzero (coefficientComponentRepresentation q)
    (isIrreducible_coefficientComponentRepresentation q).1

/-- Generic Lemma 5.4(b) on the existing actual nonzero atomic carriers.
The map is arbitrary; the only additional premises are exactly
bijectivity and actual multiplier image equality. -/
theorem image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Phi '' Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) := by
  let T := Phi.continuousLinearEquivOfBijective hbij
  have hn : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T) := by
    change Continuous (OperatorBoundedProduct.weakDualMap Phi.toContinuousLinearMap)
    exact hPhi
  exact image_range_coefficientProductEmbedding_of_multiplier_image_eq
    T Phi.map_mul_self Phi.map_mul_add_mul hn hM

/-- The generic map restricts to the actual original algebras, with the
same function and literal inverse.  This is a continuous complex-linear
equivalence, not a separately chosen existence witness. -/
def originalRestrictionOfNormalJordanMultiplierImageEq
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) : A ≃L[ℂ] B :=
  LinearIsometry.continuousRangeEquivOfImageEq
    (coefficientProductLinearIsometry (A := A)) (coefficientProductLinearIsometry (A := B))
    (Phi.continuousLinearEquivOfBijective hbij)
    (image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
      Phi hPhi hbij hM)

@[simp]
theorem coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    coefficientProductEmbedding (A := B)
        (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a) =
      Phi (coefficientProductEmbedding (A := A) a) :=
  LinearIsometry.apply_continuousRangeEquivOfImageEq
    (coefficientProductLinearIsometry (A := A)) (coefficientProductLinearIsometry (A := B))
    (Phi.continuousLinearEquivOfBijective hbij)
    (image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
      Phi hPhi hbij hM) a

@[simp]
theorem coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq_symm
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (b : B) :
    coefficientProductEmbedding (A := A)
        ((originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM).symm b) =
      Phi.inverse hbij (coefficientProductEmbedding (A := B) b) :=
  LinearIsometry.apply_continuousRangeEquivOfImageEq_symm
    (coefficientProductLinearIsometry (A := A)) (coefficientProductLinearIsometry (A := B))
    (Phi.continuousLinearEquivOfBijective hbij)
    (image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
      Phi hPhi hbij hM) b

theorem originalRestrictionOfNormalJordanMultiplierImageEq_star
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM (star a) =
      star (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a) := by
  apply coefficientProductEmbedding_injective
  simp only [coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq,
    map_star]

theorem originalRestrictionOfNormalJordanMultiplierImageEq_mul_self
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM (a * a) =
      originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a *
        originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a := by
  apply coefficientProductEmbedding_injective
  simp only [coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq,
    map_mul (coefficientProductEmbedding (A := A)),
    map_mul (coefficientProductEmbedding (A := B)), Phi.map_mul_self]

theorem originalRestrictionOfNormalJordanMultiplierImageEq_mul_add_mul
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a b : A) :
    originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM (a * b + b * a) =
      originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a *
          originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM b +
        originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM b *
          originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a := by
  apply coefficientProductEmbedding_injective
  simp only [coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq,
    map_add (coefficientProductEmbedding (A := A)),
    map_mul (coefficientProductEmbedding (A := A)),
    map_add (coefficientProductEmbedding (A := B)),
    map_mul (coefficientProductEmbedding (A := B)), Phi.map_mul_add_mul]

theorem originalRestrictionOfNormalJordanMultiplierImageEq_injective
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Injective (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM) :=
  (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM).injective

theorem originalRestrictionOfNormalJordanMultiplierImageEq_surjective
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Function.Surjective (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM) :=
  (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM).surjective

/-- The literal inverse has exactly the reverse original image equality. -/
theorem image_range_coefficientProductEmbedding_inverse_of_normal_jordan_multiplier_image_eq
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Phi.inverse hbij '' Set.range (coefficientProductEmbedding (A := B)) =
      Set.range (coefficientProductEmbedding (A := A)) := by
  have hA := image_range_coefficientProductEmbedding_of_normal_jordan_multiplier_image_eq
    Phi hPhi hbij hM
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [← hA] at hY
    obtain ⟨Z, hZ, rfl⟩ := hY
    simpa only [Phi.inverse_apply hbij] using hZ
  · intro hX
    refine ⟨Phi X, ?_, Phi.inverse_apply hbij X⟩
    rw [← hA]
    exact ⟨X, hX, rfl⟩

/-- The original restriction and multiplier restriction commute with the
actual native original inclusion.  Both use the same ambient `Phi`. -/
theorem coeHom_originalRestrictionOfNormalJordanMultiplierImageEq
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (a : A) :
    DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B)
        (originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM a) =
      coefficientMultiplierRestrictionOfImageEq
        (Phi.continuousLinearEquivOfBijective hbij) hM
        (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) := by
  apply coefficientMultiplierEmbedding_injective
  simp only [coefficientMultiplierEmbedding_coeHom,
    coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq]
  exact (coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom
    (Phi.continuousLinearEquivOfBijective hbij) hM a).symm

/-- The same square commutes for the two actual inverse maps. -/
theorem coeHom_originalRestrictionOfNormalJordanMultiplierImageEq_symm
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) (b : B) :
    DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A)
        ((originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM).symm b) =
      (coefficientMultiplierRestrictionOfImageEq
        (Phi.continuousLinearEquivOfBijective hbij) hM).symm
        (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B) b) := by
  apply coefficientMultiplierEmbedding_injective
  simp only [coefficientMultiplierEmbedding_coeHom,
    coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq_symm]
  let T := Phi.continuousLinearEquivOfBijective hbij
  exact ((coefficientMultiplierEmbedding_restrictionOfImageEq_symm T hM
    (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B) b)).trans
      (congrArg T.symm (coefficientMultiplierEmbedding_coeHom (A := B) b))).symm

/-- Faithfulness of the fixed original embedding makes the actual
restriction unique among all functions with the stated value equation. -/
theorem originalRestrictionOfNormalJordanMultiplierImageEq_unique
    (Phi : CoefficientJordanStarHom A B) (hPhi : Phi.IsNormal)
    (hbij : Function.Bijective Phi)
    (hM : Phi '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B)))
    (S : A → B)
    (hS : ∀ a, coefficientProductEmbedding (A := B) (S a) = Phi (coefficientProductEmbedding (A := A) a)) :
    S = originalRestrictionOfNormalJordanMultiplierImageEq Phi hPhi hbij hM := by
  funext a
  apply coefficientProductEmbedding_injective
  exact (hS a).trans
    (coefficientProductEmbedding_originalRestrictionOfNormalJordanMultiplierImageEq
      Phi hPhi hbij hM a).symm

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
