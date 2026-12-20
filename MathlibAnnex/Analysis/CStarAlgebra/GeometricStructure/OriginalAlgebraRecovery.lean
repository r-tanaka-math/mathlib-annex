/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.OriginalMinimality
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.OriginalJordanImage
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientMultiplierRestriction
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientOriginalDensity
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientWeakStarEquiv

/-!
# Recovery of the actual original algebras from multiplier transport

The multiplier restriction of the specified ambient Jordan equivalence
carries the actual original algebra to a norm-closed associative left
ideal.  Weak-star normality and density make this ideal nondegenerate in
every original target irreducible coordinate.  The proved atomic
minimality of the original ideal therefore gives one inclusion.  The
same argument applied to the literal inverse gives the other inclusion.

This is the full original-algebra recovery implication in Ding--Ng's
descent lemma.  The hypothesis here is actual multiplier image equality;
its production from q-closed projection preservation is a separate
recognition theorem.  No local unitary data or dimension restriction is
used, and essentiality alone is never used to identify an ideal.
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

/-- Forward normality and the multiplier image equality force the
target original algebra into the same actual original image. -/
theorem range_coefficientProductEmbedding_subset_image_of_multiplier_image_eq
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hsq : ∀ X, T (X * X) = T X * T X)
    (hJ : ∀ X Y, T (X * Y + Y * X) = T X * T Y + T Y * T X)
    (hn : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T))
    (hM : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    Set.range (coefficientProductEmbedding (A := B)) ⊆
      T '' Set.range (coefficientProductEmbedding (A := A)) := by
  let S := coefficientMultiplierRestrictionOfImageEq T hM
  have hSsq : ∀ m, S (m * m) = S m * S m :=
    coefficientMultiplierRestrictionOfImageEq_mul_self T hM hsq
  have hSJ : ∀ m n, S (m * n + n * m) = S m * S n + S n * S m :=
    coefficientMultiplierRestrictionOfImageEq_mul_add_mul T hM hJ
  let L := DoubleCentralizer.originalJordanClosedLeftIdeal S hSsq hSJ
  have hd : DenseRange (coefficientProductWeakStarMap (A := A) (B := B) T ∘
      coefficientWeakStarEmbedding (A := A)) :=
    denseRange_comp_coefficientWeakStarEmbedding
      (coefficientProductWeakStarMap (A := A) (B := B) T) hn (coefficientProductWeakStarMap_bijective T).2
  have hle : DoubleCentralizer.originalClosedLeftIdeal (A := B) ≤ L := by
    apply DoubleCentralizer.originalClosedLeftIdeal_le_of_coordinate_nondegenerate
    intro i xi hxi
    let f : CoefficientPredual B :=
      ⟨OperatorBoundedProduct.coordinateFunctional (H := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) i xi xi,
        OperatorBoundedProduct.coordinateFunctional_mem_predual (H := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) i xi xi⟩
    have hc : IsClosed {G : WeakDual ℂ (CoefficientPredual B) | G f = 0} :=
      isClosed_eq (WeakDual.eval_continuous f) continuous_const
    have hsub : Set.range (coefficientProductWeakStarMap (A := A) (B := B) T ∘
        coefficientWeakStarEmbedding (A := A)) ⊆
        {G : WeakDual ℂ (CoefficientPredual B) | G f = 0} := by
      rintro _ ⟨a, rfl⟩
      have hm : S (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A) a) ∈ L := ⟨a, rfl⟩
      have hv : T (coefficientProductEmbedding (A := A) a) i xi = 0 := by
        simpa only [S, coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom]
          using hxi _ hm
      change coefficientProductWeakStarMap (A := A) (B := B) T ((coefficientWeakStarEmbedding (A := A)) a) f = 0
      have he := coefficientProductWeakStarMap_actual (A := A) (B := B) T
        (coefficientProductEmbedding (A := A) a)
      refine (congrArg (fun G : WeakDual ℂ (CoefficientPredual B) => G f) he).trans ?_
      change inner ℂ xi (T (coefficientProductEmbedding (A := A) a) i xi) = 0
      rw [hv, inner_zero_right]
    have hv := (hc.closure_subset_iff.mpr hsub)
      (hd (StrongDual.toWeakDual (OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q))
        (OperatorBoundedProduct.identity
          (fun j : CoefficientComponentIndex B => CoefficientComponentHilbert j)))))
    change inner ℂ xi xi = 0 at hv
    exact inner_self_eq_zero.mp hv
  rintro _ ⟨b, rfl⟩
  have hb : DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B) b ∈ L := hle ⟨b, rfl⟩
  obtain ⟨a, ha⟩ := hb
  refine ⟨coefficientProductEmbedding (A := A) a, ⟨a, rfl⟩, ?_⟩
  have hv := congrArg (coefficientMultiplierEmbedding (A := B)) ha
  exact (coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom T hM a).symm.trans
    (hv.trans (coefficientMultiplierEmbedding_coeHom (A := B) b))

/-- The same actual inverse has the reverse multiplier image equality. -/
theorem image_symm_range_coefficientMultiplierEmbedding
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hM : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    T.symm '' Set.range (coefficientMultiplierEmbedding (A := B)) =
      Set.range (coefficientMultiplierEmbedding (A := A)) := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [← hM] at hY
    obtain ⟨Z, hZ, rfl⟩ := hY
    simpa only [T.symm_apply_apply] using hZ
  · intro hX
    refine ⟨T X, ?_, T.symm_apply_apply X⟩
    rw [← hM]
    exact ⟨X, hX, rfl⟩

/-- Arbitrary normal bounded Jordan equivalences carrying the actual
multiplier images onto each other carry the actual original images onto
each other.  Inverse normality is proved, not an extra hypothesis. -/
theorem image_range_coefficientProductEmbedding_of_multiplier_image_eq
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hsq : ∀ X, T (X * X) = T X * T X)
    (hJ : ∀ X Y, T (X * Y + Y * X) = T X * T Y + T Y * T X)
    (hn : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T))
    (hM : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    T '' Set.range (coefficientProductEmbedding (A := A)) =
      Set.range (coefficientProductEmbedding (A := B)) := by
  have hsq' : ∀ X, T.symm (X * X) = T.symm X * T.symm X := by
    intro X
    apply T.injective
    exact (T.apply_symm_apply _).trans ((hsq (T.symm X)).trans
      (congrArg (fun Z : CoefficientOperatorProduct B => Z * Z) (T.apply_symm_apply X))).symm
  have hJ' : ∀ X Y, T.symm (X * Y + Y * X) =
      T.symm X * T.symm Y + T.symm Y * T.symm X := by
    intro X Y
    apply T.injective
    exact (T.apply_symm_apply _).trans ((hJ (T.symm X) (T.symm Y)).trans
      (congrArg₂ (fun Z W : CoefficientOperatorProduct B => Z * W + W * Z)
        (T.apply_symm_apply X) (T.apply_symm_apply Y))).symm
  have hinv := range_coefficientProductEmbedding_subset_image_of_multiplier_image_eq
    T.symm hsq' hJ' (continuous_coefficientProductWeakStarMap_symm T hn)
    (image_symm_range_coefficientMultiplierEmbedding T hM)
  refine Set.Subset.antisymm ?_
    (range_coefficientProductEmbedding_subset_image_of_multiplier_image_eq T hsq hJ hn hM)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨Y, ⟨b, rfl⟩, hb⟩ := hinv ⟨a, rfl⟩
  refine ⟨b, ?_⟩
  exact (T.apply_symm_apply _).symm.trans (congrArg T hb)

/-- On native multiplier values, the same restriction carries exactly the
specified original ideal onto the target original ideal. -/
theorem image_originalClosedLeftIdeal_coefficientMultiplierRestriction
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hsq : ∀ X, T (X * X) = T X * T X)
    (hJ : ∀ X Y, T (X * Y + Y * X) = T X * T Y + T Y * T X)
    (hn : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T))
    (hM : T '' Set.range (coefficientMultiplierEmbedding (A := A)) =
      Set.range (coefficientMultiplierEmbedding (A := B))) :
    coefficientMultiplierRestrictionOfImageEq T hM ''
        (DoubleCentralizer.originalClosedLeftIdeal (A := A) : Set (DoubleCentralizer ℂ A)) =
      (DoubleCentralizer.originalClosedLeftIdeal (A := B) : Set (DoubleCentralizer ℂ B)) := by
  have hA := image_range_coefficientProductEmbedding_of_multiplier_image_eq T hsq hJ hn hM
  ext n
  constructor
  · rintro ⟨m, ⟨a, rfl⟩, rfl⟩
    have hv : T (coefficientProductEmbedding (A := A) a) ∈
        Set.range (coefficientProductEmbedding (A := B)) := by
      rw [← hA]
      exact ⟨coefficientProductEmbedding (A := A) a, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := hv
    refine ⟨b, coefficientMultiplierEmbedding_injective ?_⟩
    exact (coefficientMultiplierEmbedding_coeHom (A := B) b).trans
      (hb.trans (coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom T hM a).symm)
  · rintro ⟨b, rfl⟩
    have hv : coefficientProductEmbedding (A := B) b ∈
        T '' Set.range (coefficientProductEmbedding (A := A)) := by
      rw [hA]
      exact ⟨b, rfl⟩
    obtain ⟨X, ⟨a, rfl⟩, ha⟩ := hv
    refine ⟨DoubleCentralizer.coeHom a, ⟨a, rfl⟩,
      coefficientMultiplierEmbedding_injective ?_⟩
    exact (coefficientMultiplierEmbedding_restrictionOfImageEq_coeHom T hM a).trans
      (ha.trans (coefficientMultiplierEmbedding_coeHom (A := B) b).symm)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
