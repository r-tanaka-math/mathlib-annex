/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProductPredual
import MathlibAnnex.Analysis.Normed.Operator.WeakStarInverse

/-!
# Actual weak-star transport for an arbitrary bounded product equivalence

The weak-star map uses the independently constructed entire predual dual.
Only continuity of the forward map is assumed.  Continuity of the same
inverse follows from the actual preadjoint theorem for dual Banach spaces.
No local unitary description, isometry, or inverse-normality input is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector

attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix
attribute [local irreducible] OperatorBoundedProduct.predual

attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]

/-- Conjugate the same bounded equivalence by the actual full-dual realizations. -/
def coefficientProductDualEquiv
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B) :=
  (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K) =>
    (show StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K) from
      ((OperatorBoundedProduct.predualEquiv (H := H)).symm.toContinuousLinearEquiv.trans S).trans
        (OperatorBoundedProduct.predualEquiv (H := K)).toContinuousLinearEquiv))
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) T

@[simp]
theorem coefficientProductDualEquiv_apply
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (F : StrongDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K))
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K)
      (x : StrongDual ℂ (OperatorBoundedProduct.predual H)) =>
        D x = (OperatorBoundedProduct.predualEquiv (H := K)) (S ((OperatorBoundedProduct.predualEquiv (H := H)).symm x)))
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
      (coefficientProductDualEquiv (A := A) (B := B) T)
      T F := rfl

@[simp]
theorem coefficientProductDualEquiv_symm_apply
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (G : StrongDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q))) :
    (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K))
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K)
      (y : StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
        D.symm y = (OperatorBoundedProduct.predualEquiv (H := H)) (S.symm ((OperatorBoundedProduct.predualEquiv (H := K)).symm y)))
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
      (coefficientProductDualEquiv (A := A) (B := B) T)
      T G := rfl

/-- The same actual map on the existing weak dual spaces. -/
def coefficientProductWeakStarMap
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B) :=
  (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
    (show WeakDual ℂ (OperatorBoundedProduct.predual H) →ₗ[ℂ] WeakDual ℂ (OperatorBoundedProduct.predual K) from
      ContinuousLinearMap.weakStarLinearMap (E := OperatorBoundedProduct.predual H)
        (F := OperatorBoundedProduct.predual K) D.toContinuousLinearMap))
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) (coefficientProductDualEquiv (A := A) (B := B) T)

@[simp]
theorem coefficientProductWeakStarMap_apply
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (F : WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (W : WeakDual ℂ (OperatorBoundedProduct.predual H) →ₗ[ℂ] WeakDual ℂ (OperatorBoundedProduct.predual K))
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K)
      (x : WeakDual ℂ (OperatorBoundedProduct.predual H)) =>
        W x = StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K))
          (S ((OperatorBoundedProduct.predualEquiv (H := H)).symm x.toStrongDual))))
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
      (coefficientProductWeakStarMap (A := A) (B := B) T)
      T F := rfl

@[simp]
theorem coefficientProductWeakStarMap_actual
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (X : CoefficientOperatorProduct A) :
    (fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (W : WeakDual ℂ (OperatorBoundedProduct.predual H) →ₗ[ℂ] WeakDual ℂ (OperatorBoundedProduct.predual K))
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K)
      (x : OperatorBoundedProduct H) =>
        W (StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := H)) x)) =
          StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K)) (S x)))
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
      (coefficientProductWeakStarMap (A := A) (B := B) T)
      T X := by
  have ev {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (S : OperatorBoundedProduct H ≃L[ℂ] OperatorBoundedProduct K) (x : OperatorBoundedProduct H) :
      StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K))
        (S ((OperatorBoundedProduct.predualEquiv (H := H)).symm ((OperatorBoundedProduct.predualEquiv (H := H)) x)))) =
      StrongDual.toWeakDual ((OperatorBoundedProduct.predualEquiv (H := K)) (S x)) := by
    rw [LinearIsometryEquiv.symm_apply_apply]
  exact ev (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) T X

theorem coefficientProductWeakStarMap_bijective
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B) :
    Function.Bijective (coefficientProductWeakStarMap (A := A) (B := B) T) :=
  by
  have bij (E : Type u) (F : Type v)
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
      (D : StrongDual ℂ E ≃L[ℂ] StrongDual ℂ F) : Function.Bijective D.toContinuousLinearMap.weakStarLinearMap :=
    StrongDual.toWeakDual.bijective.comp (D.bijective.comp WeakDual.toStrongDual.bijective)
  let specialized := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
    bij (OperatorBoundedProduct.predual H) (OperatorBoundedProduct.predual K) D
  exact specialized (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientProductDualEquiv (A := A) (B := B) T)

@[simp]
theorem coefficientProductWeakStarMap_symm_apply_apply
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (F : WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))) :
    coefficientProductWeakStarMap (A := B) (B := A) T.symm (coefficientProductWeakStarMap (A := A) (B := B) T F) = F := by
  have inv (E : Type u) (F : Type v)
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
      (D : StrongDual ℂ E ≃L[ℂ] StrongDual ℂ F) (x : WeakDual ℂ E) :
      D.symm.toContinuousLinearMap.weakStarLinearMap (D.toContinuousLinearMap.weakStarLinearMap x) = x := by
    apply WeakDual.toStrongDual.injective
    exact D.symm_apply_apply x.toStrongDual
  let specialized := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
    inv (OperatorBoundedProduct.predual H) (OperatorBoundedProduct.predual K) D
  exact specialized (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientProductDualEquiv (A := A) (B := B) T) F

@[simp]
theorem coefficientProductWeakStarMap_apply_symm_apply
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (G : WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q))) :
    coefficientProductWeakStarMap (A := A) (B := B) T (coefficientProductWeakStarMap (A := B) (B := A) T.symm G) = G := by
  have inv (E : Type u) (F : Type v)
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
      (D : StrongDual ℂ E ≃L[ℂ] StrongDual ℂ F) (y : WeakDual ℂ F) :
      D.toContinuousLinearMap.weakStarLinearMap (D.symm.toContinuousLinearMap.weakStarLinearMap y) = y := by
    apply WeakDual.toStrongDual.injective
    exact D.apply_symm_apply y.toStrongDual
  let specialized := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
    inv (OperatorBoundedProduct.predual H) (OperatorBoundedProduct.predual K) D
  exact specialized (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientProductDualEquiv (A := A) (B := B) T) G

/-- The forward weak-star continuity implies weak-star continuity of
the literal inverse of the same ambient bounded equivalence. -/
theorem continuous_coefficientProductWeakStarMap_symm
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hT : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T)) :
    Continuous (coefficientProductWeakStarMap (A := B) (B := A) T.symm) := by
  have inv (E : Type u) (F : Type v)
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
      [CompleteSpace E] [CompleteSpace F]
      (D : StrongDual ℂ E ≃L[ℂ] StrongDual ℂ F) (h : Continuous D.toContinuousLinearMap.weakStarLinearMap) :
      Continuous D.symm.toContinuousLinearMap.weakStarLinearMap := by
    let U := D.toContinuousLinearMap
    have hU : Continuous U.weakStarLinearMap := h
    have hc := U.continuous_weakStar_symm_of_bijective hU
      D.bijective
    let V := ContinuousLinearEquiv.ofBijective U
      (LinearMap.ker_eq_bot.mpr D.injective)
      (LinearMap.range_eq_top.mpr D.surjective)
    change Continuous (fun G : WeakDual ℂ F =>
      StrongDual.toWeakDual (V.symm G.toStrongDual)) at hc
    have heq : (fun G : WeakDual ℂ F => StrongDual.toWeakDual
        (V.symm G.toStrongDual)) = D.symm.toContinuousLinearMap.weakStarLinearMap := by
      funext G
      apply WeakDual.toStrongDual.injective
      apply D.injective
      change U (V.symm G.toStrongDual) =
        D (D.symm G.toStrongDual)
      exact (V.apply_symm_apply G.toStrongDual).trans
        (D.apply_symm_apply G.toStrongDual).symm
    rwa [heq] at hc
  let specialized := fun {ι : Type u} (H : ι → Type u) [∀ q, NormedAddCommGroup (H q)]
    [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
      {κ : Type v} (K : κ → Type v) [∀ q, NormedAddCommGroup (K q)]
    [∀ q, InnerProductSpace ℂ (K q)] [∀ q, CompleteSpace (K q)]
      (D : StrongDual ℂ (OperatorBoundedProduct.predual H) ≃L[ℂ] StrongDual ℂ (OperatorBoundedProduct.predual K)) =>
    inv (OperatorBoundedProduct.predual H) (OperatorBoundedProduct.predual K) D
  exact specialized (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientProductDualEquiv (A := A) (B := B) T) hT

/-- A normal bounded equivalence is a homeomorphism for the actual
atomic weak-star topology, with the same actual inverse. -/
def coefficientProductWeakStarEquiv
    (T : CoefficientOperatorProduct A ≃L[ℂ] CoefficientOperatorProduct B)
    (hT : Continuous (coefficientProductWeakStarMap (A := A) (B := B) T)) :
    WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) ≃ₜ WeakDual ℂ (OperatorBoundedProduct.predual (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)) where
  toFun := coefficientProductWeakStarMap (A := A) (B := B) T
  invFun := coefficientProductWeakStarMap (A := B) (B := A) T.symm
  left_inv := coefficientProductWeakStarMap_symm_apply_apply T
  right_inv := coefficientProductWeakStarMap_apply_symm_apply T
  continuous_toFun := hT
  continuous_invFun := continuous_coefficientProductWeakStarMap_symm T hT

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
