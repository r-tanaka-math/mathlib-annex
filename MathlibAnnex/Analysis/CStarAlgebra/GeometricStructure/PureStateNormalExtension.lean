/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicNormality
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateRayProjection

/-! # Actual normal extensions and literal rank-one supports

Each original pure nonunital state is a particular element of the actual
atomic predual.  Its extension is evaluation by that element.  The original
values, norm, positivity on star-squares, weak-star continuity, and full
left-annihilator support characterization are proved separately.  The
support is the existing `pureStateRayProjection`, and is uniquely determined
among actual projections by this characterization.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open scoped ComplexOrder

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instContinuousAddStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProduct
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexStrongDualSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedSpaceComplexSubtypeStrongDualPreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instTopologicalSpaceStrongDualComplexSubtypePreLpContinuousLinearMapIdMemAddSubgroupOperatorBoundedProductSubmodulePredual
attribute [local irreducible] MathlibAnnex.FunctionalCoefficient.positive cyclicCoefficientComponentData NonUnitalFunctional.representation NonUnitalFunctional.sourceVector
attribute [local irreducible] cyclicSubspace PositiveLinearMap.PreGNS
  PositiveLinearMap.ofPreGNS PositiveLinearMap.toPreGNS CStarMatrix.ofMatrix

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual coordinate vector state, bundled as an atomic predual element. -/
def pureStatePredual (omega : PureNonUnitalState A) : CoefficientPredual A :=
  let c := (pureStateCoordinatesEquiv (A := A)).symm omega
  ⟨OperatorBoundedProduct.coordinateFunctional (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) c.1 c.2.unitRepresentative c.2.unitRepresentative,
    OperatorBoundedProduct.coordinateFunctional_mem_predual (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) c.1 c.2.unitRepresentative c.2.unitRepresentative⟩

/-- The actual normal functional on the whole bounded operator product. -/
def pureStateNormalFunctional (omega : PureNonUnitalState A) :
    StrongDual ℂ (CoefficientOperatorProduct A) := (pureStatePredual omega).val

theorem pureStateNormalFunctional_apply (omega : PureNonUnitalState A)
    (X : CoefficientOperatorProduct A) :
    pureStateNormalFunctional omega X =
      let c := (pureStateCoordinatesEquiv (A := A)).symm omega
      inner ℂ c.2.unitRepresentative (X c.1 c.2.unitRepresentative) := rfl

/-- Restriction returns the very same original functional. -/
@[simp]
theorem coefficientPredualRestriction_pureStatePredual (omega : PureNonUnitalState A) :
    (coefficientPredualRestriction (A := A)) (pureStatePredual omega) = omega.val := by
  apply ContinuousLinearMap.ext
  intro a
  exact congrArg (fun state : PureNonUnitalState A => state.val a)
    ((pureStateCoordinatesEquiv (A := A)).apply_symm_apply omega)

@[simp]
theorem pureStateNormalFunctional_inclusion (omega : PureNonUnitalState A) (a : A) :
    pureStateNormalFunctional omega ((coefficientProductEmbedding (A := A)) a) = omega.val a :=
  congrArg (fun f : StrongDual ℂ A => f a)
    (coefficientPredualRestriction_pureStatePredual omega)

/-- Norm one is proved through the actual isometric restriction. -/
@[simp]
theorem norm_pureStateNormalFunctional (omega : PureNonUnitalState A) :
    ‖pureStateNormalFunctional omega‖ = 1 := by
  exact (norm_coefficientPredualRestriction (A := A) (pureStatePredual omega)).symm.trans
    ((congrArg (fun f : StrongDual ℂ A => ‖f‖)
      (coefficientPredualRestriction_pureStatePredual omega)).trans omega.norm_eq_one)

/-- The distinguished atomic identity has value one. -/
@[simp]
theorem pureStateNormalFunctional_identity (omega : PureNonUnitalState A) :
    pureStateNormalFunctional omega (OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) = 1 := by
  rw [pureStateNormalFunctional_apply]
  simp only [OperatorBoundedProduct.identity_apply, ContinuousLinearMap.one_apply,
    inner_self_eq_norm_sq_to_K, Projectivization.norm_unitRepresentative, RCLike.ofReal_one, one_pow]

/-- The Gram formula is on all operators in the actual product. -/
theorem pureStateNormalFunctional_star_mul_self (omega : PureNonUnitalState A)
    (X : CoefficientOperatorProduct A) :
    pureStateNormalFunctional omega (star X * X) =
      let c := (pureStateCoordinatesEquiv (A := A)).symm omega
      inner ℂ (X c.1 c.2.unitRepresentative) (X c.1 c.2.unitRepresentative) := by
  rw [pureStateNormalFunctional_apply]
  simp only [lp.infty_coeFn_mul, Pi.mul_apply, lp.star_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem pureStateNormalFunctional_star_mul_self_nonneg (omega : PureNonUnitalState A)
    (X : CoefficientOperatorProduct A) :
    0 ≤ pureStateNormalFunctional omega (star X * X) := by
  rw [pureStateNormalFunctional_star_mul_self]
  let c := (pureStateCoordinatesEquiv (A := A)).symm omega
  let y := X c.1 c.2.unitRepresentative
  exact Complex.nonneg_iff.mpr ⟨inner_self_nonneg (𝕜 := ℂ) (x := y),
    (inner_self_im (𝕜 := ℂ) y).symm⟩

/-- Positivity also holds for every family positive in the actual coordinate
Loewner orders. -/
theorem pureStateNormalFunctional_nonneg (omega : PureNonUnitalState A)
    (X : CoefficientOperatorProduct A) (hX : ∀ q, 0 ≤ X q) :
    0 ≤ pureStateNormalFunctional omega X := by
  rw [pureStateNormalFunctional_apply]
  let c := (pureStateCoordinatesEquiv (A := A)).symm omega
  have hp : ContinuousLinearMap.IsPositive (X c.1) := by
    simpa only [sub_zero] using (show ContinuousLinearMap.IsPositive (X c.1 - 0) from hX c.1)
  exact hp.inner_nonneg_right c.2.unitRepresentative

section
attribute [local irreducible] PositiveLinearMap.instSeminormedAddCommGroupPreGNS
  PositiveLinearMap.instInnerProductSpaceComplexPreGNS
  PositiveLinearMap.instAddCommGroupPreGNS PositiveLinearMap.instModuleComplexPreGNS
set_option maxHeartbeats 3400000 in
/-- Weak-star continuity is evaluation at an actual predual element. -/
theorem pureStateNormalFunctional_weakStarContinuous (omega : PureNonUnitalState A) :
    Continuous (fun F : WeakDual ℂ (CoefficientPredual A) =>
      pureStateNormalFunctional omega
        ((OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))).symm (WeakDual.toStrongDual F))) := by
  have h : (fun F : WeakDual ℂ (CoefficientPredual A) =>
      pureStateNormalFunctional omega
        ((OperatorBoundedProduct.predualEquiv (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q))).symm (WeakDual.toStrongDual F))) =
        fun F => F (pureStatePredual omega) := by
    funext F
    exact OperatorBoundedProduct.predualEquiv_symm_pairing (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) (WeakDual.toStrongDual F) (pureStatePredual omega)
  rw [h]
  exact WeakDual.eval_continuous (pureStatePredual omega)
end

/-- The actual support is the existing ray projection, characterized by
all left annihilators in the entire atomic algebra. -/
theorem pureStateNormalFunctional_star_mul_self_eq_zero_iff
    (omega : PureNonUnitalState A) (X : CoefficientOperatorProduct A) :
    pureStateNormalFunctional omega (star X * X) = 0 ↔
      X * pureStateRayProjection omega = 0 := by
  rw [pureStateNormalFunctional_star_mul_self]
  change inner ℂ (X ((pureStateCoordinatesEquiv (A := A)).symm omega).1
      ((pureStateCoordinatesEquiv (A := A)).symm omega).2.unitRepresentative)
    (X ((pureStateCoordinatesEquiv (A := A)).symm omega).1
      ((pureStateCoordinatesEquiv (A := A)).symm omega).2.unitRepresentative) = 0 ↔ _
  rw [inner_self_eq_zero]
  exact (mul_coefficientRayProjection_eq_zero_iff X _ _).symm

/-- The same normal extension evaluates its actual support to one. -/
@[simp]
theorem pureStateNormalFunctional_support (omega : PureNonUnitalState A) :
    pureStateNormalFunctional omega (pureStateRayProjection omega) = 1 := by
  change inner ℂ ((pureStateCoordinatesEquiv (A := A)).symm omega).2.unitRepresentative
    (coefficientRayProjection ((pureStateCoordinatesEquiv (A := A)).symm omega).1
      ((pureStateCoordinatesEquiv (A := A)).symm omega).2
      ((pureStateCoordinatesEquiv (A := A)).symm omega).1
      ((pureStateCoordinatesEquiv (A := A)).symm omega).2.unitRepresentative) = 1
  rw [coefficientRayProjection_apply_self, Projectivization.rankOneProjection_apply_unitRepresentative]
  simp only [inner_self_eq_norm_sq_to_K, Projectivization.norm_unitRepresentative,
    RCLike.ofReal_one, one_pow]

set_option maxHeartbeats 4800000 in
/-- Minimality of the actual support: a projection has state value one
exactly when it contains the actual supporting ray in its actual component. -/
theorem pureStateNormalFunctional_projection_eq_one_iff
    (omega : PureNonUnitalState A) (p : CoefficientOperatorProduct A)
    (hp : IsStarProjection p) :
    pureStateNormalFunctional omega p = 1 ↔
      let c := (pureStateCoordinatesEquiv (A := A)).symm omega
      c.2.rankOneProjection ≤ p c.1 := by
  let c := (pureStateCoordinatesEquiv (A := A)).symm omega
  have hpc := hp.map (OperatorBoundedProduct.coordinateEvaluation c.1)
  constructor
  · intro hvalue
    let I := OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    let R := I - p
    have hI : star I = I := by
      apply lp.ext
      funext q
      simp only [I, lp.star_apply, OperatorBoundedProduct.identity_apply, star_one]
    have hRstar : star R = R := by
      simp only [R, star_sub, hI, hp.isSelfAdjoint.star_eq]
    have hRidem : R * R = R := by
      have expand {E : Type u} [NonUnitalRing E] (e x : E)
          (ee : e * e = e) (xe : x * e = x) (ex : e * x = x) (xx : x * x = x) :
          (e - x) * (e - x) = e - x := by
        rw [mul_sub, sub_mul, sub_mul, ee, xe, ex, xx, sub_self, sub_zero]
      exact expand I p (OperatorBoundedProduct.mul_identity I)
        (OperatorBoundedProduct.mul_identity p) (OperatorBoundedProduct.identity_mul p)
        hp.isIdempotentElem.eq
    have hRvalue : pureStateNormalFunctional omega R = 0 := by
      change pureStateNormalFunctional omega (I - p) = 0
      rw [map_sub, pureStateNormalFunctional_identity, hvalue, sub_self]
    have hRzero : R * pureStateRayProjection omega = 0 := by
      apply (pureStateNormalFunctional_star_mul_self_eq_zero_iff omega R).mp
      rw [hRstar, hRidem, hRvalue]
    have hxi : p c.1 c.2.unitRepresentative = c.2.unitRepresentative := by
      have hz := (mul_coefficientRayProjection_eq_zero_iff R c.1 c.2).mp hRzero
      change c.2.unitRepresentative - p c.1 c.2.unitRepresentative = 0 at hz
      exact (sub_eq_zero.mp hz).symm
    exact (c.2.rankOneProjection_le_iff_unitRepresentative_mem (p c.1) hpc).mpr
      ⟨c.2.unitRepresentative, hxi⟩
  · intro hle
    have hr := (c.2.rankOneProjection_le_iff_unitRepresentative_mem (p c.1) hpc).mp hle
    obtain ⟨xi, hxi⟩ := hr
    have hfix : p c.1 c.2.unitRepresentative = c.2.unitRepresentative := by
      rw [← hxi]
      exact congrArg (fun T : CoefficientComponentHilbert c.1 →L[ℂ]
        CoefficientComponentHilbert c.1 => T xi) hpc.isIdempotentElem.eq
    change inner ℂ c.2.unitRepresentative (p c.1 c.2.unitRepresentative) = 1
    rw [hfix]
    simp only [inner_self_eq_norm_sq_to_K, c.2.norm_unitRepresentative,
      RCLike.ofReal_one, one_pow]

/-- The support characterization uniquely determines the actual projection.
Neither a selected support nor a normal-extension witness is an input. -/
theorem eq_pureStateRayProjection_of_annihilator
    (omega : PureNonUnitalState A) (p : CoefficientOperatorProduct A)
    (hp : IsStarProjection p)
    (hchar : ∀ X : CoefficientOperatorProduct A,
      pureStateNormalFunctional omega (star X * X) = 0 ↔ X * p = 0) :
    p = pureStateRayProjection omega := by
  let s := pureStateRayProjection omega
  let I := OperatorBoundedProduct.identity
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
  have hs := isStarProjection_pureStateRayProjection omega
  have hp0 : (I - p) * p = 0 := by
    rw [sub_mul, OperatorBoundedProduct.identity_mul, hp.isIdempotentElem.eq, sub_self]
  have hs0 : (I - s) * s = 0 := by
    rw [sub_mul, OperatorBoundedProduct.identity_mul, hs.isIdempotentElem.eq, sub_self]
  have hps : p * s = s := by
    have hzero := (pureStateNormalFunctional_star_mul_self_eq_zero_iff omega (I - p)).mp
      ((hchar (I - p)).mpr hp0)
    rw [sub_mul, OperatorBoundedProduct.identity_mul, sub_eq_zero] at hzero
    exact hzero.symm
  have hsp : s * p = p := by
    have hzero := (hchar (I - s)).mp
      ((pureStateNormalFunctional_star_mul_self_eq_zero_iff omega (I - s)).mpr hs0)
    rw [sub_mul, OperatorBoundedProduct.identity_mul, sub_eq_zero] at hzero
    exact hzero.symm
  have hps' : s * p = s := by
    have hstar := (star_mul p s).symm.trans
      ((congrArg (fun X : CoefficientOperatorProduct A => star X) hps).trans hs.isSelfAdjoint.star_eq)
    exact (congrArg₂ (fun x y : CoefficientOperatorProduct A => x * y)
      hs.isSelfAdjoint.star_eq.symm hp.isSelfAdjoint.star_eq.symm).trans hstar
  exact hsp.symm.trans hps'

/-- On the actual supported Banach-bidual corner, this normal extension is
the same fixed predual pairing. -/
theorem pureStateNormalFunctional_supported_pairing
    (omega : PureNonUnitalState A) (F : CoefficientSupportedBidual A) :
    pureStateNormalFunctional omega
      ((coefficientAtomicCornerEquiv (A := A)) ((coefficientSupportedBidualCornerEquiv (A := A)) F)) =
        F.val omega.val := by
  rw [coefficientSupportedBidualCornerEquiv_product]
  change (pureStatePredual omega).val
    ((coefficientProductBidualExtension (A := A)) (WeakDual.toStrongDual F.val)) = _
  rw [coefficientPredualRestriction_pairing, coefficientPredualRestriction_pureStatePredual]
  rfl

theorem pureStateNormalFunctional_supported_weakStarContinuous (omega : PureNonUnitalState A) :
    Continuous (fun F : CoefficientSupportedBidual A =>
      pureStateNormalFunctional omega
        ((coefficientAtomicCornerEquiv (A := A)) ((coefficientSupportedBidualCornerEquiv (A := A)) F))) := by
  simp only [pureStateNormalFunctional_supported_pairing]
  exact (WeakDual.eval_continuous omega.val).comp continuous_subtype_val

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
