/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.StateOrder
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateNormalExtension
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionOrder

/-!
# Atomic reflection for two closed projections

Atomic restriction is not faithful on the whole bidual. Here the two
projections are closed. Their sum, after an original sandwich, has an
upper semicontinuous state evaluation. Pure-state values therefore control
the full order through the compact unitization state space.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Set
open scoped ComplexOrder CStarAlgebra
open MathlibAnnex.RepresentedBidual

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

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The normal pure-state extension evaluates the same original functional
on every literal full-bidual element, not only on a chosen supported corner. -/
@[simp]
theorem pureStateNormalFunctional_coefficientProductBidualExtension
    (omega : PureNonUnitalState A) (F : StrongDual ℂ (StrongDual ℂ A)) :
    pureStateNormalFunctional omega ((coefficientProductBidualExtension (A := A)) F) = F omega.val := by
  change (pureStatePredual omega).val ((coefficientProductBidualExtension (A := A)) F) = _
  rw [coefficientPredualRestriction_pairing, coefficientPredualRestriction_pureStatePredual]

theorem coefficientProductBidualExtension_quadraticBidual
    (a : A) (F : StrongDual ℂ (StrongDual ℂ A)) :
    (coefficientProductBidualExtension (A := A)) (Bidual.quadraticBidual a F) =
      star ((coefficientProductEmbedding (A := A)) a) * (coefficientProductBidualExtension (A := A)) F *
        (coefficientProductEmbedding (A := A)) a := by
  simp only [Bidual.quadraticBidual, coefficientProductBidualExtension_arensProduct,
    coefficientProductBidualExtension_canonical, map_star, mul_assoc]

/-- A pure-state sign follows from coordinate signs of the actual atomic
image. This is an evaluation identity, not full-bidual order reflection. -/
theorem bidual_apply_pureNonUnitalState_nonpos_of_atomic_nonpos
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : ∀ i : CoefficientComponentIndex A, (coefficientProductBidualExtension (A := A)) F i ≤ 0)
    (omega : PureNonUnitalState A) : (F omega.val).re ≤ 0 := by
  have h := pureStateNormalFunctional_nonneg omega
    (-(coefficientProductBidualExtension (A := A)) F) (fun i => neg_nonneg.mpr (hF i))
  have hr := (Complex.nonneg_iff.mp h).1
  rw [map_neg, pureStateNormalFunctional_coefficientProductBidualExtension,
    Complex.neg_re] at hr
  exact neg_nonneg.mp hr

/-- The full sum bound for two closed projections is reflected from the
actual coordinate order. No closedness of the sum is assumed. -/
theorem bidualEnvelopingEquiv_add_le_one_of_atomic_of_isAkemannClosed
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsAkemannClosed p) (hq : Bidual.IsAkemannClosed q)
    (hatomic : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A)) p i + (coefficientProductBidualExtension (A := A)) q i ≤ 1) :
    (bidualEnvelopingEquiv (A := A)) p + (bidualEnvelopingEquiv (A := A)) q ≤ 1 := by
  let F := p + q - bidualUnit (A := A)
  have he : (bidualEnvelopingEquiv (A := A)) F =
      bidualEnvelopingEquiv (A := A) p + bidualEnvelopingEquiv (A := A) q - 1 :=
    (LinearIsometryEquiv.map_sub (bidualEnvelopingEquiv (A := A)) (p + q) (bidualUnit (A := A))).trans
      (congrArg₂ (fun x y : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra => x - y)
        (LinearIsometryEquiv.map_add (bidualEnvelopingEquiv (A := A)) p q) (bidualEnvelopingEquiv_bidualUnit (A := A)))
  have hF : IsSelfAdjoint ((bidualEnvelopingEquiv (A := A)) F) := by
    rw [he]
    exact (hp.isStarProjection.isSelfAdjoint.add hq.isStarProjection.isSelfAdjoint).sub
      (IsStarProjection.one _).isSelfAdjoint
  have hnonpos : (bidualEnvelopingEquiv (A := A)) F ≤ 0 := by
    apply Bidual.bidualEnvelopingEquiv_nonpos_of_forall_quadraticBidual_nonpos F hF
    intro a
    apply Bidual.bidualEnvelopingEquiv_nonpos_of_forall_pureNonUnitalState
      (Bidual.quadraticBidual a F)
      (Bidual.isSelfAdjoint_bidualEnvelopingEquiv_quadraticBidual a hF)
    · have hpusc :=
        Bidual.upperSemicontinuousOn_weakUnitizationEvaluation_quadratic_of_isAkemannClosed hp a
      have hqusc :=
        Bidual.upperSemicontinuousOn_weakUnitizationEvaluation_quadratic_of_isAkemannClosed hq a
      have hc := (Bidual.continuous_weakUnitizationEvaluation_canonical
        (star a * a)).neg.continuousOn.upperSemicontinuousOn
          (s := weakStateSpace (Unitization ℂ A))
      convert (hpusc.add hqusc).add hc using 1
      ext phi
      simp only [F, Bidual.quadraticBidual_sub, Bidual.quadraticBidual_add,
        Bidual.quadraticBidual_bidualUnit, Bidual.weakUnitizationEvaluation_sub,
        Bidual.weakUnitizationEvaluation_add, sub_eq_add_neg, Pi.neg_apply]
    · apply bidual_apply_pureNonUnitalState_nonpos_of_atomic_nonpos
      intro i
      have hi : (coefficientProductBidualExtension (A := A)) F i ≤ 0 := by
        let E := coefficientProductBidualExtension (A := A)
        have hu := (map_sub E (p + q) (bidualUnit (A := A))).trans
          (congrArg₂ (fun x y : CoefficientOperatorProduct A => x - y)
            (map_add E p q) (coefficientProductBidualExtension_bidualUnit (A := A)))
        exact (congrArg (fun X : CoefficientOperatorProduct A => X i) hu).trans_le
          (sub_nonpos.mpr (hatomic i))
      have hc := star_left_conjugate_nonneg (neg_nonneg.mpr hi)
        ((coefficientProductEmbedding (A := A)) a i)
      rw [coefficientProductBidualExtension_quadraticBidual]
      change star ((coefficientProductEmbedding (A := A)) a i) * (coefficientProductBidualExtension (A := A)) F i *
        (coefficientProductEmbedding (A := A)) a i ≤ 0
      have hn : 0 ≤ -(star ((coefficientProductEmbedding (A := A)) a i) *
          (coefficientProductBidualExtension (A := A)) F i * (coefficientProductEmbedding (A := A)) a i) := by
        simpa only [mul_neg, neg_mul] using hc
      exact neg_nonneg.mp hn
  exact sub_nonpos.mp (he.symm.trans_le hnonpos)

set_option maxHeartbeats 3750000 in
/-- Orthogonality of two actual closed bidual projections is reflected
by the atomic restriction. Both projection assumptions are essential. -/
theorem coefficientProductBidualExtension_mul_eq_zero_iff_closed
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsAkemannClosed p) (hq : Bidual.IsAkemannClosed q) :
    (coefficientProductBidualExtension (A := A)) p * (coefficientProductBidualExtension (A := A)) q = 0 ↔
      arensProduct p q = 0 := by
  constructor
  · intro h
    have hP := coefficientProductBidualExtension_isStarProjection hp.isStarProjection
    have hQ := coefficientProductBidualExtension_isStarProjection hq.isStarProjection
    have hatomic : ∀ i : CoefficientComponentIndex A,
        (coefficientProductBidualExtension (A := A)) p i + (coefficientProductBidualExtension (A := A)) q i ≤ 1 := by
      intro i
      have hpi := hP.map (OperatorBoundedProduct.coordinateEvaluation i)
      have hqi := hQ.map (OperatorBoundedProduct.coordinateEvaluation i)
      have hi : (coefficientProductBidualExtension (A := A)) p i * (coefficientProductBidualExtension (A := A)) q i = 0 :=
        congrArg (fun X : CoefficientOperatorProduct A => X i) h
      exact sub_nonneg.mp ((hpi.add hqi hi).one_sub.nonneg)
    have hsum := bidualEnvelopingEquiv_add_le_one_of_atomic_of_isAkemannClosed hp hq hatomic
    have hle : (bidualEnvelopingEquiv (A := A)) p ≤ 1 - (bidualEnvelopingEquiv (A := A)) q :=
      (le_sub_iff_add_le).mpr hsum
    let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
      (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (M : VonNeumannAlgebra H) =>
        (show StarOrderedRing M.toStarSubalgebra from
          Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
            (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    have hm := (hp.isStarProjection.le_iff_mul_eq_left hq.isStarProjection.one_sub).mp hle
    have cancel {E : Type u} [Ring E] (x y : E) (hz : x * (1 - y) = x) : x * y = 0 := by
      rw [mul_sub, mul_one] at hz
      exact sub_eq_self.mp hz
    have hzero := cancel (bidualEnvelopingEquiv (A := A) p) (bidualEnvelopingEquiv (A := A) q) hm
    apply (bidualEnvelopingEquiv (A := A)).injective
    exact (bidualEnvelopingEquiv_arensProduct p q).trans
      (hzero.trans (LinearIsometryEquiv.map_zero (bidualEnvelopingEquiv (A := A))).symm)
  · intro h
    rw [← coefficientProductBidualExtension_arensProduct, h, map_zero]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
