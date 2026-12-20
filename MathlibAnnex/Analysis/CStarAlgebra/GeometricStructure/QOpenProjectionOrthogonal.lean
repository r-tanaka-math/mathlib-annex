/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.SubalgebraSupportOrthogonal
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionOrder

/-!
# Atomic restriction reflects orthogonality of open projections

The proof uses actual products in the original hereditary star
subalgebras. Their atomic images are faithful because they are original
algebra elements. The represented support-supremum theorem then passes
that orthogonality to the full open supports.

No faithfulness of atomic restriction on all bidual elements is assumed,
and closed-lift uniqueness is not used as a substitute for this argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The original product test promotes orthogonality of the atomic
supports of two actual original star subalgebras to the full supports. -/
theorem subalgebraEnvelopingSupport_mul_eq_zero_of_atomic
    (D E : NonUnitalStarSubalgebra ℂ A)
    (h : (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport D) *
      (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport E) = 0) :
    Bidual.subalgebraEnvelopingSupport D * Bidual.subalgebraEnvelopingSupport E = 0 := by
  apply (Bidual.subalgebraEnvelopingSupport_mul_eq_zero_iff D E).mpr
  intro a b
  have ha : (coefficientProductEmbedding (A := A)) a.val *
      (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport D) =
        (coefficientProductEmbedding (A := A)) a.val := by
    simpa only [coefficientProductBidualExtension_arensProduct,
      coefficientProductBidualExtension_canonical] using
      congrArg (coefficientProductBidualExtension (A := A))
        (Bidual.arensProduct_canonical_subalgebraSupport D a)
  have hb : (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport E) *
      (coefficientProductEmbedding (A := A)) b.val = (coefficientProductEmbedding (A := A)) b.val := by
    simpa only [coefficientProductBidualExtension_arensProduct,
      coefficientProductBidualExtension_canonical] using
      congrArg (coefficientProductBidualExtension (A := A))
        (Bidual.arensProduct_subalgebraSupport_canonical E b)
  apply coefficientProductEmbedding_injective (A := A)
  have hm := (coefficientProductEmbedding (A := A)).map_mul' a.val b.val
  have hz := (coefficientProductEmbedding (A := A)).map_zero'
  refine hm.trans (Eq.trans ?_ hz.symm)
  calc
    (coefficientProductEmbedding (A := A)) a.val * (coefficientProductEmbedding (A := A)) b.val =
        ((coefficientProductEmbedding (A := A)) a.val *
          (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport D)) *
          ((coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport E) *
            (coefficientProductEmbedding (A := A)) b.val) := by rw [ha, hb]
    _ = (coefficientProductEmbedding (A := A)) a.val *
        ((coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport D) *
          (coefficientProductBidualExtension (A := A)) (Bidual.subalgebraSupport E)) *
          (coefficientProductEmbedding (A := A)) b.val := by simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- Orthogonality of full open projections is exactly orthogonality of
their actual atomic images. Zero projections and the full unit are included. -/
theorem coefficientProductBidualExtension_mul_eq_zero_iff_open
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsAkemannOpen p) (hq : Bidual.IsAkemannOpen q) :
    (coefficientProductBidualExtension (A := A)) p * (coefficientProductBidualExtension (A := A)) q = 0 ↔
      arensProduct p q = 0 := by
  constructor
  · intro h
    let L := Bidual.projectionLeftIdeal p
    let K := Bidual.projectionLeftIdeal q
    have hpL : L.support = p := Bidual.support_projectionLeftIdeal hp
    have hqK : K.support = q := Bidual.support_projectionLeftIdeal hq
    have hLK : L.envelopingSupport * K.envelopingSupport = 0 := by
      apply subalgebraEnvelopingSupport_mul_eq_zero_of_atomic L.starSubalgebra K.starSubalgebra
      change (coefficientProductBidualExtension (A := A)) L.support *
        (coefficientProductBidualExtension (A := A)) K.support = 0
      rw [hpL, hqK]
      exact h
    apply (bidualEnvelopingEquiv (A := A)).injective
    let E := bidualEnvelopingEquiv (A := A)
    have hL := (congrArg E hpL.symm).trans (ClosedLeftIdeal.bidualEnvelopingEquiv_support L)
    have hK := (congrArg E hqK.symm).trans (ClosedLeftIdeal.bidualEnvelopingEquiv_support K)
    have he := (bidualEnvelopingEquiv_arensProduct p q).trans (congrArg₂ (· * ·) hL hK)
    exact he.trans (hLK.trans E.map_zero.symm)
  · intro h
    let T := coefficientProductBidualExtension (A := A)
    exact (coefficientProductBidualExtension_arensProduct p q).symm.trans
      ((congrArg T h).trans T.map_zero)

/-- Atomic order also reflects an actual open projection lying below an
actual closed projection. The complementary projections in the proof are
open, so the reflection comes from original products and support suprema. -/
theorem coefficientProductBidualExtension_le_iff_open_closed
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsAkemannOpen p) (hq : Bidual.IsAkemannClosed q) :
    (∀ i, (coefficientProductBidualExtension (A := A)) p i ≤ (coefficientProductBidualExtension (A := A)) q i) ↔
      (bidualEnvelopingEquiv (A := A)) p ≤ (bidualEnvelopingEquiv (A := A)) q := by
  have hP := coefficientProductBidualExtension_isStarProjection hp.isStarProjection
  have hQ := coefficientProductBidualExtension_isStarProjection hq.isStarProjection
  have hcoord :
      (∀ i, (coefficientProductBidualExtension (A := A)) p i ≤ (coefficientProductBidualExtension (A := A)) q i) ↔
        (coefficientProductBidualExtension (A := A)) p *
          (coefficientProductBidualExtension (A := A)) (Bidual.complement q) = 0 := by
    constructor
    · intro h
      apply lp.ext
      funext i
      change (coefficientProductBidualExtension (A := A)) p i *
        (coefficientProductBidualExtension (A := A)) (Bidual.complement q) i = 0
      rw [coefficientProductBidualExtension_complement_apply, mul_sub, mul_one]
      apply sub_eq_zero.mpr
      exact (((hP.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)).le_iff_mul_eq_left
          (hQ.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i))).mp (h i)).symm
    · intro h i
      apply ((hP.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)).le_iff_mul_eq_left
        (hQ.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i))).mpr
      have he := congrArg (fun X : CoefficientOperatorProduct A => X i) h
      change (coefficientProductBidualExtension (A := A)) p i *
        (coefficientProductBidualExtension (A := A)) (Bidual.complement q) i = 0 at he
      rw [coefficientProductBidualExtension_complement_apply, mul_sub, mul_one] at he
      exact (sub_eq_zero.mp he).symm
  exact hcoord.trans ((coefficientProductBidualExtension_mul_eq_zero_iff_open hp hq).trans
    (Bidual.arensProduct_complement_eq_zero_iff hp.isStarProjection hq.isStarProjection))

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
