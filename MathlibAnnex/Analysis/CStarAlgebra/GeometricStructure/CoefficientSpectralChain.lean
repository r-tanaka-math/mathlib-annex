/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionOrder
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicEquiv
import MathlibAnnex.Analysis.CStarAlgebra.Projection.Chain
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralBounds

/-!
# The actual closed half-line lift and its finite step sums

Each half-line projection is lifted by the already specified annihilator
support construction. Order reflection applies to two closed projections,
so the resulting full-envelope chain is monotone. Orthogonality of its
increments then follows from the order in that same envelope.

The original product operator may have arbitrary spectrum. These results
give literal step sums and their coordinate values, but do not assert that
their norm limit is a multiplier or has all closed spectral projections.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open Set
open scoped BigOperators
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The specified closed lift of the actual atomic half-line projection,
viewed in the actual all-state enveloping algebra. -/
def coefficientSpectralHalfLineLift (X : CoefficientOperatorProduct A) (t : ℝ) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  (bidualEnvelopingEquiv (A := A))
    ((qClosedProjectionLift (A := A)) (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))

theorem isStarProjection_coefficientSpectralHalfLineLift
    (X : CoefficientOperatorProduct A) (t : ℝ) :
    IsStarProjection (coefficientSpectralHalfLineLift X t) :=
  (isAkemannClosed_qClosedProjectionLift
    (OperatorBoundedProduct.closedSpectralProjection X (Iic t))).isStarProjection

/-- The support-based closed lift has the same actual atomic value. -/
theorem coefficientEnvelopingToProduct_spectralHalfLineLift
    (X : CoefficientOperatorProduct A) (t : ℝ)
    (hq : IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t))) :
    (coefficientEnvelopingToProduct (A := A)) (coefficientSpectralHalfLineLift X t) =
      OperatorBoundedProduct.closedSpectralProjection X (Iic t) := by
  have he := coefficientEnvelopingToProduct_bidual (A := A)
    ((qClosedProjectionLift (A := A)) (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
  exact he.trans (coefficientProductBidualExtension_qClosedProjectionLift (A := A) hq)

/-- Monotonicity uses closed/closed order reflection, without claiming
faithfulness on arbitrary full-bidual elements. -/
theorem monotone_coefficientSpectralHalfLineLift
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t))) :
    Monotone (coefficientSpectralHalfLineLift X) := by
  intro s t hst
  apply (qClosedProjectionLift_le_iff (hq s) (hq t)).mpr
  exact OperatorBoundedProduct.closedSpectralProjection_mono X
    (fun x hx => hx.trans hst)

theorem coefficientSpectralHalfLineLift_eq_zero
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    {t : ℝ} (ht : t < -‖X‖) : coefficientSpectralHalfLineLift X t = 0 := by
  have he := congrArg (qClosedProjectionLift (A := A))
    (OperatorBoundedProduct.closedSpectralProjection_Iic_eq_zero X hX ht)
  exact (congrArg (bidualEnvelopingEquiv (A := A)) (he.trans
    (qClosedProjectionLift_zero (A := A)))).trans (bidualEnvelopingEquiv (A := A)).map_zero

theorem coefficientSpectralHalfLineLift_eq_one
    (X : CoefficientOperatorProduct A) {t : ℝ} (ht : ‖X‖ ≤ t) :
    coefficientSpectralHalfLineLift X t = 1 := by
  have he := congrArg (qClosedProjectionLift (A := A))
    (OperatorBoundedProduct.closedSpectralProjection_Iic_eq_identity X ht)
  exact (congrArg (bidualEnvelopingEquiv (A := A)) (he.trans
    (qClosedProjectionLift_identity (A := A)))).trans (bidualEnvelopingEquiv_bidualUnit (A := A))

/-- A finite step sum in the full envelope using the same specified
closed lifts at each partition point. -/
def coefficientSpectralLiftStep (X : CoefficientOperatorProduct A)
    (t r : ℕ → ℝ) (n : ℕ) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  _root_.CStarAlgebra.projectionChainStep (fun i => coefficientSpectralHalfLineLift X (t i)) r n

open scoped CStarAlgebra

theorem isSelfAdjoint_coefficientSpectralLiftStep
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (t r : ℕ → ℝ) (ht : Monotone t) (n : ℕ) :
    IsSelfAdjoint (coefficientSpectralLiftStep X t r n) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.isSelfAdjoint_projectionChainStep
    (fun i => coefficientSpectralHalfLineLift X (t i))
    (fun i => isStarProjection_coefficientSpectralHalfLineLift X (t i))
    ((monotone_coefficientSpectralHalfLineLift X hq).comp ht) r n

/-- Literal value of the finite full-envelope step sum under the actual
atomic restriction; no inverse is reselected for any summand. -/
theorem coefficientEnvelopingToProduct_spectralLiftStep
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (t r : ℕ → ℝ) (n : ℕ) :
    (coefficientEnvelopingToProduct (A := A)) (coefficientSpectralLiftStep X t r n) =
      ∑ i ∈ Finset.range n, r i •
        (OperatorBoundedProduct.closedSpectralProjection X (Iic (t (i + 1))) -
          OperatorBoundedProduct.closedSpectralProjection X (Iic (t i))) := by
  let L : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra →ₗ[ℝ]
      CoefficientOperatorProduct A :=
    ({ toFun := (coefficientEnvelopingToProduct (A := A))
       map_add' := (coefficientEnvelopingToProduct (A := A)).map_add'
       map_smul' := (coefficientEnvelopingToProduct (A := A)).map_smul' } : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra →ₗ[ℂ] CoefficientOperatorProduct A).restrictScalars ℝ
  have push {E F : Type u} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      (D : E →ₗ[ℝ] F) (P : ℕ → E) (Q : ℕ → F) (he : ∀ i, D (P i) = Q i) :
      D (∑ i ∈ Finset.range n, r i • (P (i + 1) - P i)) =
      ∑ i ∈ Finset.range n, r i • (Q (i + 1) - Q i) := by
    simp only [map_sum, map_smul, map_sub, he]
  have hx := push (E := (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (F := CoefficientOperatorProduct A) L (fun i => coefficientSpectralHalfLineLift X (t i))
    (fun i => OperatorBoundedProduct.closedSpectralProjection X (Iic (t i)))
    (fun i => coefficientEnvelopingToProduct_spectralHalfLineLift X _ (hq (t i)))
  exact hx

/-- The uniform coefficient bound is taken in the full envelope itself. -/
theorem norm_coefficientSpectralLiftStep_le
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (t r : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hr : ∀ i < n, |r i| ≤ C) :
    ‖coefficientSpectralLiftStep X t r n‖ ≤ C := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.norm_projectionChainStep_le
    (fun i => coefficientSpectralHalfLineLift X (t i))
    (fun i => isStarProjection_coefficientSpectralHalfLineLift X (t i))
    ((monotone_coefficientSpectralHalfLineLift X hq).comp ht) r n hC hr

/-- Uniform change of coefficients on the same full-envelope chain. -/
theorem norm_coefficientSpectralLiftStep_sub_le
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Iic t)))
    (t r s : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hrs : ∀ i < n, |r i - s i| ≤ ε) :
    ‖coefficientSpectralLiftStep X t r n - coefficientSpectralLiftStep X t s n‖ ≤ ε := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.norm_projectionChainStep_sub_le
    (fun i => coefficientSpectralHalfLineLift X (t i))
    (fun i => isStarProjection_coefficientSpectralHalfLineLift X (t i))
    ((monotone_coefficientSpectralHalfLineLift X hq).comp ht) r s n hε hrs

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
