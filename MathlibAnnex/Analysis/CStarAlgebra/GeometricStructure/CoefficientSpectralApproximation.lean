/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientSpectralChain
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Projection.SpectralIntegralBounds

/-!
# The actual full-envelope spectral-chain limit and its atomic value

The actual support-based closed lifts of the lower half-lines give a
specified monotone projection chain. One fixed nested dyadic grid defines
finite steps, a Cauchy sequence, and an actual self-adjoint norm limit in
the full all-state envelope. Its atomic restriction is the original X.

This completes the chain construction through its actual atomic value.
No claim here identifies all closed-set spectral projections of the limit
or asserts membership in the original multiplier range. Those are separate
remaining recognition obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section
open scoped CStarAlgebra
open Filter Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Fixed full-envelope approximants, all on the same support-based
closed-lift chain and the same bounded interval. -/
def coefficientSpectralDyadicStep (X : CoefficientOperatorProduct A) (n : ℕ) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  _root_.CStarAlgebra.projectionDyadicStep (coefficientSpectralHalfLineLift X)
    (-‖X‖ - 1) (2 * (‖X‖ + 1)) n

theorem coefficientEnvelopingToProduct_spectralDyadicStep
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t)))
    (n : ℕ) :
    (coefficientEnvelopingToProduct (A := A)) (coefficientSpectralDyadicStep X n) =
      OperatorBoundedProduct.spectralStep X
        (_root_.CStarAlgebra.projectionDyadicGrid (-‖X‖ - 1) (2 * (‖X‖ + 1)) n) (2 ^ n) :=
  coefficientEnvelopingToProduct_spectralLiftStep X hq
    (_root_.CStarAlgebra.projectionDyadicGrid (-‖X‖ - 1) (2 * (‖X‖ + 1)) n)
    (_root_.CStarAlgebra.projectionDyadicGrid (-‖X‖ - 1) (2 * (‖X‖ + 1)) n) (2 ^ n)

/-- Actual full-envelope Cauchy property, proved by two-fold refinement
and its geometric series estimate, not by faithfulness of atomic restriction. -/
theorem cauchySeq_coefficientSpectralDyadicStep
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    CauchySeq (coefficientSpectralDyadicStep X) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.cauchySeq_projectionDyadicStep (coefficientSpectralHalfLineLift X)
    (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))

/-- The actual full-envelope norm limit of the specified nested steps. -/
def coefficientSpectralIntegral (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.projectionDyadicIntegral (coefficientSpectralHalfLineLift X)
    (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))

theorem tendsto_coefficientSpectralDyadicStep_integral
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    Tendsto (coefficientSpectralDyadicStep X) atTop (𝓝 (coefficientSpectralIntegral X hq)) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.tendsto_projectionDyadicStep_integral (coefficientSpectralHalfLineLift X)
    (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))

theorem isSelfAdjoint_coefficientSpectralIntegral
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    IsSelfAdjoint (coefficientSpectralIntegral X hq) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.isSelfAdjoint_projectionDyadicIntegral (coefficientSpectralHalfLineLift X)
    (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))

/-- Every original closed half-line lift commutes with the same actual
full-envelope limit; no new spectral representative is selected. -/
theorem commute_spectralHalfLineLift_integral
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t)))
    (s : ℝ) :
    Commute (coefficientSpectralHalfLineLift X s) (coefficientSpectralIntegral X hq) := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  exact _root_.CStarAlgebra.commute_projectionDyadicIntegral (coefficientSpectralHalfLineLift X)
    (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one)) s

set_option maxHeartbeats 3550000 in
/-- Upper compression by each original closed half-line lift, on the
same actual integral. No right-continuity premise is introduced. -/
theorem spectralHalfLineLift_mul_integral_le
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t)))
    (s : ℝ) :
    coefficientSpectralHalfLineLift X s * coefficientSpectralIntegral X hq ≤
      s • coefficientSpectralHalfLineLift X s := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  have low (r : ℝ) : -r - 1 < -r := by linarith
  have high (r : ℝ) : r ≤ -r - 1 + 2 * (r + 1) := by linarith
  have hl := coefficientSpectralHalfLineLift_eq_zero X hX (low ‖X‖)
  have hr := coefficientSpectralHalfLineLift_eq_one X (high ‖X‖)
  have bound (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) [StarOrderedRing M.toStarSubalgebra]
      (Q : ℝ → M.toStarSubalgebra) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
      (l w : ℝ) (hw : 0 ≤ w) (hleft : Q l = 0) (hright : Q (l + w) = 1) (s : ℝ) :
      Q s * (_root_.CStarAlgebra.projectionDyadicIntegral Q hQ hmono l w hw) ≤ s • Q s :=
    _root_.CStarAlgebra.cut_mul_projectionDyadicIntegral_le Q hQ hmono l w hw hleft hright s
  exact bound (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (coefficientSpectralHalfLineLift X) (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))
    hl hr s

set_option maxHeartbeats 3550000 in
/-- Complementary lower compression at the same endpoint and for the
same full-envelope limit. The finite dyadic mesh error has been removed
by an actual norm-limit argument. -/
theorem smul_one_sub_spectralHalfLineLift_le_mul_integral
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t)))
    (s : ℝ) :
    s • (1 - coefficientSpectralHalfLineLift X s) ≤
      (1 - coefficientSpectralHalfLineLift X s) * coefficientSpectralIntegral X hq := by
  let : StarOrderedRing (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
    (fun (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) =>
      (show StarOrderedRing M.toStarSubalgebra from
        Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra))
          (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
  have low (r : ℝ) : -r - 1 < -r := by linarith
  have high (r : ℝ) : r ≤ -r - 1 + 2 * (r + 1) := by linarith
  have hl := coefficientSpectralHalfLineLift_eq_zero X hX (low ‖X‖)
  have hr := coefficientSpectralHalfLineLift_eq_one X (high ‖X‖)
  have bound (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) [StarOrderedRing M.toStarSubalgebra]
      (Q : ℝ → M.toStarSubalgebra) (hQ : ∀ t, IsStarProjection (Q t)) (hmono : Monotone Q)
      (l w : ℝ) (hw : 0 ≤ w) (hleft : Q l = 0) (hright : Q (l + w) = 1) (s : ℝ) :
      s • (1 - Q s) ≤ (1 - Q s) * (_root_.CStarAlgebra.projectionDyadicIntegral Q hQ hmono l w hw) :=
    _root_.CStarAlgebra.smul_one_sub_cut_le_mul_projectionDyadicIntegral Q hQ hmono l w hw hleft hright s
  exact bound (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (coefficientSpectralHalfLineLift X) (isStarProjection_coefficientSpectralHalfLineLift X)
    (monotone_coefficientSpectralHalfLineLift X hq) (-‖X‖ - 1) (2 * (‖X‖ + 1)) (by exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg X) zero_le_one))
    hl hr s

/-- The same actual atomic restriction is norm continuous on the full
envelope, directly from the existing bounded bidual map. -/
theorem continuous_coefficientEnvelopingToProduct :
    Continuous (coefficientEnvelopingToProduct (A := A)) :=
  (coefficientProductBidualExtension (A := A)).continuous.comp
    (bidualEnvelopingEquiv (A := A)).symm.continuous

/-- Exact actual value of the constructed full-envelope limit: it maps
to X itself, including arbitrary infinite coordinate spectra. -/
theorem coefficientEnvelopingToProduct_spectralIntegral
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    (coefficientEnvelopingToProduct (A := A)) (coefficientSpectralIntegral X hq) = X := by
  have hfull := (continuous_coefficientEnvelopingToProduct (A := A)).tendsto
    (coefficientSpectralIntegral X hq) |>.comp
      (tendsto_coefficientSpectralDyadicStep_integral X hq)
  have hatomic := OperatorBoundedProduct.tendsto_spectralStep_dyadic X hX
  apply tendsto_nhds_unique hfull
  exact hatomic.congr' (Filter.Eventually.of_forall fun n =>
    (coefficientEnvelopingToProduct_spectralDyadicStep X hq n).symm)

/-- The same constructed element on the literal existing Banach bidual
carrier, using the actual inverse of the fixed envelope equivalence. -/
def coefficientSpectralBidualLift (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    StrongDual ℂ (StrongDual ℂ A) :=
  (bidualEnvelopingEquiv (A := A)).symm (coefficientSpectralIntegral X hq)

@[simp]
theorem bidualEnvelopingEquiv_spectralBidualLift
    (X : CoefficientOperatorProduct A)
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    (bidualEnvelopingEquiv (A := A)) (coefficientSpectralBidualLift X hq) = coefficientSpectralIntegral X hq :=
  (bidualEnvelopingEquiv (A := A)).apply_symm_apply (coefficientSpectralIntegral X hq)

theorem coefficientProductBidualExtension_spectralBidualLift
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (hq : ∀ t : ℝ,
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X (Set.Iic t))) :
    (coefficientProductBidualExtension (A := A)) (coefficientSpectralBidualLift X hq) = X :=
  coefficientEnvelopingToProduct_spectralIntegral X hX hq

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
