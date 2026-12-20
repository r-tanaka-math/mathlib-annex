/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionOrthogonal

/-!
# Atomic order for limits of actual monotone original nets

The order is reflected only with the displayed actual approximation.
There is no faithfulness assertion for arbitrary full-bidual elements.
The decreasing case follows from an upper semicontinuous affine maximum
on unitization states. The increasing case is its additive order dual.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option Elab.async false
noncomputable section

open Filter Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Atomic nonpositivity is reflected for an actual decreasing original
net with the specified full-bidual limit. -/
theorem bidualEnvelopingEquiv_nonpos_of_antitone_of_atomic_nonpos
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (n : ι → A) (hn : Antitone n) (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint ((bidualEnvelopingEquiv (A := A)) F))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
      (𝓝 (StrongDual.toWeakDual F)))
    (hatomic : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A)) F i ≤ 0) :
    (bidualEnvelopingEquiv (A := A)) F ≤ 0 :=
  Bidual.bidualEnvelopingEquiv_nonpos_of_forall_pureNonUnitalState F hF
    (Bidual.upperSemicontinuousOn_weakUnitizationEvaluation_of_antitone n hn F hlim)
    (bidual_apply_pureNonUnitalState_nonpos_of_atomic_nonpos F hatomic)

/-- Additive order dual, retaining the same actual limit and index net. -/
theorem bidualEnvelopingEquiv_nonneg_of_monotone_of_atomic_nonneg
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (n : ι → A) (hn : Monotone n) (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint ((bidualEnvelopingEquiv (A := A)) F))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
      (𝓝 (StrongDual.toWeakDual F)))
    (hatomic : ∀ i : CoefficientComponentIndex A,
      0 ≤ (coefficientProductBidualExtension (A := A)) F i) :
    0 ≤ (bidualEnvelopingEquiv (A := A)) F := by
  have he : bidualEnvelopingEquiv (A := A) (-F) = -bidualEnvelopingEquiv (A := A) F :=
    map_neg (bidualEnvelopingEquiv (A := A)).toLinearEquiv.toLinearMap F
  have h := bidualEnvelopingEquiv_nonpos_of_antitone_of_atomic_nonpos
    (fun i => -n i) (fun _ _ hij => neg_le_neg (hn hij)) (-F)
    (by rw [he]; exact hF.neg)
    (by simpa only [map_neg] using! hlim.neg)
    (fun i => by
      have hn := map_neg (coefficientProductBidualExtension (A := A)) F
      exact (congrArg (fun X : CoefficientOperatorProduct A => X i) hn).trans_le
        (neg_nonpos.mpr (hatomic i)))
  exact neg_nonpos.mp (he.symm.trans_le h)

/-- A bound by an actual original element is reflected from atomic
coordinates along a decreasing original net. The subtracted bound is
an actual canonical value, so its state evaluation is continuous. -/
theorem bidualEnvelopingEquiv_le_canonical_of_antitone_of_atomic_le
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (n : ι → A) (hn : Antitone n) (F : StrongDual ℂ (StrongDual ℂ A))
    (hF : IsSelfAdjoint ((bidualEnvelopingEquiv (A := A)) F))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (n i))) atTop
      (𝓝 (StrongDual.toWeakDual F)))
    (b : A) (hb : IsSelfAdjoint b)
    (hatomic : ∀ i : CoefficientComponentIndex A,
      (coefficientProductBidualExtension (A := A)) F i ≤ (coefficientProductEmbedding (A := A)) b i) :
    (bidualEnvelopingEquiv (A := A)) F ≤ (envelopingInclusion (A := A)) b := by
  have hcanon : IsSelfAdjoint ((bidualEnvelopingEquiv (A := A))
      (NormedSpace.inclusionInDoubleDual ℂ A b)) := by
    rw [bidualEnvelopingEquiv_canonical]
    exact hb.map (envelopingInclusion (A := A))
  have h := bidualEnvelopingEquiv_nonpos_of_antitone_of_atomic_nonpos
    (fun i => n i - b) (fun _ _ hij => sub_le_sub_right (hn hij) b)
    (F - NormedSpace.inclusionInDoubleDual ℂ A b)
    (by simpa only [LinearIsometryEquiv.map_sub] using hF.sub hcanon)
    (by simpa only [map_sub] using! (hlim.sub_const (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A b))))
    (fun i => by
      let E := coefficientProductBidualExtension (A := A)
      have he := (map_sub E F (NormedSpace.inclusionInDoubleDual ℂ A b)).trans
        (congrArg (fun X : CoefficientOperatorProduct A => E F - X)
          (coefficientProductBidualExtension_canonical b))
      exact (congrArg (fun X : CoefficientOperatorProduct A => X i) he).trans_le
        (sub_nonpos.mpr (hatomic i)))
  simpa only [LinearIsometryEquiv.map_sub, bidualEnvelopingEquiv_canonical, sub_nonpos] using h

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
