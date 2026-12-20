/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.OpenProjectionIdeal
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionHull

/-!
# All actual left-ideal hulls are q-closed projection sections

The complement of the specified open support of a closed left ideal is
mapped by the existing atomic restriction. Its lower-ray section is
proved to be exactly that ideal's hull. This identifies the full two
families, including empty and whole hulls, and proves injectivity on the
actual q-closed projection family.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section

open Filter Set Topology
open scoped LinearAlgebra.Projectivization
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

namespace ClosedLeftIdeal

open NonUnitalCStarRepresentation

/-- The actual atomic image of the complement of this ideal's specified support. -/
def qClosedProjection (L : ClosedLeftIdeal A) : CoefficientOperatorProduct A :=
  (coefficientProductBidualExtension (A := A)) (Bidual.complement L.support)

theorem isQClosedProjection_qClosedProjection (L : ClosedLeftIdeal A) :
    IsQClosedProjection L.qClosedProjection :=
  ⟨Bidual.complement L.support,
    (Bidual.isAkemannClosed_complement_iff L.support).mpr L.isAkemannOpen_support, rfl⟩

set_option maxHeartbeats 3300000 in
theorem le_coefficientProjectionLeftIdeal_qClosedProjection (L : ClosedLeftIdeal A) :
    L ≤ coefficientProjectionLeftIdeal L.qClosedProjection := by
  intro a ha
  apply (mem_coefficientProjectionLeftIdeal L.qClosedProjection a).mpr
  have hm := congrArg (coefficientProductBidualExtension (A := A))
    (L.arensProduct_canonical_support_of_mem ha)
  rw [coefficientProductBidualExtension_arensProduct,
    coefficientProductBidualExtension_canonical] at hm
  have hsub := map_sub (coefficientProductBidualExtension (A := A))
    (bidualUnit (A := A)) L.support
  let X := coefficientProductEmbedding (A := A) a
  let Y := coefficientProductBidualExtension (A := A) L.support
  let I := OperatorBoundedProduct.identity
    (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
  have hc := hsub.trans (congrArg (fun U : CoefficientOperatorProduct A => U - Y)
    (coefficientProductBidualExtension_bidualUnit (A := A)))
  have he := congrArg (fun U : CoefficientOperatorProduct A => X * U) hc
  have hd := mul_sub X I Y
  have hr := congrArg₂ (fun U V : CoefficientOperatorProduct A => U - V)
    (OperatorBoundedProduct.mul_identity X) hm
  exact he.trans (hd.trans (hr.trans (sub_self X)))

/-- An arbitrary hull state kills the actual approximate-unit net of
`L ∩ L⋆`; its coordinate vector therefore lies below the closed support. -/
theorem pureStateHull_subset_projectionSection_qClosedProjection (L : ClosedLeftIdeal A) :
    L.pureStateHull ⊆ pureStateProjectionSection L.qClosedProjection := by
  intro omega homega
  obtain ⟨c, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
  apply (pureStateOfCoordinates_mem_projectionSection L.qClosedProjection c).mpr
  let D := L.starSubalgebra
  letI : IsClosed (D : Set A) := L.isClosed_starSubalgebra
  letI : StarOrderedRing D := Subtype.starOrderedRing (𝕜 := ℂ) D
  let s : Set D := {a | 0 ≤ a ∧ ‖a‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {a : D | 0 ≤ a} ∩ Metric.ball 0 1 := by
      ext a
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact CStarAlgebra.directedOn_nonneg_ball
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have hu := Bidual.stronglyConverges_positiveContractions_subalgebraSupport D
    L.isClosed_starSubalgebra
  have hw : Tendsto (fun e : s => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A e.val.val)) atTop
      (𝓝 (StrongDual.toWeakDual L.support)) := by
    apply Bidual.tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
    have he := extension_bidualEnvelopingEquiv_symm (A := A)
      (Bidual.subalgebraEnvelopingSupport D)
    have hconv := congrArg (ContinuousLinearMap.StronglyConverges
      (fun e : s => universalRepresentation (A := A) e.val.val) atTop) he.symm
    exact hconv.mp hu
  let pi := coefficientComponentRepresentation c.1
  have hm : Monotone (fun e : s => pi e.val.val) :=
    fun _ _ h => (OrderHomClass.mono pi) h
  have hp : ∀ e : s, 0 ≤ pi e.val.val := by
    intro e
    have he : (0 : A) ≤ e.val.val := e.property.1
    simpa only [map_zero] using (OrderHomClass.mono pi) he
  have hpi : Tendsto (fun e : s => ContinuousLinearMapWOT.ofCLM (pi e.val.val)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi L.support))) := by
    have ht : Tendsto (fun e : s => ContinuousLinearMapWOT.ofCLM
        (extension pi (NormedSpace.inclusionInDoubleDual ℂ A e.val.val))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi L.support))) :=
      (extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hw
    simpa only [extension_canonical] using ht
  have hs := ContinuousLinearMap.stronglyConverges_of_monotone_of_tendsto_wot hm hp hpi
  have hz (e : s) : pi e.val.val c.2.unitRepresentative = 0 := by
    apply (matrixCoefficient_self_star_mul_self_eq_zero_iff pi e.val.val
      c.2.unitRepresentative).mp
    exact homega e.val.val e.val.property.1
  have hzero : extension pi L.support c.2.unitRepresentative = 0 := by
    apply tendsto_nhds_unique (hs c.2.unitRepresentative)
    simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _ : s =>
        (0 : CoefficientComponentHilbert c.1)) atTop (𝓝 0))
  have hfix : L.qClosedProjection c.1 c.2.unitRepresentative = c.2.unitRepresentative := by
    rw [qClosedProjection, coefficientProductBidualExtension_complement_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      coefficientProductBidualExtension_apply, hzero, sub_zero]
  apply (c.2.rankOneProjection_le_iff_unitRepresentative_mem _
    (L.isQClosedProjection_qClosedProjection.isStarProjection.map
      (OperatorBoundedProduct.coordinateEvaluation c.1))).mpr
  exact ⟨c.2.unitRepresentative, hfix⟩

/-- Full hull realization by the actual q-closed projection, with no
additional ideal or state hypothesis. -/
theorem pureStateHull_eq_projectionSection_qClosedProjection (L : ClosedLeftIdeal A) :
    L.pureStateHull = pureStateProjectionSection L.qClosedProjection := by
  apply Set.Subset.antisymm L.pureStateHull_subset_projectionSection_qClosedProjection
  intro omega homega a ha
  have h := pureStateProjectionSection_subset_hull L.qClosedProjection
    L.isQClosedProjection_qClosedProjection.isStarProjection homega
  exact h a (L.le_coefficientProjectionLeftIdeal_qClosedProjection ha)

@[simp]
theorem qClosedProjection_bot :
    (⊥ : ClosedLeftIdeal A).qClosedProjection =
      OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) := by
  rw [qClosedProjection, Bidual.support_bot, Bidual.complement_zero,
    coefficientProductBidualExtension_bidualUnit]

@[simp]
theorem qClosedProjection_top : (⊤ : ClosedLeftIdeal A).qClosedProjection = 0 := by
  rw [qClosedProjection, Bidual.support_top, Bidual.complement_bidualUnit, map_zero]

end ClosedLeftIdeal

namespace NonUnitalCStarRepresentation

/-- The full q-closed lower-section family equals the full actual hull family. -/
theorem image_pureStateProjectionSection_qClosedProjections :
    pureStateProjectionSection '' qClosedProjections A = ClosedLeftIdeal.pureStateHullFamily (A := A) := by
  ext s
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨coefficientProjectionLeftIdeal q, ?_⟩
    exact pureStateHull_coefficientProjectionLeftIdeal_eq_section q hq
  · rintro ⟨L, rfl⟩
    exact ⟨L.qClosedProjection, L.isQClosedProjection_qClosedProjection,
      L.pureStateHull_eq_projectionSection_qClosedProjection.symm⟩

/-- Ray sections distinguish all actual q-closed projections. -/
theorem injOn_pureStateProjectionSection_qClosedProjections :
    Set.InjOn (pureStateProjectionSection (A := A)) (qClosedProjections A) := by
  intro p hp q hq hpq
  apply eq_of_forall_coefficientRayProjection_le_iff hp.isStarProjection hq.isStarProjection
  intro i r
  simpa only [pureStateOfCoordinates_mem_projectionSection] using
    (Set.ext_iff.mp hpq (pureStateOfCoordinates ⟨i, r⟩))

/-- Every actual left-ideal hull is attained by the same projection-section map. -/
theorem surjOn_pureStateProjectionSection_qClosedProjections :
    Set.SurjOn (pureStateProjectionSection (A := A)) (qClosedProjections A)
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
  intro s hs
  rw [← image_pureStateProjectionSection_qClosedProjections] at hs
  exact hs

end NonUnitalCStarRepresentation

end MathlibAnnex.Analysis.CStarAlgebra
