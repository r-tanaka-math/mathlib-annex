/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.AkemannNet
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateProjectionHull
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Q-closed projections and their actual pure-state hulls

The reverse hull implication uses the actual positive inclusion net for
the complementary open bidual projection. Every term annihilates the
closed projection, and the same net converges strongly in the selected
irreducible representation. This identifies the hull with the rank-one
lower section without defining q-closedness by that conclusion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section

open Filter Set Topology CFC
open scoped LinearAlgebra.Projectivization
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Arbitrary-index q-closed witnesses normalize to the original actual
directed-set predicate; the source index universe is unrestricted. -/
theorem IsQClosedProjectionNet.isQClosedProjection {q : CoefficientOperatorProduct A}
    (hq : IsQClosedProjectionNet.{u, v} q) : IsQClosedProjection q := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨p, hp.isAkemannClosed, rfl⟩

theorem isQClosedProjectionNet_iff (q : CoefficientOperatorProduct A) :
    IsQClosedProjectionNet.{u, u} q ↔ IsQClosedProjection q :=
  ⟨IsQClosedProjectionNet.isQClosedProjection, IsQClosedProjection.isQClosedProjectionNet⟩

/-- The actual coordinate extension sends the complementary bidual
projection to the literal complementary coordinate operator. -/
theorem coefficientProductBidualExtension_complement_apply
    (p : StrongDual ℂ (StrongDual ℂ A)) (i : CoefficientComponentIndex A) :
    (coefficientProductBidualExtension (A := A)) (Bidual.complement p) i =
      1 - (coefficientProductBidualExtension (A := A)) p i := by
  have hsub := (map_sub (coefficientProductBidualExtension (A := A)) (bidualUnit (A := A)) p).trans
    (congrArg (fun x => x - coefficientProductBidualExtension (A := A) p)
      (coefficientProductBidualExtension_bidualUnit (A := A)))
  exact congrArg (fun X : CoefficientOperatorProduct A => X i) hsub

/-- Every original positive term below the open complementary projection
belongs to the actual annihilator left ideal of the closed atomic image. -/
theorem mem_coefficientProjectionLeftIdeal_of_akemann_term
    (p : StrongDual ℂ (StrongDual ℂ A)) (hp : Bidual.IsStarProjection p)
    (s : Set A) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hpos : ∀ a ∈ s, 0 ≤ a)
    (hlim : Tendsto (fun a : s => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A a.val)) atTop
      (𝓝 (StrongDual.toWeakDual (Bidual.complement p))))
    (a : s) : a.val ∈ coefficientProjectionLeftIdeal ((coefficientProductBidualExtension (A := A)) p) := by
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  apply (mem_coefficientProjectionLeftIdeal_iff_forall _ _).mpr
  intro i xi
  let pi := coefficientComponentRepresentation i
  have hmono : Monotone (fun b : s => pi b.val) := by
    intro b c hbc
    exact (OrderHomClass.mono pi) hbc
  have hwot : Tendsto (fun b : s => ContinuousLinearMapWOT.ofCLM (pi b.val)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi (Bidual.complement p)))) := by
    have hm : Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM
        (extension pi (NormedSpace.inclusionInDoubleDual ℂ A a.val))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi (Bidual.complement p)))) :=
      (extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim
    simpa only [extension_canonical] using hm
  have hle : pi a.val ≤ extension pi (Bidual.complement p) :=
    (ContinuousLinearMap.isLUB_of_tendsto_wot_of_monotone hmono hwot).1
      (Set.mem_range_self a)
  have hapos : 0 ≤ pi a.val := by
    simpa only [map_zero] using (OrderHomClass.mono pi) (hpos a.val a.property)
  have hproj : IsStarProjection (extension pi (Bidual.complement p)) :=
    (coefficientProductBidualExtension_isStarProjection hp.complement).map
      (OperatorBoundedProduct.coordinateEvaluation i)
  have hmul : pi a.val * extension pi (Bidual.complement p) = pi a.val :=
    (hproj.mul_right_and_mul_left_of_nonneg_of_le hapos hle).1
  change pi a.val ((coefficientProductBidualExtension (A := A)) p i xi) = 0
  have hc : extension pi (Bidual.complement p) =
      1 - (coefficientProductBidualExtension (A := A)) p i :=
    coefficientProductBidualExtension_complement_apply p i
  rw [hc, mul_sub, mul_one] at hmul
  have hz : pi a.val * (coefficientProductBidualExtension (A := A)) p i = 0 := by
    exact sub_eq_self.mp hmul
  exact congrArg (fun T : CoefficientComponentHilbert i →L[ℂ] CoefficientComponentHilbert i => T xi) hz

/-- The reverse hull implication for actual q-closed projections. The
same positive net witnesses the result in the state's actual component. -/
theorem rankOneProjection_le_of_mem_hull_coefficientProjectionLeftIdeal
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q)
    (c : PureStateCoordinates A)
    (homega : pureStateOfCoordinates c ∈ (coefficientProjectionLeftIdeal q).pureStateHull) :
    c.2.rankOneProjection ≤ q c.1 := by
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨hpopen, s, hne, hdir, hpos, hlim⟩ := hp
  have hpclosed : Bidual.IsStarProjection p := by
    simpa only [Bidual.complement_complement] using hpopen.complement
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  let pi := coefficientComponentRepresentation c.1
  have hmono : Monotone (fun a : s => pi a.val) := by
    intro a b hab
    exact (OrderHomClass.mono pi) hab
  have hpositive : ∀ a : s, 0 ≤ pi a.val := by
    intro a
    simpa only [map_zero] using (OrderHomClass.mono pi) (hpos a.val a.property)
  have hwot : Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM (pi a.val)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi (Bidual.complement p)))) := by
    have hm : Tendsto (fun a : s => ContinuousLinearMapWOT.ofCLM
        (extension pi (NormedSpace.inclusionInDoubleDual ℂ A a.val))) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi (Bidual.complement p)))) :=
      (extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim
    simpa only [extension_canonical] using hm
  have hstrong := ContinuousLinearMap.stronglyConverges_of_monotone_of_tendsto_wot
    hmono hpositive hwot
  have hzero (a : s) : pi a.val c.2.unitRepresentative = 0 := by
    apply (matrixCoefficient_self_star_mul_self_eq_zero_iff pi a.val
      c.2.unitRepresentative).mp
    exact homega a.val (mem_coefficientProjectionLeftIdeal_of_akemann_term
      p hpclosed s hne hdir hpos hlim a)
  have hpzero : extension pi (Bidual.complement p) c.2.unitRepresentative = 0 := by
    apply tendsto_nhds_unique (hstrong c.2.unitRepresentative)
    simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : s =>
        (0 : CoefficientComponentHilbert c.1)) atTop (𝓝 0))
  have hfix : (coefficientProductBidualExtension (A := A)) p c.1 c.2.unitRepresentative =
      c.2.unitRepresentative := by
    change (coefficientProductBidualExtension (A := A)) (Bidual.complement p) c.1
      c.2.unitRepresentative = 0 at hpzero
    rw [coefficientProductBidualExtension_complement_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at hpzero
    exact (sub_eq_zero.mp hpzero).symm
  apply (c.2.rankOneProjection_le_iff_unitRepresentative_mem _
    ((coefficientProductBidualExtension_isStarProjection hpclosed).map
      (OperatorBoundedProduct.coordinateEvaluation c.1))).mpr
  exact ⟨c.2.unitRepresentative, hfix⟩

/-- Exact equality of the actual hull and actual ray-lower section. -/
theorem pureStateHull_coefficientProjectionLeftIdeal_eq_section
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q) :
    (coefficientProjectionLeftIdeal q).pureStateHull = pureStateProjectionSection q := by
  apply Set.Subset.antisymm
  · intro omega homega
    obtain ⟨c, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
    apply (pureStateOfCoordinates_mem_projectionSection q c).mpr
    exact rankOneProjection_le_of_mem_hull_coefficientProjectionLeftIdeal q hq c homega
  · exact pureStateProjectionSection_subset_hull q hq.isStarProjection

/-- A q-closed projection is determined by its actual annihilator hull. -/
theorem IsQClosedProjection.eq_of_pureStateHull_eq
    {p q : CoefficientOperatorProduct A} (hp : IsQClosedProjection p)
    (hq : IsQClosedProjection q)
    (h : (coefficientProjectionLeftIdeal p).pureStateHull =
      (coefficientProjectionLeftIdeal q).pureStateHull) : p = q := by
  rw [pureStateHull_coefficientProjectionLeftIdeal_eq_section p hp,
    pureStateHull_coefficientProjectionLeftIdeal_eq_section q hq] at h
  apply eq_of_forall_coefficientRayProjection_le_iff hp.isStarProjection hq.isStarProjection
  intro i r
  simpa only [pureStateOfCoordinates_mem_projectionSection] using
    (Set.ext_iff.mp h (pureStateOfCoordinates ⟨i, r⟩))

/-- Actual q-closed projections with the same closed left ideal coincide. -/
theorem IsQClosedProjection.eq_of_leftIdeal_eq
    {p q : CoefficientOperatorProduct A} (hp : IsQClosedProjection p)
    (hq : IsQClosedProjection q)
    (h : coefficientProjectionLeftIdeal p = coefficientProjectionLeftIdeal q) : p = q :=
  hp.eq_of_pureStateHull_eq hq (congrArg ClosedLeftIdeal.pureStateHull h)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
