/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.ClosedProjectionOrder
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedIdealEquiv

/-!
# Actual closed lifts and order reflection of atomic restriction

Every q-closed projection has one specific full-bidual closed lift: the
complement of the support of its original right-annihilator ideal.
This is an actual inverse to atomic restriction on all closed projections.
The map reflects the coordinatewise operator order, in both directions.

The proofs do not assert that atomic restriction is faithful on the full
bidual. Its injectivity here is confined to the actual closed projections.
In particular, orthogonality of arbitrary lifted elements is not inferred
from injectivity on this subset.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

open Set
open scoped LinearAlgebra.Projectivization
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The coordinate projection order reverses the original right-annihilator
ideals. This implication holds before q-closedness is imposed. -/
theorem coefficientProjectionLeftIdeal_le_of_forall_le
    {p q : CoefficientOperatorProduct A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ∀ i, p i ≤ q i) :
    coefficientProjectionLeftIdeal q ≤ coefficientProjectionLeftIdeal p := by
  apply coefficientProjectionLeftIdeal_le_of_mul_eq
  apply lp.ext
  funext i
  exact ((hp.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i)).le_iff_mul_eq_right
    (hq.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i))).mp (hpq i)

/-- Lower pure-state sections detect the actual coordinate projection order. -/
theorem forall_le_iff_projectionSection_subset
    {p q : CoefficientOperatorProduct A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (∀ i, p i ≤ q i) ↔ pureStateProjectionSection p ⊆ pureStateProjectionSection q := by
  constructor
  · intro h omega homega
    let c := (pureStateCoordinatesEquiv (A := A)).symm omega
    exact le_trans homega (h c.1)
  · intro h i
    apply (Projectivization.le_iff_forall_rankOneProjection_le
      (hp.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i))
      (hq.map (OperatorBoundedProduct.coordinateEvaluation (H := (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) i))).mpr
    intro r hr
    have hm : pureStateOfCoordinates ⟨i, r⟩ ∈ pureStateProjectionSection p :=
      (pureStateOfCoordinates_mem_projectionSection p ⟨i, r⟩).mpr hr
    exact (pureStateOfCoordinates_mem_projectionSection q ⟨i, r⟩).mp (h hm)

/-- A closed target projection reflects the annihilator inclusion; the
source projection need not be q-closed. -/
theorem forall_le_of_coefficientProjectionLeftIdeal_le
    {p q : CoefficientOperatorProduct A}
    (hp : IsStarProjection p) (hq : IsQClosedProjection q)
    (h : coefficientProjectionLeftIdeal q ≤ coefficientProjectionLeftIdeal p) :
    ∀ i, p i ≤ q i := by
  apply (forall_le_iff_projectionSection_subset hp hq.isStarProjection).mpr
  intro omega homega
  rw [← pureStateHull_coefficientProjectionLeftIdeal_eq_section q hq]
  have hm := pureStateProjectionSection_subset_hull p hp homega
  intro a ha
  exact hm a (h ha)

/-- Exact antitone order correspondence on the actual q-closed carrier. -/
theorem forall_le_iff_coefficientProjectionLeftIdeal_le
    {p q : CoefficientOperatorProduct A}
    (hp : IsQClosedProjection p) (hq : IsQClosedProjection q) :
    (∀ i, p i ≤ q i) ↔
      coefficientProjectionLeftIdeal q ≤ coefficientProjectionLeftIdeal p :=
  ⟨coefficientProjectionLeftIdeal_le_of_forall_le hp.isStarProjection hq.isStarProjection,
    forall_le_of_coefficientProjectionLeftIdeal_le hp.isStarProjection hq⟩

/-- Atomic restriction of a closed full-bidual projection has the same
original annihilator as its literal complementary support. -/
theorem coefficientProjectionLeftIdeal_coefficientProductBidualExtension
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : Bidual.IsAkemannClosed p) :
    coefficientProjectionLeftIdeal ((coefficientProductBidualExtension (A := A)) p) =
      Bidual.projectionLeftIdeal (Bidual.complement p) := by
  let L := Bidual.projectionLeftIdeal (Bidual.complement p)
  have he : L.qClosedProjection = (coefficientProductBidualExtension (A := A)) p := by
    dsimp only [ClosedLeftIdeal.qClosedProjection, L]
    rw [Bidual.support_projectionLeftIdeal hp, Bidual.complement_complement]
  rw [← he, coefficientProjectionLeftIdeal_qClosedProjection]

/-- A specified full closed lift, constructed without selecting an
arbitrary witness of the q-closed predicate. -/
def qClosedProjectionLift (q : CoefficientOperatorProduct A) :
    StrongDual ℂ (StrongDual ℂ A) :=
  Bidual.complement (coefficientProjectionLeftIdeal q).support

theorem isAkemannClosed_qClosedProjectionLift (q : CoefficientOperatorProduct A) :
    Bidual.IsAkemannClosed (qClosedProjectionLift q) :=
  (Bidual.isAkemannClosed_complement_iff _).mpr
    (coefficientProjectionLeftIdeal q).isAkemannOpen_support

/-- Forward value: the specified lift restricts to the same q-closed
operator family, in every coordinate. -/
theorem coefficientProductBidualExtension_qClosedProjectionLift
    {q : CoefficientOperatorProduct A} (hq : IsQClosedProjection q) :
    (coefficientProductBidualExtension (A := A)) (qClosedProjectionLift q) = q :=
  qClosedProjection_coefficientProjectionLeftIdeal q hq

/-- Inverse value: lifting the atomic image returns the original closed
full-bidual projection itself. -/
theorem qClosedProjectionLift_coefficientProductBidualExtension
    {p : StrongDual ℂ (StrongDual ℂ A)} (hp : Bidual.IsAkemannClosed p) :
    qClosedProjectionLift ((coefficientProductBidualExtension (A := A)) p) = p := by
  rw [qClosedProjectionLift,
    coefficientProjectionLeftIdeal_coefficientProductBidualExtension hp,
    Bidual.support_projectionLeftIdeal hp, Bidual.complement_complement]

/-- The actual atomic restriction is injective on all closed projections. -/
theorem injOn_coefficientProductBidualExtension_closedProjections :
    Set.InjOn (coefficientProductBidualExtension (A := A))
      {p | Bidual.IsAkemannClosed p} := by
  intro p hp q hq h
  have he := congrArg (qClosedProjectionLift (A := A)) h
  simpa only [qClosedProjectionLift_coefficientProductBidualExtension hp,
    qClosedProjectionLift_coefficientProductBidualExtension hq] using he

/-- Uniqueness of the actual closed lift, with no additional measurable
or central support data supplied by the caller. -/
theorem eq_qClosedProjectionLift_of_coefficientProductBidualExtension_eq
    {p : StrongDual ℂ (StrongDual ℂ A)} {q : CoefficientOperatorProduct A}
    (hp : Bidual.IsAkemannClosed p) (he : (coefficientProductBidualExtension (A := A)) p = q) :
    p = qClosedProjectionLift q := by
  rw [← he, qClosedProjectionLift_coefficientProductBidualExtension hp]

/-- The inverse has exactly the actual closed-projection range. -/
theorem image_qClosedProjectionLift_qClosedProjections :
    qClosedProjectionLift '' qClosedProjections A =
      {p : StrongDual ℂ (StrongDual ℂ A) | Bidual.IsAkemannClosed p} := by
  ext p
  constructor
  · rintro ⟨q, _, rfl⟩
    exact isAkemannClosed_qClosedProjectionLift q
  · intro hp
    refine ⟨(coefficientProductBidualExtension (A := A)) p, ⟨p, hp, rfl⟩, ?_⟩
    exact qClosedProjectionLift_coefficientProductBidualExtension hp

/-- Full closed projections and their actual atomic images, with the
specified support-based inverse and both literal inverse equations. -/
def closedProjectionAtomicEquiv :
    {p : StrongDual ℂ (StrongDual ℂ A) // Bidual.IsAkemannClosed p} ≃
      {q : CoefficientOperatorProduct A // IsQClosedProjection q} where
  toFun p := ⟨(coefficientProductBidualExtension (A := A)) p.val, p.val, p.property, rfl⟩
  invFun q := ⟨qClosedProjectionLift q.val, isAkemannClosed_qClosedProjectionLift q.val⟩
  left_inv p := Subtype.ext (qClosedProjectionLift_coefficientProductBidualExtension p.property)
  right_inv q := Subtype.ext (coefficientProductBidualExtension_qClosedProjectionLift q.property)

@[simp]
theorem closedProjectionAtomicEquiv_apply
    (p : {p : StrongDual ℂ (StrongDual ℂ A) // Bidual.IsAkemannClosed p}) :
    ((closedProjectionAtomicEquiv (A := A)) p).val = (coefficientProductBidualExtension (A := A)) p.val := rfl

@[simp]
theorem closedProjectionAtomicEquiv_symm_apply
    (q : {q : CoefficientOperatorProduct A // IsQClosedProjection q}) :
    ((closedProjectionAtomicEquiv (A := A)).symm q).val = qClosedProjectionLift q.val := rfl

/-- Atomic restriction reflects the actual closed-projection order.
The product side explicitly means the operator order in every component. -/
theorem coefficientProductBidualExtension_le_iff_closed
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : Bidual.IsAkemannClosed p) (hq : Bidual.IsAkemannClosed q) :
    (∀ i, (coefficientProductBidualExtension (A := A)) p i ≤ (coefficientProductBidualExtension (A := A)) q i) ↔
      (bidualEnvelopingEquiv (A := A)) p ≤ (bidualEnvelopingEquiv (A := A)) q := by
  have hs := forall_le_iff_coefficientProjectionLeftIdeal_le (A := A)
    (p := (coefficientProductBidualExtension (A := A)) p) (q := (coefficientProductBidualExtension (A := A)) q) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have he := congrArg₂ (fun L K : ClosedLeftIdeal A => L ≤ K)
    (coefficientProjectionLeftIdeal_coefficientProductBidualExtension hq)
    (coefficientProjectionLeftIdeal_coefficientProductBidualExtension hp)
  have ht := Bidual.closedProjection_le_iff_projectionLeftIdeal_le hp hq
  exact hs.trans ((Iff.of_eq he).trans ht.symm)

/-- The specified inverse preserves and reflects the same projection order. -/
theorem qClosedProjectionLift_le_iff
    {p q : CoefficientOperatorProduct A}
    (hp : IsQClosedProjection p) (hq : IsQClosedProjection q) :
    (bidualEnvelopingEquiv (A := A)) (qClosedProjectionLift p) ≤
        (bidualEnvelopingEquiv (A := A)) (qClosedProjectionLift q) ↔ ∀ i, p i ≤ q i := by
  rw [← coefficientProductBidualExtension_le_iff_closed
    (isAkemannClosed_qClosedProjectionLift p) (isAkemannClosed_qClosedProjectionLift q),
    coefficientProductBidualExtension_qClosedProjectionLift hp,
    coefficientProductBidualExtension_qClosedProjectionLift hq]

@[simp]
theorem qClosedProjectionLift_zero :
    qClosedProjectionLift (0 : CoefficientOperatorProduct A) = 0 := by
  rw [qClosedProjectionLift, coefficientProjectionLeftIdeal_zero,
    Bidual.support_top, Bidual.complement_bidualUnit]

@[simp]
theorem qClosedProjectionLift_identity :
    qClosedProjectionLift (OperatorBoundedProduct.identity
      (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i)) = bidualUnit := by
  rw [qClosedProjectionLift, coefficientProjectionLeftIdeal_identity,
    Bidual.support_bot, Bidual.complement_zero]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
