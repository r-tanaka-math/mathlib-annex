/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientClosedProjection
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateRayProjection

/-!
# The actual pure-state projection section lies in the annihilator hull

A state's actual coordinate is obtained using the same inverse of
`pureStateCoordinatesEquiv`. Its rank-one projection being below the
displayed coordinate of an actual operator projection implies membership
in the actual hull of its annihilator left ideal.

Only this direction is asserted. It holds for every projection and uses
neither q-closedness nor an open/closed support classification. The reverse
direction for q-closed projections, and the full hull classification,
remain separate unfinished theorems.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section

open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual pure-state section below the displayed coordinate projection.
This is an operator-order condition on the same actual coordinate inverse,
and does not define q-closedness or hull membership. -/
def pureStateProjectionSection (q : CoefficientOperatorProduct A) :
    Set (PureNonUnitalState A) :=
  {omega | let c := (pureStateCoordinatesEquiv (A := A)).symm omega
    c.2.rankOneProjection ≤ q c.1}

@[simp]
theorem mem_pureStateProjectionSection (q : CoefficientOperatorProduct A)
    (omega : PureNonUnitalState A) :
    omega ∈ pureStateProjectionSection q ↔
      let c := (pureStateCoordinatesEquiv (A := A)).symm omega
      c.2.rankOneProjection ≤ q c.1 := Iff.rfl

/-- On displayed coordinates, the actual inverse recovers that same ray. -/
@[simp]
theorem pureStateOfCoordinates_mem_projectionSection
    (q : CoefficientOperatorProduct A) (c : PureStateCoordinates A) :
    pureStateOfCoordinates c ∈ pureStateProjectionSection q ↔
      c.2.rankOneProjection ≤ q c.1 := by
  simp only [mem_pureStateProjectionSection]
  rw [pureStateCoordinatesEquiv_symm_apply_apply]

/-- Range membership of the actual unit representative turns every
right-annihilator equation for q into the actual state's star-square zero. -/
theorem pureStateOfCoordinates_mem_hull_of_rankOneProjection_le
    (q : CoefficientOperatorProduct A) (hq : IsStarProjection q)
    (c : PureStateCoordinates A) (hc : c.2.rankOneProjection ≤ q c.1) :
    pureStateOfCoordinates c ∈ (coefficientProjectionLeftIdeal q).pureStateHull := by
  have hrange : c.2.unitRepresentative ∈ (q c.1).range :=
    (c.2.rankOneProjection_le_iff_unitRepresentative_mem (q c.1)
      (hq.map (OperatorBoundedProduct.coordinateEvaluation c.1))).mp hc
  obtain ⟨z, hz⟩ := hrange
  intro a ha
  change matrixCoefficient (coefficientComponentRepresentation c.1)
    c.2.unitRepresentative c.2.unitRepresentative (star a * a) = 0
  apply (matrixCoefficient_self_star_mul_self_eq_zero_iff
    (coefficientComponentRepresentation c.1) a c.2.unitRepresentative).mpr
  rw [← hz]
  exact (mem_coefficientProjectionLeftIdeal_iff_forall q a).mp ha c.1 z

/-- The implication uses the same actual inverse coordinate of omega.
No q-closedness assumption is needed in this direction. -/
theorem mem_hull_coefficientProjectionLeftIdeal_of_rankOneProjection_le
    (q : CoefficientOperatorProduct A) (hq : IsStarProjection q)
    (omega : PureNonUnitalState A)
    (homega : let c := (pureStateCoordinatesEquiv (A := A)).symm omega
      c.2.rankOneProjection ≤ q c.1) :
    omega ∈ (coefficientProjectionLeftIdeal q).pureStateHull := by
  have h := pureStateOfCoordinates_mem_hull_of_rankOneProjection_le q hq
    ((pureStateCoordinatesEquiv (A := A)).symm omega) homega
  simpa only [pureStateCoordinatesEquiv_apply_symm_apply] using h

/-- The actual projection section is contained in the actual annihilator
hull. The converse is not part of this theorem. -/
theorem pureStateProjectionSection_subset_hull
    (q : CoefficientOperatorProduct A) (hq : IsStarProjection q) :
    pureStateProjectionSection q ⊆ (coefficientProjectionLeftIdeal q).pureStateHull := by
  intro omega homega
  exact mem_hull_coefficientProjectionLeftIdeal_of_rankOneProjection_le q hq omega homega

@[simp]
theorem pureStateProjectionSection_zero :
    pureStateProjectionSection (0 : CoefficientOperatorProduct A) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro omega homega
  have h := pureStateProjectionSection_subset_hull
    (0 : CoefficientOperatorProduct A) (IsStarProjection.zero _) homega
  simpa only [coefficientProjectionLeftIdeal_zero, ClosedLeftIdeal.pureStateHull_top,
    Set.mem_empty_iff_false] using h

@[simp]
theorem pureStateProjectionSection_identity :
    pureStateProjectionSection (OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) = Set.univ := by
  ext omega
  constructor
  · intro _
    exact Set.mem_univ omega
  · intro _
    let c := (pureStateCoordinatesEquiv (A := A)).symm omega
    change c.2.rankOneProjection ≤ OperatorBoundedProduct.identity
      (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q) c.1
    change c.2.rankOneProjection ≤ 1
    apply (c.2.rankOneProjection_le_iff_unitRepresentative_mem 1 (IsStarProjection.one _)).mpr
    exact ⟨c.2.unitRepresentative, rfl⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
