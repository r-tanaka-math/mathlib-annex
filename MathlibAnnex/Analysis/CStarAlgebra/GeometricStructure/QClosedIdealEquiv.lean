/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LeftIdealQClosed
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftPureStateSeparation

/-!
# Actual q-closed projections and all norm-closed left ideals

Pure-state separation identifies ideals from their hulls. Together with
the proved actual hull/ray-section formula and the explicit closed
support, this gives both inverse equations on the original carriers.
The right multiplication equation is retained without turning the ideal
into a two-sided ideal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section

open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual iInf/vector-kernel left ideal recovers the original ideal. -/
@[simp]
theorem coefficientProjectionLeftIdeal_qClosedProjection (L : ClosedLeftIdeal A) :
    coefficientProjectionLeftIdeal L.qClosedProjection = L := by
  apply ClosedLeftIdeal.pureStateHull_injective
  rw [pureStateHull_coefficientProjectionLeftIdeal_eq_section
    L.qClosedProjection L.isQClosedProjection_qClosedProjection,
    L.pureStateHull_eq_projectionSection_qClosedProjection]

/-- Conversely the specified closed support returns the same q-closed
operator family, not only an unspecified isomorphic projection. -/
@[simp]
theorem qClosedProjection_coefficientProjectionLeftIdeal
    (q : CoefficientOperatorProduct A) (hq : IsQClosedProjection q) :
    (coefficientProjectionLeftIdeal q).qClosedProjection = q := by
  apply injOn_pureStateProjectionSection_qClosedProjections
    (coefficientProjectionLeftIdeal q).isQClosedProjection_qClosedProjection hq
  rw [← (coefficientProjectionLeftIdeal q).pureStateHull_eq_projectionSection_qClosedProjection,
    pureStateHull_coefficientProjectionLeftIdeal_eq_section q hq]

/-- Equivalence on the actual q-closed projection and original closed-left-
ideal carriers, using the already defined maps in both directions. -/
def qClosedProjectionEquivClosedLeftIdeal :
    {q : CoefficientOperatorProduct A // IsQClosedProjection q} ≃ ClosedLeftIdeal A where
  toFun q := coefficientProjectionLeftIdeal q.val
  invFun L := ⟨L.qClosedProjection, L.isQClosedProjection_qClosedProjection⟩
  left_inv q := Subtype.ext (qClosedProjection_coefficientProjectionLeftIdeal q.val q.property)
  right_inv L := coefficientProjectionLeftIdeal_qClosedProjection L

@[simp]
theorem qClosedProjectionEquivClosedLeftIdeal_apply
    (q : {q : CoefficientOperatorProduct A // IsQClosedProjection q}) :
    (qClosedProjectionEquivClosedLeftIdeal (A := A)) q = coefficientProjectionLeftIdeal q.val := rfl

@[simp]
theorem qClosedProjectionEquivClosedLeftIdeal_symm_apply (L : ClosedLeftIdeal A) :
    ((qClosedProjectionEquivClosedLeftIdeal (A := A)).symm L).val = L.qClosedProjection := rfl

/-- Every closed left ideal has the exact specified atomic right-annihilator
carrier, including the original complete-lattice intersection consumer. -/
theorem mem_iff_coefficientProductEmbedding_mul_qClosedProjection_eq_zero
    (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L ↔ (coefficientProductEmbedding (A := A)) a * L.qClosedProjection = 0 := by
  simpa only [coefficientProjectionLeftIdeal_qClosedProjection] using
    (mem_coefficientProjectionLeftIdeal L.qClosedProjection a)

theorem mem_iff_forall_coefficient_qClosedProjection_apply_eq_zero
    (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L ↔ ∀ i : CoefficientComponentIndex A, ∀ xi : CoefficientComponentHilbert i,
      coefficientComponentRepresentation i a (L.qClosedProjection i xi) = 0 := by
  simpa only [coefficientProjectionLeftIdeal_qClosedProjection] using
    (mem_coefficientProjectionLeftIdeal_iff_forall L.qClosedProjection a)

/-- Range equality concerns all original closed left ideals. -/
theorem range_coefficientProjectionLeftIdeal_qClosedProjections :
    coefficientProjectionLeftIdeal '' qClosedProjections A = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro L
  exact ⟨L.qClosedProjection, L.isQClosedProjection_qClosedProjection,
    coefficientProjectionLeftIdeal_qClosedProjection L⟩

/-- A selected closed bidual lift is independent of that selection after
passing to its actual original-algebra annihilator ideal. -/
theorem qClosedProjection_eq_of_same_original_annihilator
    {p q : CoefficientOperatorProduct A} (hp : IsQClosedProjection p)
    (hq : IsQClosedProjection q)
    (h : ∀ a : A, (coefficientProductEmbedding (A := A)) a * p = 0 ↔
      (coefficientProductEmbedding (A := A)) a * q = 0) : p = q := by
  apply hp.eq_of_leftIdeal_eq hq
  apply ClosedLeftIdeal.ext
  intro a
  simpa only [mem_coefficientProjectionLeftIdeal] using h a

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
