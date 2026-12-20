/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionTransport

/-!
# Actual left-ideal transport by the same pure-state and Jordan maps

The domain and codomain are all original norm-closed left ideals. Both
values are computed using the same actual projection map and its inverse.
The hull equation and the original-algebra right-annihilator carrier are
proved separately. No map on the original algebra's elements is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- Actual left-ideal equivalence via the already established inverse
between original ideals and actual q-closed projection families. -/
def coefficientClosedLeftIdealEquiv : ClosedLeftIdeal A ≃ ClosedLeftIdeal B :=
  (qClosedProjectionEquivClosedLeftIdeal (A := A)).symm.trans
    ((coefficientQClosedProjectionEquiv h hj d).trans
      (qClosedProjectionEquivClosedLeftIdeal (A := B)))

@[simp]
theorem coefficientClosedLeftIdealEquiv_apply (L : ClosedLeftIdeal A) :
    coefficientClosedLeftIdealEquiv h hj d L =
      coefficientProjectionLeftIdeal (coefficientProductJordanEquiv h hj d L.qClosedProjection) :=
  rfl

@[simp]
theorem coefficientClosedLeftIdealEquiv_symm_apply (M : ClosedLeftIdeal B) :
    (coefficientClosedLeftIdealEquiv h hj d).symm M =
      coefficientProjectionLeftIdeal ((coefficientProductJordanEquiv h hj d).symm
        M.qClosedProjection) := rfl

/-- The induced ideal has the actual transported support complement. -/
theorem qClosedProjection_coefficientClosedLeftIdealEquiv (L : ClosedLeftIdeal A) :
    (coefficientClosedLeftIdealEquiv h hj d L).qClosedProjection =
      coefficientProductJordanEquiv h hj d L.qClosedProjection := by
  exact qClosedProjection_coefficientProjectionLeftIdeal
    (coefficientProductJordanEquiv h hj d L.qClosedProjection)
    ((isQClosedProjection_coefficientProductJordanEquiv_iff h hj d _).mpr
      L.isQClosedProjection_qClosedProjection)

theorem qClosedProjection_coefficientClosedLeftIdealEquiv_symm (M : ClosedLeftIdeal B) :
    ((coefficientClosedLeftIdealEquiv h hj d).symm M).qClosedProjection =
      (coefficientProductJordanEquiv h hj d).symm M.qClosedProjection := by
  exact qClosedProjection_coefficientProjectionLeftIdeal
    ((coefficientProductJordanEquiv h hj d).symm M.qClosedProjection)
    ((isQClosedProjection_coefficientProductJordanEquiv_symm_iff h hj d _).mpr
      M.isQClosedProjection_qClosedProjection)

/-- Hull transport uses exactly the already constructed `F`. -/
theorem pureStateHull_coefficientClosedLeftIdealEquiv (L : ClosedLeftIdeal A) :
    (coefficientClosedLeftIdealEquiv h hj d L).pureStateHull =
      leftPureStateEquiv h hj d '' L.pureStateHull := by
  rw [(coefficientClosedLeftIdealEquiv h hj d L).pureStateHull_eq_projectionSection_qClosedProjection,
    qClosedProjection_coefficientClosedLeftIdealEquiv,
    ← image_projectionSection_leftPureStateEquiv,
    ← L.pureStateHull_eq_projectionSection_qClosedProjection]

theorem pureStateHull_coefficientClosedLeftIdealEquiv_symm (M : ClosedLeftIdeal B) :
    ((coefficientClosedLeftIdealEquiv h hj d).symm M).pureStateHull =
      (leftPureStateEquiv h hj d).symm '' M.pureStateHull := by
  rw [((coefficientClosedLeftIdealEquiv h hj d).symm M).pureStateHull_eq_projectionSection_qClosedProjection,
    qClosedProjection_coefficientClosedLeftIdealEquiv_symm,
    ← image_projectionSection_leftPureStateEquiv_symm,
    ← M.pureStateHull_eq_projectionSection_qClosedProjection]

/-- The original-algebra carrier uses multiplication by the projection
on the right; no right ideal or two-sided ideal is substituted. -/
theorem mem_coefficientClosedLeftIdealEquiv_iff (L : ClosedLeftIdeal A) (b : B) :
    b ∈ coefficientClosedLeftIdealEquiv h hj d L ↔
      coefficientProductEmbedding (A := B) b *
        coefficientProductJordanEquiv h hj d L.qClosedProjection = 0 := by
  rw [coefficientClosedLeftIdealEquiv_apply, mem_coefficientProjectionLeftIdeal]

/-- The complete-lattice consumer retains every component and vector. -/
theorem mem_coefficientClosedLeftIdealEquiv_iff_forall (L : ClosedLeftIdeal A) (b : B) :
    b ∈ coefficientClosedLeftIdealEquiv h hj d L ↔
      ∀ i : CoefficientComponentIndex B, ∀ xi : CoefficientComponentHilbert i,
        coefficientComponentRepresentation i b
          (coefficientProductJordanEquiv h hj d L.qClosedProjection i xi) = 0 := by
  rw [coefficientClosedLeftIdealEquiv_apply, mem_coefficientProjectionLeftIdeal_iff_forall]

theorem mem_coefficientClosedLeftIdealEquiv_symm_iff (M : ClosedLeftIdeal B) (a : A) :
    a ∈ (coefficientClosedLeftIdealEquiv h hj d).symm M ↔
      coefficientProductEmbedding (A := A) a *
        (coefficientProductJordanEquiv h hj d).symm M.qClosedProjection = 0 := by
  rw [coefficientClosedLeftIdealEquiv_symm_apply, mem_coefficientProjectionLeftIdeal]

/-- The output ideal is uniquely determined by that same transported hull. -/
theorem coefficientClosedLeftIdealEquiv_eq_of_hull_eq
    (L : ClosedLeftIdeal A) (M : ClosedLeftIdeal B)
    (hM : M.pureStateHull = leftPureStateEquiv h hj d '' L.pureStateHull) :
    coefficientClosedLeftIdealEquiv h hj d L = M := by
  apply ClosedLeftIdeal.pureStateHull_injective
  exact (pureStateHull_coefficientClosedLeftIdealEquiv h hj d L).trans hM.symm

theorem coefficientClosedLeftIdealEquiv_injective :
    Function.Injective (coefficientClosedLeftIdealEquiv h hj d) :=
  (coefficientClosedLeftIdealEquiv h hj d).injective

theorem coefficientClosedLeftIdealEquiv_surjective :
    Function.Surjective (coefficientClosedLeftIdealEquiv h hj d) :=
  (coefficientClosedLeftIdealEquiv h hj d).surjective

theorem range_coefficientClosedLeftIdealEquiv :
    Set.range (coefficientClosedLeftIdealEquiv h hj d) = Set.univ :=
  Set.range_eq_univ.mpr (coefficientClosedLeftIdealEquiv h hj d).surjective

@[simp]
theorem coefficientClosedLeftIdealEquiv_bot :
    coefficientClosedLeftIdealEquiv h hj d (⊥ : ClosedLeftIdeal A) = ⊥ := by
  rw [coefficientClosedLeftIdealEquiv_apply, ClosedLeftIdeal.qClosedProjection_bot,
    coefficientProductJordanEquiv_identity, coefficientProjectionLeftIdeal_identity]

@[simp]
theorem coefficientClosedLeftIdealEquiv_top :
    coefficientClosedLeftIdealEquiv h hj d (⊤ : ClosedLeftIdeal A) = ⊤ := by
  rw [coefficientClosedLeftIdealEquiv_apply, ClosedLeftIdeal.qClosedProjection_top,
    map_zero, coefficientProjectionLeftIdeal_zero]

/-- The full original assumptions supply the same construction. -/
def coefficientClosedLeftIdealEquivOfPreservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    ClosedLeftIdeal A ≃ ClosedLeftIdeal B :=
  coefficientClosedLeftIdealEquiv h hh.1 (coefficientComponentLocalImplementation h hh)

/-- The reduced original entrance also supplies the ideal equivalence. -/
def coefficientClosedLeftIdealEquivOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    ClosedLeftIdeal A ≃ ClosedLeftIdeal B :=
  coefficientClosedLeftIdealEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
