/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2ExplicitTransposition
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientTransition

/-!
# The weighted-left counterexample on the same actual M₂ carrier

The two source directions are orthogonal. Their original output directions
are the two Hadamard rays. After `diag(2,1)⁻¹` the squared transition is `9/25`,
so the absolute inner product of unit representatives is exactly `3/5`.
The existing common-normer criterion proves the failure of the raw second
closure; the raw first closure is preserved for all subsets by literal kernel
images in `FiniteOperatorKernels`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

def differenceVector : Hilbert 2 := standardVector 0 - standardVector 1

theorem differenceVector_ne_zero : differenceVector ≠ 0 := by
  intro hz
  have h := congrArg (fun x : Hilbert 2 => x 0) hz
  norm_num [differenceVector] at h

def differenceRay : ℙ ℂ (Hilbert 2) :=
  Projectivization.mk ℂ differenceVector differenceVector_ne_zero

theorem transitionProbability_standardRays :
    Projectivization.transitionProbability (standardRay 0) (standardRay 1) = 0 := by
  rw [standardRay, standardRay,
    Projectivization.transitionProbability_mk_of_norm_eq_one _ _
      (norm_standardVector 0) (norm_standardVector 1)]
  simp

theorem transitionProbability_HadamardRays :
    Projectivization.transitionProbability sumRay differenceRay = 0 := by
  rw [sumRay, differenceRay]
  apply (Projectivization.transitionProbability_mk_eq_zero_iff _ _ _ _).mpr
  simp [sumVector, differenceVector, inner_add_left, inner_sub_right]

@[simp]
theorem weightedDiagonal_symm_apply (x : Hilbert 2) (i : Fin 2) :
    weightedDiagonal.symm x i = (![(1 / 2 : ℂ), 1] i) * x i := by
  change diagonalOperator ![(1 / 2 : ℂ), 1] x i = _
  exact diagonalOperator_apply _ x i

theorem inner_weighted_HadamardVectors :
    inner ℂ (weightedDiagonal.symm sumVector) (weightedDiagonal.symm differenceVector) =
      (-3 / 4 : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  norm_num [RCLike.inner_apply,
    sumVector, differenceVector, weightedDiagonal_symm_apply]

theorem norm_sq_weighted_sumVector : ‖weightedDiagonal.symm sumVector‖ ^ 2 = 5 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [sumVector, weightedDiagonal_symm_apply]

theorem norm_sq_weighted_differenceVector :
    ‖weightedDiagonal.symm differenceVector‖ ^ 2 = 5 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [differenceVector, weightedDiagonal_symm_apply]

theorem transitionProbability_weighted_HadamardRays :
    Projectivization.transitionProbability
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv sumRay)
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv differenceRay) = 9 / 25 := by
  rw [sumRay, differenceRay, linearRayEquiv_mk, linearRayEquiv_mk,
    Projectivization.transitionProbability_mk]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [inner_weighted_HadamardVectors,
    norm_sq_weighted_sumVector, norm_sq_weighted_differenceVector]
  norm_num

theorem inner_norm_weighted_HadamardRays :
    ‖inner ℂ
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv sumRay).unitRepresentative
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv differenceRay).unitRepresentative‖ =
      3 / 5 := by
  have h := transitionProbability_weighted_HadamardRays
  rw [Projectivization.transitionProbability_unitRepresentative] at h
  nlinarith [norm_nonneg (inner ℂ
    (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv sumRay).unitRepresentative
    (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv differenceRay).unitRepresentative)]

def hadamardPointPlus : RayPair 2 := (standardRay 0, sumRay)
def hadamardPointMinus : RayPair 2 := (standardRay 1, differenceRay)

def hadamardFilterPlus := coordinateEquiv 2 hadamardPointPlus
def hadamardFilterMinus := coordinateEquiv 2 hadamardPointMinus

theorem hadamardPair_meetClosure_ne_univ :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {hadamardFilterPlus, hadamardFilterMinus} ≠ Set.univ := by
  letI : Nontrivial (ℙ ℂ (Hilbert 2)) :=
    ⟨⟨standardRay 0, standardRay 1, standardRay_zero_ne_one⟩⟩
  apply (meetClosure_pair_ne_univ_iff_transitionProbability_eq
    (identityRepresentation 2) (identity_isIrreducible 2)
    hadamardPointPlus hadamardPointMinus).mpr
  change Projectivization.transitionProbability (standardRay 0) (standardRay 1) =
    Projectivization.transitionProbability sumRay differenceRay
  rw [transitionProbability_standardRays, transitionProbability_HadamardRays]

theorem weighted_hadamardPair_meetClosure_eq_univ :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
      {weightedFilterMap hadamardFilterPlus, weightedFilterMap hadamardFilterMinus} =
      Set.univ := by
  letI : Nontrivial (ℙ ℂ (Hilbert 2)) :=
    ⟨⟨standardRay 0, standardRay 1, standardRay_zero_ne_one⟩⟩
  by_contra hne
  have htp := (meetClosure_pair_ne_univ_iff_transitionProbability_eq
    (identityRepresentation 2) (identity_isIrreducible 2)
    (weightedRayPair 2 weightedDiagonal hadamardPointPlus)
    (weightedRayPair 2 weightedDiagonal hadamardPointMinus)).mp
      (by
        unfold weightedFilterMap hadamardFilterPlus hadamardFilterMinus at hne
        rw [coordinateFilterMap_apply, coordinateFilterMap_apply] at hne
        exact hne)
  change Projectivization.transitionProbability (standardRay 0) (standardRay 1) =
    Projectivization.transitionProbability
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv sumRay)
      (linearRayEquiv 2 weightedDiagonal.symm.toLinearEquiv differenceRay) at htp
  rw [transitionProbability_standardRays, transitionProbability_weighted_HadamardRays] at htp
  norm_num at htp

theorem weightedFilterMap_not_preserves_meetClosure :
    ¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) weightedFilterMap := by
  intro h
  have hh := h {hadamardFilterPlus, hadamardFilterMinus}
  simp only [Set.image_insert_eq, Set.image_singleton,
    weighted_hadamardPair_meetClosure_eq_univ] at hh
  have he := congrArg (Set.image weightedFilterMap.symm) hh
  apply hadamardPair_meetClosure_ne_univ
  simpa only [Equiv.symm_image_image, Set.image_univ, Set.range_eq_univ.mpr weightedFilterMap.symm.surjective] using he

/-- Both noninclusions use the same actual operator-norm C⋆-algebra and the
same existing maximal-filter carrier. -/
theorem two_raw_closure_automorphism_conditions_independent :
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) h ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) ∧
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) h) :=
  ⟨⟨weightedFilterMap, weightedFilterMap_preserves_joinClosure,
      weightedFilterMap_not_preserves_meetClosure⟩,
    ⟨axisTransposition, axisTransposition_preserves_meetClosure,
      axisTransposition_not_preserves_joinClosure⟩⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
