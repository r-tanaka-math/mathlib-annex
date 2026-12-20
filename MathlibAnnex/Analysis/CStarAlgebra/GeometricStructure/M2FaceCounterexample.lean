/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2PiecewiseFilterLift

/-!
# The second four-kernel witness and a nonconvex maximal-face image

The filter lift preserves literal ray-saturated filter membership and pointwise
norm. Its image of an actual maximal unit-ball face need not be convex.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

def diagonalProjectionZero : Algebra 2 := diagonalOperator ![(1 : ℂ), 0]
def diagonalProjectionOne : Algebra 2 := diagonalOperator ![(0 : ℂ), 1]
def diagonalSign : Algebra 2 := diagonalOperator ![(1 : ℂ), -1]

theorem mixedFilter_mem_join_axis_cross :
    mixedFilter ∈ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)
      {axisFilterZero, crossFilter} := by
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
    ℂ (Algebra 2)).mpr
  intro a ha
  have hp := Set.mem_iInter.mp (Set.mem_iInter.mp ha axisFilterZero) (by simp)
  have hr := Set.mem_iInter.mp (Set.mem_iInter.mp ha crossFilter) (by simp)
  rw [kernel_axisFilterZero] at hp
  rw [kernel_crossFilter] at hr
  rw [kernel_mixedFilter]
  change (a (standardVector 0)) 0 + (a (standardVector 0)) 1 = 0
  change (a (standardVector 0)) 0 = 0 at hp
  change (a (standardVector 0)) 1 = 0 at hr
  rw [hp, hr, add_zero]

theorem diagonalProjectionZero_kernel_witness :
    diagonalProjectionZero ∈ NormedSpace.birkhoffJamesKernel ℂ
        (axisFilterOne : Set (Algebra 2)) ∧
    diagonalProjectionZero ∈ NormedSpace.birkhoffJamesKernel ℂ
        (crossFilter : Set (Algebra 2)) ∧
    diagonalProjectionZero ∉ NormedSpace.birkhoffJamesKernel ℂ
        (mixedFilter : Set (Algebra 2)) := by
  rw [kernel_axisFilterOne, kernel_crossFilter, kernel_mixedFilter]
  norm_num [diagonalProjectionZero, diagonalOperator_apply]

theorem mixedFilter_notMem_join_axisOne_cross :
    mixedFilter ∉ NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)
      {axisFilterOne, crossFilter} := by
  intro h
  apply diagonalProjectionZero_kernel_witness.2.2
  apply (NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset
    ℂ (Algebra 2)).mp h
  apply Set.mem_iInter.mpr
  intro U
  apply Set.mem_iInter.mpr
  intro hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl
  · exact diagonalProjectionZero_kernel_witness.1
  · exact diagonalProjectionZero_kernel_witness.2.1

def axisSupportFace : Set (Algebra 2) :=
  NormedSpace.unitBallSupportFace ℂ
    (matrixCoefficient (identityRepresentation 2) (standardVector 0) (standardVector 0))

theorem axisSupportFace_isMaximalFace : NormedSpace.IsMaximalFace axisSupportFace := by
  letI : PartialOrder (Algebra 2) := CStarAlgebra.spectralOrder (Algebra 2)
  letI : StarOrderedRing (Algebra 2) := CStarAlgebra.spectralOrderedRing (Algebra 2)
  exact isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall
    (matrixCoefficient_mem_extremePoints_dual_closedBall_of_isIrreducible
      (identityRepresentation 2) (identity_isIrreducible 2)
      (standardVector 0) (standardVector 0)
      (norm_standardVector 0) (norm_standardVector 0))

theorem axisSupportFace_subset_sphere : axisSupportFace ⊆ Metric.sphere (0 : Algebra 2) 1 := by
  apply NormedSpace.unitBallSupportFace_subset_sphere ℂ
  simpa only [norm_standardVector, one_mul] using
    norm_matrixCoefficient_le (identityRepresentation 2) (standardVector 0) (standardVector 0)

theorem diagonalProjectionZero_mem_axisSupportFace : diagonalProjectionZero ∈ axisSupportFace := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    norm_num [diagonalProjectionZero, norm_diagonalOperator_two]
  · change inner ℂ (standardVector 0) (diagonalProjectionZero (standardVector 0)) = 1
    norm_num [diagonalProjectionZero, diagonalOperator_apply]

theorem diagonalSign_mem_axisSupportFace : diagonalSign ∈ axisSupportFace := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    norm_num [diagonalSign, norm_diagonalOperator_two]
  · change inner ℂ (standardVector 0) (diagonalSign (standardVector 0)) = 1
    norm_num [diagonalSign, diagonalOperator_apply]

@[simp]
theorem piecewiseDiagonalSwap_diagonalProjectionZero :
    piecewiseDiagonalSwap diagonalProjectionZero = diagonalProjectionOne := by
  rw [diagonalProjectionZero, piecewiseDiagonalSwap_diagonal]
  norm_num [swappedDiagonal, diagonalProjectionOne]

@[simp]
theorem piecewiseDiagonalSwap_diagonalSign : piecewiseDiagonalSwap diagonalSign = diagonalSign := by
  rw [diagonalSign, piecewiseDiagonalSwap_diagonal]
  norm_num

theorem midpoint_diagonalProjectionOne_diagonalSign :
    (1 / 2 : ℝ) • diagonalProjectionOne + (1 / 2 : ℝ) • diagonalSign =
      (1 / 2 : ℝ) • diagonalProjectionZero := by
  ext x i
  fin_cases i <;>
    norm_num [diagonalProjectionZero, diagonalProjectionOne, diagonalSign,
      diagonalOperator_apply, RCLike.real_smul_eq_coe_smul, smul_eq_mul] <;> ring

theorem piecewiseDiagonalSwap_axisSupportFace_not_convex :
    ¬ Convex ℝ (piecewiseDiagonalSwapEquiv '' axisSupportFace) := by
  intro hconv
  have hx : diagonalProjectionOne ∈ piecewiseDiagonalSwapEquiv '' axisSupportFace := by
    exact ⟨diagonalProjectionZero, diagonalProjectionZero_mem_axisSupportFace,
      piecewiseDiagonalSwap_diagonalProjectionZero⟩
  have hy : diagonalSign ∈ piecewiseDiagonalSwapEquiv '' axisSupportFace := by
    exact ⟨diagonalSign, diagonalSign_mem_axisSupportFace, piecewiseDiagonalSwap_diagonalSign⟩
  have hm := hconv hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [midpoint_diagonalProjectionOne_diagonalSign] at hm
  obtain ⟨a, ha, hTa⟩ := hm
  have han : ‖a‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using axisSupportFace_subset_sphere ha
  have hn : ‖(1 / 2 : ℝ) • diagonalProjectionZero‖ = 1 := by
    rw [← hTa]
    exact (norm_piecewiseDiagonalSwap a).trans han
  norm_num [norm_smul, diagonalProjectionZero, norm_diagonalOperator_two] at hn

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
