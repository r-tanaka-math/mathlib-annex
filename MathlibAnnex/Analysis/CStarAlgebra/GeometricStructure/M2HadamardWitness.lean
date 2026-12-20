/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2WeightedIndependence

/-!
# The explicit Hadamard common normer

The matrix is sent to the actual Euclidean operator algebra before its norm
is considered. The parallelogram identity proves that its normalized action
is unitary, and the two specified original filters both contain this same
nonzero operator.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def hadamardScale : ℝ := (Real.sqrt 2)⁻¹

theorem hadamardScale_pos : 0 < hadamardScale := by
  exact inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))

theorem hadamardScale_sq : hadamardScale ^ 2 = 1 / 2 := by
  rw [hadamardScale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem norm_hadamardScale : ‖(hadamardScale : ℂ)‖ = hadamardScale := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hadamardScale_pos]

def hadamardOperator : Algebra 2 :=
  (hadamardScale : ℂ) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(1 : ℂ), 1; 1, -1]

theorem hadamardOperator_apply_zero (x : Hilbert 2) :
    hadamardOperator x 0 = (hadamardScale : ℂ) * (x 0 + x 1) := by
  simp [hadamardOperator, ContinuousLinearMap.smul_apply,
    toEuclideanCLM_apply_coordinates, mul_add, Fin.sum_univ_two]

theorem hadamardOperator_apply_one (x : Hilbert 2) :
    hadamardOperator x 1 = (hadamardScale : ℂ) * (x 0 - x 1) := by
  simp [hadamardOperator, ContinuousLinearMap.smul_apply,
    toEuclideanCLM_apply_coordinates, mul_add, Fin.sum_univ_two, sub_eq_add_neg]

theorem hadamardOperator_norm_map (x : Hilbert 2) : ‖hadamardOperator x‖ = ‖x‖ := by
  have hsquare : ‖hadamardOperator x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [(hadamardOperator x).norm_sq_eq, x.norm_sq_eq]
    simp only [Fin.sum_univ_two, hadamardOperator_apply_zero, hadamardOperator_apply_one,
      norm_mul, norm_hadamardScale, mul_pow, hadamardScale_sq]
    nlinarith [parallelogram_law_with_norm ℂ (x 0) (x 1)]
  nlinarith [norm_nonneg (hadamardOperator x), norm_nonneg x]

def hadamardUnitary : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2 :=
  ({ hadamardOperator.toLinearMap with
      norm_map' := hadamardOperator_norm_map } : Hilbert 2 →ₗᵢ[ℂ] Hilbert 2).toLinearIsometryEquiv rfl

theorem hadamardUnitary_toContinuousLinearMap :
    hadamardUnitary.toContinuousLinearMap = hadamardOperator := by
  ext x
  rfl

theorem norm_hadamardOperator : ‖hadamardOperator‖ = 1 := by
  rw [← hadamardUnitary_toContinuousLinearMap]
  exact hadamardUnitary.norm_toContinuousLinearMap

theorem hadamardOperator_ne_zero : hadamardOperator ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_hadamardOperator]; exact one_ne_zero)

theorem hadamardOperator_standardVector_zero :
    hadamardOperator (standardVector 0) = (hadamardScale : ℂ) • sumVector := by
  ext i
  fin_cases i <;>
    simp [hadamardOperator_apply_zero, hadamardOperator_apply_one, sumVector]

theorem hadamardOperator_standardVector_one :
    hadamardOperator (standardVector 1) = (hadamardScale : ℂ) • differenceVector := by
  ext i
  fin_cases i <;>
    simp [hadamardOperator_apply_zero, hadamardOperator_apply_one, differenceVector]

theorem hadamardPointPlus_mem_unitaryGraph : hadamardPointPlus ∈ unitaryGraph hadamardUnitary := by
  change Projectivization.map hadamardUnitary.toLinearEquiv.toLinearMap
    hadamardUnitary.injective (standardRay 0) = sumRay
  rw [standardRay, Projectivization.map_mk, sumRay]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(hadamardScale : ℂ), ?_⟩
  change (hadamardScale : ℂ) • sumVector = hadamardOperator (standardVector 0)
  exact hadamardOperator_standardVector_zero.symm

theorem hadamardPointMinus_mem_unitaryGraph :
    hadamardPointMinus ∈ unitaryGraph hadamardUnitary := by
  change Projectivization.map hadamardUnitary.toLinearEquiv.toLinearMap
    hadamardUnitary.injective (standardRay 1) = differenceRay
  rw [standardRay, Projectivization.map_mk, differenceRay]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(hadamardScale : ℂ), ?_⟩
  change (hadamardScale : ℂ) • differenceVector = hadamardOperator (standardVector 1)
  exact hadamardOperator_standardVector_one.symm

theorem hadamardOperator_mem_original_pair :
    hadamardOperator ∈ (hadamardFilterPlus : Set (Algebra 2)) ∧
    hadamardOperator ∈ (hadamardFilterMinus : Set (Algebra 2)) := by
  change hadamardPointPlus ∈ normingProfile 2 hadamardOperator ∧
    hadamardPointMinus ∈ normingProfile 2 hadamardOperator
  rw [← hadamardUnitary_toContinuousLinearMap, normingProfile_unitary]
  exact ⟨hadamardPointPlus_mem_unitaryGraph, hadamardPointMinus_mem_unitaryGraph⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
