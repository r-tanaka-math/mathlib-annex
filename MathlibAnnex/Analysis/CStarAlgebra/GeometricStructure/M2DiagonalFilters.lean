/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2ExplicitTransposition

/-!
# Exact diagonal descriptions of the two coordinate filters

Saturation of one diagonal coefficient annihilates the off-diagonal entry in
its column. Applying the same argument to the actual adjoint annihilates the
other off-diagonal entry. These descriptions concern the actual full
operator-norm algebra.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def diagonalEntries (a : Algebra 2) (i : Fin 2) : ℂ := a (standardVector i) i

@[simp]
theorem diagonalOperator_standardVector (d : Fin 2 → ℂ) (i : Fin 2) :
    diagonalOperator d (standardVector i) = d i • standardVector i := by
  ext j
  by_cases hji : j = i <;> simp [diagonalOperator_apply, hji]

@[simp]
theorem diagonalEntries_diagonalOperator (d : Fin 2 → ℂ) :
    diagonalEntries (diagonalOperator d) = d := by
  funext i
  simp [diagonalEntries]

@[simp]
theorem norm_diagonalOperator_standardVector (d : Fin 2 → ℂ) (i : Fin 2) :
    ‖diagonalOperator d (standardVector i)‖ = ‖d i‖ := by
  simp [norm_smul]

theorem norm_diagonalOperator_two (d : Fin 2 → ℂ) :
    ‖diagonalOperator d‖ = max ‖d 0‖ ‖d 1‖ := by
  rw [norm_diagonalOperator]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (d 0)) (le_max_left _ _))).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm d 0) (norm_le_pi_norm d 1)

theorem mem_diagonalAxisFilter_iff_norm_entry (i : Fin 2) (a : Algebra 2) :
    a ∈ (coordinateEquiv 2 (standardRay i, standardRay i) : Set (Algebra 2)) ↔
      ‖a (standardVector i) i‖ = ‖a‖ := by
  change a ∈ (coefficientFilter 2
    (Projectivization.mk ℂ (standardVector i) (standardVector_ne_zero i),
      Projectivization.mk ℂ (standardVector i) (standardVector_ne_zero i)) :
      Set (Algebra 2)) ↔ _
  rw [coefficientFilter_mk_of_norm_eq_one 2 _ _
    (norm_standardVector i) (norm_standardVector i)]
  change ‖inner ℂ (standardVector i) (a (standardVector i))‖ = ‖a‖ ↔ _
  rw [inner_standardVector]

theorem off_coordinate_zero_of_norm_axis (a : Algebra 2) (i j : Fin 2)
    (hij : i ≠ j) (h : ‖a (standardVector i) i‖ = ‖a‖) :
    a (standardVector i) j = 0 := by
  have hn : ‖a (standardVector i)‖ ≤ ‖a‖ := by
    simpa only [norm_standardVector, mul_one] using a.le_opNorm (standardVector i)
  have hs := (a (standardVector i)).norm_sq_eq
  rw [Fin.sum_univ_two] at hs
  have hsle : ‖a (standardVector i)‖ ^ 2 ≤ ‖a‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [← h] at hsle
  apply norm_eq_zero.mp
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · nlinarith! [norm_nonneg (a (standardVector 0) 1)]
  · nlinarith! [norm_nonneg (a (standardVector 1) 0)]
  · exact False.elim (hij rfl)

theorem off_row_zero_of_norm_axis (a : Algebra 2) (i j : Fin 2)
    (hij : i ≠ j) (h : ‖a (standardVector i) i‖ = ‖a‖) :
    a (standardVector j) i = 0 := by
  have hstar : ‖a.adjoint (standardVector i) i‖ = ‖a.adjoint‖ := by
    calc
      ‖a.adjoint (standardVector i) i‖ =
          ‖inner ℂ (standardVector i) (a.adjoint (standardVector i))‖ := by
            rw [inner_standardVector]
      _ = ‖inner ℂ (a (standardVector i)) (standardVector i)‖ := by
        rw [a.adjoint_inner_right]
      _ = ‖inner ℂ (standardVector i) (a (standardVector i))‖ := norm_inner_symm _ _
      _ = ‖a‖ := by rw [inner_standardVector, h]
      _ = ‖a.adjoint‖ := (LinearIsometryEquiv.norm_map _ _).symm
  have hcol := off_coordinate_zero_of_norm_axis a.adjoint i j hij hstar
  have hi : inner ℂ (a (standardVector j)) (standardVector i) = 0 := by
    rw [← a.adjoint_inner_right, inner_standardVector]
    exact hcol
  have hj := inner_eq_zero_symm.mp hi
  simpa only [inner_standardVector] using hj

theorem eq_diagonalOperator_of_offDiagonal_zero (a : Algebra 2)
    (h01 : a (standardVector 1) 0 = 0) (h10 : a (standardVector 0) 1 = 0) :
    a = diagonalOperator (diagonalEntries a) := by
  ext x i
  have hx : x = x 0 • standardVector 0 + x 1 • standardVector 1 := by
    ext j
    fin_cases j <;> simp
  rw [diagonalOperator_apply]
  rw [hx, map_add, map_smul, map_smul]
  fin_cases i <;> simp [diagonalEntries, h01, h10, mul_comm]

theorem eq_diagonalOperator_of_norm_axis (a : Algebra 2) (i : Fin 2)
    (h : ‖a (standardVector i) i‖ = ‖a‖) :
    a = diagonalOperator (diagonalEntries a) := by
  apply eq_diagonalOperator_of_offDiagonal_zero
  · fin_cases i
    · exact off_row_zero_of_norm_axis a 0 1 (by decide) h
    · exact off_coordinate_zero_of_norm_axis a 1 0 (by decide) h
  · fin_cases i
    · exact off_coordinate_zero_of_norm_axis a 0 1 (by decide) h
    · exact off_row_zero_of_norm_axis a 1 0 (by decide) h

theorem mem_diagonalAxisFilter_iff (i : Fin 2) (a : Algebra 2) :
    a ∈ (coordinateEquiv 2 (standardRay i, standardRay i) : Set (Algebra 2)) ↔
      ∃ d : Fin 2 → ℂ, a = diagonalOperator d ∧ ∀ j, ‖d j‖ ≤ ‖d i‖ := by
  rw [mem_diagonalAxisFilter_iff_norm_entry]
  constructor
  · intro h
    refine ⟨diagonalEntries a, eq_diagonalOperator_of_norm_axis a i h, ?_⟩
    intro j
    have hj := norm_inner_le_norm (𝕜 := ℂ) (standardVector j) (a (standardVector j))
    have hop := a.le_opNorm (standardVector j)
    simp only [norm_standardVector, one_mul, mul_one, inner_standardVector] at hj hop
    exact (hj.trans hop).trans_eq h.symm
  · rintro ⟨d, rfl, hd⟩
    rw [diagonalOperator_apply]
    simp only [standardVector_apply, ite_true, mul_one]
    rw [norm_diagonalOperator]
    apply le_antisymm (norm_le_pi_norm d i)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (d i))).mpr hd

theorem mem_axisFilterZero_iff_diagonal (a : Algebra 2) :
    a ∈ (axisFilterZero : Set (Algebra 2)) ↔
      ∃ d : Fin 2 → ℂ, a = diagonalOperator d ∧ ‖d 1‖ ≤ ‖d 0‖ := by
  rw [show axisFilterZero = coordinateEquiv 2 (standardRay 0, standardRay 0) from rfl,
    mem_diagonalAxisFilter_iff]
  constructor
  · rintro ⟨d, ha, hd⟩
    exact ⟨d, ha, hd 1⟩
  · rintro ⟨d, ha, hd⟩
    refine ⟨d, ha, ?_⟩
    intro j
    fin_cases j
    · exact le_rfl
    · exact hd

theorem mem_axisFilterOne_iff_diagonal (a : Algebra 2) :
    a ∈ (axisFilterOne : Set (Algebra 2)) ↔
      ∃ d : Fin 2 → ℂ, a = diagonalOperator d ∧ ‖d 0‖ ≤ ‖d 1‖ := by
  rw [show axisFilterOne = coordinateEquiv 2 (standardRay 1, standardRay 1) from rfl,
    mem_diagonalAxisFilter_iff]
  constructor
  · rintro ⟨d, ha, hd⟩
    exact ⟨d, ha, hd 0⟩
  · rintro ⟨d, ha, hd⟩
    refine ⟨d, ha, ?_⟩
    intro j
    fin_cases j
    · exact hd
    · exact le_rfl

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
