/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteParityCriterion
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MixedAdjointCounterexample

/-!
# Arbitrary two-block obstructions and their dimension bound

The bad actual closure automorphism can be placed in any two noncommutative
blocks, while every other block is left direct. The dimension estimate uses
the genuine complex dimension of the full operator algebra. Matrices enter
only through an algebraic linear equivalence for the dimension calculation;
no matrix norm instance is selected.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

universe i

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

@[simp] theorem finrank_Algebra (n : ℕ) : Module.finrank ℂ (Algebra n) = n ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.finrank_eq
  simpa [Module.finrank_matrix, pow_two] using h.symm

theorem finrank_ProductAlgebra {ι : Type i} [Fintype ι] (n : ι → ℕ) :
    Module.finrank ℂ (ProductAlgebra n) = ∑ a, (n a) ^ 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_Algebra]

/-- Two noncommutative blocks already contribute at least eight complex
dimensions, irrespective of every other block. -/
theorem eight_le_finrank_of_two_noncommutative_blocks
    {ι : Type i} [Fintype ι] (n : ι → ℕ) (a b : ι)
    (hab : a ≠ b) (ha : 2 ≤ n a) (hb : 2 ≤ n b) :
    8 ≤ Module.finrank ℂ (ProductAlgebra n) := by
  classical
  rw [finrank_ProductAlgebra]
  have ha4 : 4 ≤ (n a) ^ 2 := by nlinarith
  have hb4 : 4 ≤ (n b) ^ 2 := by nlinarith
  have hmem : b ∈ (Finset.univ : Finset ι).erase a := by simp [hab.symm]
  have hle : (n b) ^ 2 ≤ ∑ c ∈ (Finset.univ : Finset ι).erase a, (n c) ^ 2 :=
    Finset.single_le_sum (f := fun c => (n c) ^ 2) (fun c _ => Nat.zero_le _) hmem
  have hsum := Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun c => (n c) ^ 2) (by simp : a ∈ (Finset.univ : Finset ι))
  omega

@[simp] theorem finrank_two_M2 : Module.finrank ℂ (Fin 2 → Algebra 2) = 8 := by
  rw [finrank_ProductAlgebra (fun _ : Fin 2 => 2)]
  norm_num [Fin.sum_univ_two]

variable {ι : Type i} [Fintype ι] [Nonempty ι]
  (n : ι → ℕ) [∀ a, NeZero (n a)]

/-- Adjoint in the selected block, identity in every other block. -/
def oneBlockAdjointData (a : ι) (k : ι) :
    LocalOperatorImplementation (Hilbert (n k)) (Hilbert (n k)) := by
  classical
  exact .linear (LinearIsometryEquiv.refl ℂ (Hilbert (n k)))
    (LinearIsometryEquiv.refl ℂ (Hilbert (n k))) (decide (k = a))

/-- Existence of an actual bad simultaneous-closure automorphism on every
finite product with two noncommutative blocks. -/
theorem exists_closure_automorphism_not_exists_forward_birkhoffJames_kernel_lifting_of_two_noncommutative_blocks
    (a b : ι) (hab : a ≠ b) (ha : 2 ≤ n a) (hb : 2 ≤ n b) :
    ∃ h : MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n) ≃
        MaximalBirkhoffJamesFilter ℂ (ProductAlgebra n),
      PreservesClosures h ∧
      (∃ S : ProductAlgebra n ≃ₗᵢ[ℝ] ProductAlgebra n,
        IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) ∧
      ¬ ∃ T : ProductAlgebra n ≃ ProductAlgebra n,
        IsKernelLifting h T ∧
        (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
          BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  let d := oneBlockAdjointData n a
  refine ⟨productFilterAction n n (Equiv.refl _) d,
    productFilterAction_preservesClosures n n (Equiv.refl _) d,
    ⟨assembleReal n n (Equiv.refl _) d,
      assembleReal_isKernelLifting n n (Equiv.refl _) d,
      assembleReal_isFilterLifting n n (Equiv.refl _) d⟩, ?_⟩
  rintro ⟨T, hT, hBJ⟩
  apply mixed_parities_exclude_forward_kernel_lifting n n (Equiv.refl _) d
    a b ha hb _ _ T hT hBJ
  · simp [d, oneBlockAdjointData, LocalOperatorImplementation.parity,
      LocalOperatorImplementation.typeBit, LocalOperatorImplementation.swapBit]
  · simp [d, oneBlockAdjointData, hab.symm, LocalOperatorImplementation.parity,
      LocalOperatorImplementation.typeBit, LocalOperatorImplementation.swapBit]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
