/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Finite-dimensional bounded operator products

A finite-dimensional actual bounded product forces finiteness both of its
nonzero Hilbert-space index and of each Hilbert space. Coordinate-supported
identities prove index finiteness; coordinate evaluation and rank-one
operators prove fiber finiteness. Neither conclusion is a model premise.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

open scoped Classical
universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)] [∀ i, Nontrivial (H i)]

theorem coordinateEvaluation_surjective (i : ι) :
    Function.Surjective (coordinateEvaluation (H := H) i) := by
  classical
  intro T
  exact ⟨lp.single ∞ i T, by
    change (lp.single ∞ i T : OperatorBoundedProduct H) i = T
    simp [lp.coeFn_single]⟩

/-- Supported identities are linearly independent in the literal `lp` carrier. -/
theorem linearIndependent_single_identity :
    LinearIndependent ℂ (fun i : ι => lp.single ∞ i (1 : H i →L[ℂ] H i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have he := congrArg (fun X : OperatorBoundedProduct H => X i) hc
  have hci : c i • (1 : H i →L[ℂ] H i) = 0 := by
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single] at he
    simp only [Finset.sum_apply, Pi.smul_apply] at he
    rw [Finset.sum_eq_single_of_mem i hi] at he
    · simpa only [Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] using he
    · intro j _ hji
      simp only [Pi.single_eq_of_ne (Ne.symm hji), smul_zero]
  exact (smul_eq_zero.mp hci).resolve_right one_ne_zero

theorem finite_index_of_finiteDimensional
    [FiniteDimensional ℂ (OperatorBoundedProduct H)] : Finite ι :=
  (linearIndependent_single_identity (H := H)).finite

theorem finiteDimensional_operator_of_finiteDimensional
    [FiniteDimensional ℂ (OperatorBoundedProduct H)] (i : ι) :
    FiniteDimensional ℂ (H i →L[ℂ] H i) :=
  FiniteDimensional.of_surjective
    ({ toFun := coordinateEvaluation (H := H) i
       map_add' := map_add (coordinateEvaluation i)
       map_smul' := map_smul (coordinateEvaluation i) } :
      OperatorBoundedProduct H →ₗ[ℂ] (H i →L[ℂ] H i))
    (coordinateEvaluation_surjective i)

theorem finiteDimensional_hilbert_of_finiteDimensional
    [FiniteDimensional ℂ (OperatorBoundedProduct H)] (i : ι) :
    FiniteDimensional ℂ (H i) := by
  letI := finiteDimensional_operator_of_finiteDimensional (H := H) i
  obtain ⟨x, hx⟩ := exists_ne (0 : H i)
  let L : (H i →L[ℂ] H i) →ₗ[ℂ] H i :=
    { toFun := fun T => T x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_surjective L
  intro y
  refine ⟨InnerProductSpace.rankOne ℂ ((inner ℂ x x)⁻¹ • y) x, ?_⟩
  change (inner ℂ x x) • ((inner ℂ x x)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ (inner_self_ne_zero.mpr hx), one_smul]

variable [Fintype ι]

/-- In finite index, bounded families are literally all operator families. -/
def finitePiStarAlgEquiv : OperatorBoundedProduct H ≃⋆ₐ[ℂ]
    (∀ i : ι, H i →L[ℂ] H i) where
  toFun := fun X => fun i => X i
  invFun := fun X => ⟨X, memℓp_infty ⟨‖X‖, by
    rintro _ ⟨i, rfl⟩
    exact norm_le_pi_norm X i⟩⟩
  left_inv := fun X => lp.ext rfl
  right_inv := fun X => rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_star' := fun _ => rfl

@[simp] theorem finitePiStarAlgEquiv_apply
    (X : OperatorBoundedProduct H) (i : ι) :
    finitePiStarAlgEquiv X i = X i := rfl

@[simp] theorem finitePiStarAlgEquiv_symm_apply
    (X : ∀ i : ι, H i →L[ℂ] H i) (i : ι) :
    (finitePiStarAlgEquiv (H := H)).symm X i = X i := rfl

@[simp] theorem norm_finitePiStarAlgEquiv (X : OperatorBoundedProduct H) :
    ‖finitePiStarAlgEquiv X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map finitePiStarAlgEquiv X

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
