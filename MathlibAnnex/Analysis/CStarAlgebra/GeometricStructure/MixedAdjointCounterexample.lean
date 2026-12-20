/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteProductLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PartialAdjointObstruction

/-!
# An actual simultaneous-closure automorphism with no complex BJ lifting

The carrier `(Fin 2 → Algebra n)` is the genuine maximum-norm product of two
full operator C⋆-algebras. `finTwoOperatorEquiv` identifies it isometrically
with the ordinary binary product, and `matrixBridge` identifies each block
with Mathlib's operator-norm `CStarMatrix`. At `n = 2` this is the stated
`M₂(ℂ) ⊕∞ M₂(ℂ)` counterexample.

The obstruction excludes every bijective kernel lift preserving complex BJ
forward. The displayed real-linear isometry remains a positive, separately
proved filter and kernel lift of the very same actual maximal-filter map.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

/-- The literal binary-product bridge, with the actual maximum operator norm. -/
def finTwoOperatorEquiv (n : ℕ) :
    (Fin 2 → Algebra n) ≃ₗᵢ[ℂ] (Algebra n × Algebra n) where
  toFun x := (x 0, x 1)
  invFun y := ![y.1, y.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := by rfl
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    rw [Prod.norm_def]
    apply le_antisymm
    · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _

@[simp] theorem finTwoOperatorEquiv_apply (n : ℕ) (x : Fin 2 → Algebra n) :
    finTwoOperatorEquiv n x = (x 0, x 1) := rfl

@[simp] theorem finTwoOperatorEquiv_symm_apply (n : ℕ) (x : Algebra n × Algebra n) :
    (finTwoOperatorEquiv n).symm x = ![x.1, x.2] := rfl

/-- First block swapped, second block direct, with identity unitary factors. -/
def mixedAdjointData (n : ℕ) (i : Fin 2) :
    LocalOperatorImplementation (Hilbert n) (Hilbert n) :=
  .linear (LinearIsometryEquiv.refl ℂ (Hilbert n))
    (LinearIsometryEquiv.refl ℂ (Hilbert n)) (decide (i = 0))

/-- The actual all-maximal-filter equivalence. -/
def mixedAdjointFilterAction (n : ℕ) [NeZero n] :
    MaximalBirkhoffJamesFilter ℂ (Fin 2 → Algebra n) ≃
      MaximalBirkhoffJamesFilter ℂ (Fin 2 → Algebra n) :=
  productFilterAction (fun _ : Fin 2 => n) (fun _ : Fin 2 => n)
    (Equiv.refl _) (mixedAdjointData n)

/-- Its real-linear lift on the original maximum-norm algebra. -/
def mixedAdjointRealIsometry (n : ℕ) :
    (Fin 2 → Algebra n) ≃ₗᵢ[ℝ] (Fin 2 → Algebra n) :=
  assembleReal (fun _ : Fin 2 => n) (fun _ : Fin 2 => n)
    (Equiv.refl _) (mixedAdjointData n)

@[simp] theorem mixedAdjointRealIsometry_apply_zero (n : ℕ) (x : Fin 2 → Algebra n) :
    mixedAdjointRealIsometry n x 0 = (x 0).adjoint := by
  refine (assembleReal_apply (fun _ : Fin 2 => n) (fun _ : Fin 2 => n)
    (Equiv.refl _) (mixedAdjointData n) x 0).trans ?_
  ext y : 1
  simp [mixedAdjointData, LocalOperatorImplementation.realIsometry_linear_apply]
  rfl

@[simp] theorem mixedAdjointRealIsometry_apply_one (n : ℕ) (x : Fin 2 → Algebra n) :
    mixedAdjointRealIsometry n x 1 = x 1 := by
  refine (assembleReal_apply (fun _ : Fin 2 => n) (fun _ : Fin 2 => n)
    (Equiv.refl _) (mixedAdjointData n) x 1).trans ?_
  ext y : 1
  simp [mixedAdjointData, LocalOperatorImplementation.realIsometry_linear_apply]
  rfl

/-- The operator formula is exactly `(a,b) ↦ (a†,b)` through the binary bridge. -/
theorem mixedAdjointRealIsometry_binary_formula (n : ℕ) (x : Fin 2 → Algebra n) :
    finTwoOperatorEquiv n (mixedAdjointRealIsometry n x) =
      partialAdjoint n n (finTwoOperatorEquiv n x) := by
  apply Prod.ext
  · exact mixedAdjointRealIsometry_apply_zero n x
  · exact mixedAdjointRealIsometry_apply_one n x

/-- The inverse is the same partial-adjoint operator map. -/
theorem mixedAdjointRealIsometry_involutive (n : ℕ) :
    Function.Involutive (mixedAdjointRealIsometry n) := by
  intro x
  funext i
  fin_cases i
  · change mixedAdjointRealIsometry n (mixedAdjointRealIsometry n x) 0 = x 0
    simp only [mixedAdjointRealIsometry_apply_zero, ContinuousLinearMap.adjoint_adjoint]
  · change mixedAdjointRealIsometry n (mixedAdjointRealIsometry n x) 1 = x 1
    simp only [mixedAdjointRealIsometry_apply_one]

theorem mixedAdjoint_isKernelLifting (n : ℕ) [NeZero n] :
    IsKernelLifting (mixedAdjointFilterAction n) (mixedAdjointRealIsometry n).toEquiv :=
  assembleReal_isKernelLifting _ _ _ _

theorem mixedAdjoint_isFilterLifting (n : ℕ) [NeZero n] :
    IsFilterLifting (mixedAdjointFilterAction n) (mixedAdjointRealIsometry n).toEquiv :=
  assembleReal_isFilterLifting _ _ _ _

/-- The same actual all-maximal-filter map is its own inverse. This follows
from the literal filter images and does not replace it by a new map. -/
theorem mixedAdjointFilterAction_involutive (n : ℕ) [NeZero n] :
    Function.Involutive (mixedAdjointFilterAction n) := by
  intro U
  apply Subtype.ext
  change (mixedAdjointFilterAction n (mixedAdjointFilterAction n U) : Set (Fin 2 → Algebra n)) =
    (U : Set (Fin 2 → Algebra n))
  calc
    (mixedAdjointFilterAction n (mixedAdjointFilterAction n U) : Set (Fin 2 → Algebra n)) =
        mixedAdjointRealIsometry n '' (mixedAdjointFilterAction n U : Set (Fin 2 → Algebra n)) :=
      (mixedAdjoint_isFilterLifting n (mixedAdjointFilterAction n U)).symm
    _ = mixedAdjointRealIsometry n '' (mixedAdjointRealIsometry n '' (U : Set (Fin 2 → Algebra n))) := by
      have h : mixedAdjointRealIsometry n '' (U : Set (Fin 2 → Algebra n)) =
          (mixedAdjointFilterAction n U : Set (Fin 2 → Algebra n)) :=
        mixedAdjoint_isFilterLifting n U
      rw [h]
    _ = (U : Set (Fin 2 → Algebra n)) := by
      rw [Set.image_image]
      change (mixedAdjointRealIsometry n ∘ mixedAdjointRealIsometry n) ''
        (U : Set (Fin 2 → Algebra n)) = _
      rw [(mixedAdjointRealIsometry_involutive n).comp_self, Set.image_id]

/-- Simultaneous raw closure preservation on every actual subset. -/
theorem mixedAdjoint_preservesClosures (n : ℕ) [NeZero n] :
    PreservesClosures (mixedAdjointFilterAction n) :=
  productFilterAction_preservesClosures _ _ _ _

/-- Arbitrary kernel lifts of the prescribed actual filter map inherit the
mixed coefficient-zero action after the binary-product identification. -/
theorem mixedAdjoint_kernelLifting_zeroProfile (n : ℕ) [NeZero n]
    (T : (Fin 2 → Algebra n) ≃ (Fin 2 → Algebra n))
    (hT : IsKernelLifting (mixedAdjointFilterAction n) T) :
    HasPartialAdjointZeroProfile n n
      (fun z => finTwoOperatorEquiv n (T ((finTwoOperatorEquiv n).symm z))) := by
  intro z
  constructor
  · intro ξ η
    have h := coefficientZeroAction_of_isKernelLifting
      (fun _ : Fin 2 => n) (fun _ : Fin 2 => n) (Equiv.refl _) (mixedAdjointData n)
      T hT ((finTwoOperatorEquiv n).symm z) 0 ξ η
    simpa [mixedAdjointData, LocalOperatorImplementation.swapBit,
      LocalOperatorImplementation.inputVector, LocalOperatorImplementation.outputVector,
      finTwoOperatorEquiv_apply, finTwoOperatorEquiv_symm_apply] using! h
  · intro ξ η
    have h := coefficientZeroAction_of_isKernelLifting
      (fun _ : Fin 2 => n) (fun _ : Fin 2 => n) (Equiv.refl _) (mixedAdjointData n)
      T hT ((finTwoOperatorEquiv n).symm z) 1 ξ η
    simpa [mixedAdjointData, LocalOperatorImplementation.swapBit,
      LocalOperatorImplementation.inputVector, LocalOperatorImplementation.outputVector,
      finTwoOperatorEquiv_apply, finTwoOperatorEquiv_symm_apply] using! h

/-- Forward complex BJ preservation is already impossible for every
set-theoretic bijective kernel lift; scalars may vary arbitrarily by point. -/
theorem mixedAdjoint_not_preserves_birkhoffJamesOrthogonal_of_isKernelLifting (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (T : (Fin 2 → Algebra n) ≃ (Fin 2 → Algebra n))
    (hT : IsKernelLifting (mixedAdjointFilterAction n) T) :
    ¬ (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
      BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  intro hBJ
  let E := finTwoOperatorEquiv n
  apply not_preserves_birkhoffJamesOrthogonal_of_partialAdjointZeroProfile n n hn hn
    (fun z => E (T (E.symm z))) (mixedAdjoint_kernelLifting_zeroProfile n T hT)
  intro x y hxy
  apply (E.birkhoffJamesOrthogonal_map_iff _ _).2
  apply hBJ
  exact (E.symm.birkhoffJamesOrthogonal_map_iff x y).2 hxy

/-- Concrete M₂ ⊕∞ M₂ endpoint, on actual full-operator C⋆-algebras. -/
theorem mixedAdjoint_M2_counterexample :
    ∃ h : MaximalBirkhoffJamesFilter ℂ (Fin 2 → Algebra 2) ≃
        MaximalBirkhoffJamesFilter ℂ (Fin 2 → Algebra 2),
      PreservesClosures h ∧
      (∃ S : (Fin 2 → Algebra 2) ≃ₗᵢ[ℝ] (Fin 2 → Algebra 2),
        IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) ∧
      ¬ ∃ T : (Fin 2 → Algebra 2) ≃ (Fin 2 → Algebra 2),
        IsKernelLifting h T ∧
        (∀ x y, BirkhoffJamesOrthogonal ℂ x y →
          BirkhoffJamesOrthogonal ℂ (T x) (T y)) := by
  refine ⟨mixedAdjointFilterAction 2, mixedAdjoint_preservesClosures 2,
    ⟨mixedAdjointRealIsometry 2, mixedAdjoint_isKernelLifting 2,
      mixedAdjoint_isFilterLifting 2⟩, ?_⟩
  rintro ⟨T, hT, hBJ⟩
  exact mixedAdjoint_not_preserves_birkhoffJamesOrthogonal_of_isKernelLifting 2 (by omega) T hT hBJ

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
