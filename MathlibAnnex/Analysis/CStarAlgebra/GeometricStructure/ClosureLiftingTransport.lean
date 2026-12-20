/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.StarAlgEquivTransport
import MathlibAnnex.Analysis.Normed.GeometricStructure.SemilinearOrthogonality

/-!
# Transporting a prescribed filter equivalence along the same algebra models

The model equivalences used on maximal filters are literal-image maps.  All
lifting transports below retain those same models and their actual inverses.
These are generic nonunital-compatible transports, not decomposition hypotheses
in the finite-dimensional endpoint theorem.
-/

set_option autoImplicit false
noncomputable section
open Set

universe u v w z

namespace MathlibAnnex.Analysis.CStarAlgebra

open NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

/-- Uniqueness of the C*-norm turns the same star equivalence into a complex
linear isometry. -/
def starAlgEquivComplexIsometry (e : A ≃⋆ₐ[ℂ] B) : A ≃ₗᵢ[ℂ] B where
  toLinearEquiv :=
    { toEquiv := e.toEquiv
      map_add' := map_add e
      map_smul' := map_smul e }
  norm_map' := StarAlgEquiv.norm_map e

/-- The same function, regarded over the real scalars. -/
def starAlgEquivRealIsometry (e : A ≃⋆ₐ[ℂ] B) : A ≃ₗᵢ[ℝ] B where
  toLinearEquiv := (starAlgEquivComplexIsometry e).toLinearEquiv.restrictScalars ℝ
  norm_map' := StarAlgEquiv.norm_map e

@[simp] theorem starAlgEquivComplexIsometry_apply (e : A ≃⋆ₐ[ℂ] B) (a : A) :
    starAlgEquivComplexIsometry e a = e a := rfl

@[simp] theorem starAlgEquivRealIsometry_apply (e : A ≃⋆ₐ[ℂ] B) (a : A) :
    starAlgEquivRealIsometry e a = e a := rfl

theorem isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsBirkhoffJamesLifting (maximalFilterEquivOfStarAlgEquiv e) e.toEquiv :=
  isBirkhoffJamesLifting_equivOfBirkhoffJames e.toEquiv
    (birkhoffJamesOrthogonal_starAlgEquiv_iff e)

theorem isFilterLifting_maximalFilterEquivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsFilterLifting (maximalFilterEquivOfStarAlgEquiv e) e.toEquiv :=
  isFilterLifting_equivOfBirkhoffJames e.toEquiv
    (birkhoffJamesOrthogonal_starAlgEquiv_iff e)

variable (eA : A ≃⋆ₐ[ℂ] C) (eB : B ≃⋆ₐ[ℂ] D)
  (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)

/-- Conjugation of the specified maximal-filter equivalence into the specified
two algebra models. -/
def maximalFilterEquivConjugate :
    MaximalBirkhoffJamesFilter ℂ C ≃ MaximalBirkhoffJamesFilter ℂ D :=
  (maximalFilterEquivOfStarAlgEquiv eA).symm.trans
    (h.trans (maximalFilterEquivOfStarAlgEquiv eB))

@[simp] theorem maximalFilterEquivConjugate_apply
    (U : MaximalBirkhoffJamesFilter ℂ C) :
    maximalFilterEquivConjugate eA eB h U =
      maximalFilterEquivOfStarAlgEquiv eB
        (h ((maximalFilterEquivOfStarAlgEquiv eA).symm U)) := rfl

theorem maximalFilterEquivConjugate_cancel :
    ((maximalFilterEquivOfStarAlgEquiv eA).trans
      (maximalFilterEquivConjugate eA eB h)).trans
        (maximalFilterEquivOfStarAlgEquiv eB).symm = h := by
  apply Equiv.ext
  intro U
  simp only [Equiv.trans_apply, maximalFilterEquivConjugate_apply,
    Equiv.symm_apply_apply]

theorem preservesClosures_maximalFilterEquivConjugate (hh : PreservesClosures h) :
    PreservesClosures (maximalFilterEquivConjugate eA eB h) :=
  (preservesClosures_maximalFilterEquivOfStarAlgEquiv eA).symm.trans
    (hh.trans (preservesClosures_maximalFilterEquivOfStarAlgEquiv eB))

theorem preservesClosures_of_maximalFilterEquivConjugate
    (hh : PreservesClosures (maximalFilterEquivConjugate eA eB h)) :
    PreservesClosures h := by
  have ht := ((preservesClosures_maximalFilterEquivOfStarAlgEquiv eA).trans hh).trans
    (preservesClosures_maximalFilterEquivOfStarAlgEquiv eB).symm
  rwa [maximalFilterEquivConjugate_cancel] at ht

theorem isClosureEquiv_join_maximalFilterEquivConjugate
    (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h) :
    ClosureOperator.IsClosureEquiv (joinClosure ℂ C) (joinClosure ℂ D)
      (maximalFilterEquivConjugate eA eB h) :=
  (preservesClosures_maximalFilterEquivOfStarAlgEquiv eA).1.symm.trans
    (hj.trans (preservesClosures_maximalFilterEquivOfStarAlgEquiv eB).1)

theorem isKernelLifting_maximalFilterEquivConjugate
    (T : A ≃ B) (hT : IsKernelLifting h T) :
    IsKernelLifting (maximalFilterEquivConjugate eA eB h)
      (eA.toEquiv.symm.trans (T.trans eB.toEquiv)) :=
  (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eA).1.symm.trans
    (hT.trans (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eB).1)

theorem isKernelLifting_of_maximalFilterEquivConjugate
    (T : C ≃ D) (hT : IsKernelLifting (maximalFilterEquivConjugate eA eB h) T) :
    IsKernelLifting h ((eA.toEquiv.trans T).trans eB.toEquiv.symm) := by
  have ht := ((isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eA).1.trans hT).trans
    (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eB).1.symm
  rwa [maximalFilterEquivConjugate_cancel] at ht

theorem isFilterLifting_of_maximalFilterEquivConjugate
    (T : C ≃ D) (hT : IsFilterLifting (maximalFilterEquivConjugate eA eB h) T) :
    IsFilterLifting h ((eA.toEquiv.trans T).trans eB.toEquiv.symm) := by
  have ht := ((isFilterLifting_maximalFilterEquivOfStarAlgEquiv eA).trans hT).trans
    (isFilterLifting_maximalFilterEquivOfStarAlgEquiv eB).symm
  rwa [maximalFilterEquivConjugate_cancel] at ht

/-- BJ existence transports in both directions through the same models. -/
theorem exists_birkhoffJamesLifting_iff_maximalFilterEquivConjugate :
    (∃ T : A ≃ B, IsBirkhoffJamesLifting h T) ↔
      ∃ T : C ≃ D, IsBirkhoffJamesLifting (maximalFilterEquivConjugate eA eB h) T := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨eA.toEquiv.symm.trans (T.trans eB.toEquiv),
      (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eA).symm.trans
        (hT.trans (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eB))⟩
  · rintro ⟨T, hT⟩
    refine ⟨(eA.toEquiv.trans T).trans eB.toEquiv.symm, ?_⟩
    have ht := ((isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eA).trans hT).trans
      (isBirkhoffJamesLifting_maximalFilterEquivOfStarAlgEquiv eB).symm
    rwa [maximalFilterEquivConjugate_cancel] at ht

/-- Arbitrary kernel liftings with only forward BJ preservation transport
without continuity or linearity assumptions on the lifting. -/
theorem exists_forward_kernel_lifting_iff_maximalFilterEquivConjugate :
    (∃ T : A ≃ B, IsKernelLifting h T ∧
      ∀ x y, BirkhoffJamesOrthogonal ℂ x y → BirkhoffJamesOrthogonal ℂ (T x) (T y)) ↔
      ∃ T : C ≃ D, IsKernelLifting (maximalFilterEquivConjugate eA eB h) T ∧
        ∀ x y, BirkhoffJamesOrthogonal ℂ x y → BirkhoffJamesOrthogonal ℂ (T x) (T y) := by
  constructor
  · rintro ⟨T, hK, hBJ⟩
    refine ⟨eA.toEquiv.symm.trans (T.trans eB.toEquiv),
      isKernelLifting_maximalFilterEquivConjugate eA eB h T hK, ?_⟩
    intro x y hxy
    exact (birkhoffJamesOrthogonal_starAlgEquiv_iff eB _ _).2
      (hBJ _ _ ((birkhoffJamesOrthogonal_starAlgEquiv_iff eA.symm x y).2 hxy))
  · rintro ⟨T, hK, hBJ⟩
    refine ⟨(eA.toEquiv.trans T).trans eB.toEquiv.symm,
      isKernelLifting_of_maximalFilterEquivConjugate eA eB h T hK, ?_⟩
    intro x y hxy
    exact (birkhoffJamesOrthogonal_starAlgEquiv_iff eB.symm _ _).2
      (hBJ _ _ ((birkhoffJamesOrthogonal_starAlgEquiv_iff eA x y).2 hxy))

/-- Pull back the same real isometry with both literal lifting identities. -/
theorem exists_realLinearIsometryEquiv_lifting_of_model
    (S : C ≃ₗᵢ[ℝ] D)
    (hK : IsKernelLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv)
    (hF : IsFilterLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv) :
    ∃ R : A ≃ₗᵢ[ℝ] B,
      (∀ a, R a = eB.symm (S (eA a))) ∧
      (∀ b, R.symm b = eA.symm (S.symm (eB b))) ∧
      IsKernelLifting h R.toEquiv ∧ IsFilterLifting h R.toEquiv ∧
      IsKernelLifting h.symm R.symm.toEquiv ∧ IsFilterLifting h.symm R.symm.toEquiv := by
  let R := ((starAlgEquivRealIsometry eA).trans S).trans (starAlgEquivRealIsometry eB).symm
  have hRK : IsKernelLifting h R.toEquiv :=
    isKernelLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hK
  have hRF : IsFilterLifting h R.toEquiv :=
    isFilterLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hF
  exact ⟨R, fun _ => rfl, fun _ => rfl, hRK, hRF, hRK.symm, hRF.symm⟩

/-- Pull back the chosen complex or conjugate-linear isometric lift. -/
theorem exists_semilinear_isometric_lifting_of_model
    (hS : (∃ S : C ≃ₗᵢ[ℂ] D,
        IsKernelLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv ∧
        IsFilterLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv) ∨
      (∃ S : C ≃ₗᵢ⋆[ℂ] D,
        IsKernelLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv ∧
        IsFilterLifting (maximalFilterEquivConjugate eA eB h) S.toEquiv)) :
    (∃ S : A ≃ₗᵢ[ℂ] B, IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) ∨
      (∃ S : A ≃ₗᵢ⋆[ℂ] B, IsKernelLifting h S.toEquiv ∧ IsFilterLifting h S.toEquiv) := by
  rcases hS with ⟨S, hK, hF⟩ | ⟨S, hK, hF⟩
  · left
    exact ⟨((starAlgEquivComplexIsometry eA).trans S).trans
        (starAlgEquivComplexIsometry eB).symm,
      isKernelLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hK,
      isFilterLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hF⟩
  · right
    exact ⟨((starAlgEquivComplexIsometry eA).trans S).trans
        (starAlgEquivComplexIsometry eB).symm,
      isKernelLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hK,
      isFilterLifting_of_maximalFilterEquivConjugate eA eB h S.toEquiv hF⟩

end MathlibAnnex.Analysis.CStarAlgebra
