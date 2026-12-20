/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixUnitaryLift
import MathlibAnnex.Analysis.InnerProductSpace.OperatorZeroProfileRigidity

/-!
# A set-theoretic kernel lifting supplies a continuous unitary section

Only the algebra element `T 1` is used for continuity. No linearity or
continuity is imposed on the bijection `T`. Full coefficient-zero profiles
force its pointwise values to be nonzero scalar multiples of representatives
of the prescribed PU field. Normalization then gives an actual continuous
section for that same field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open NonUnitalCStarRepresentation

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) [NeZero n]

theorem mem_kernel_coefficientFilter_mk (x : X)
    (ξ η : FiniteOperator.Hilbert n) (hξ : ξ ≠ 0) (hη : η ≠ 0) (a : Algebra X n) :
    a ∈ NormedSpace.birkhoffJamesKernel ℂ
      (coefficientFilter n (x, Projectivization.mk ℂ ξ hξ,
        Projectivization.mk ℂ η hη) : Set (Algebra X n)) ↔
      inner ℂ η (a x ξ) = 0 := by
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    ((coefficientFilterProjectivizationEquiv (evaluationRepresentation n x)
      (evaluation_isIrreducible n x)
      (Projectivization.mk ℂ ξ hξ, Projectivization.mk ℂ η hη)).val : Set _) ↔ _
  rw [coefficientFilterProjectivizationEquiv_mk]
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientMaximalBirkhoffJamesFilter (evaluationRepresentation n x)
      (evaluation_isIrreducible n x) ((‖ξ‖⁻¹ : ℂ) • ξ) ((‖η‖⁻¹ : ℂ) • η)
      (norm_smul_inv_norm (𝕜 := ℂ) hξ) (norm_smul_inv_norm (𝕜 := ℂ) hη) : Set _) ↔ _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  change inner ℂ ((‖η‖⁻¹ : ℂ) • η) (a x ((‖ξ‖⁻¹ : ℂ) • ξ)) = 0 ↔ _
  simp [map_smul, inner_smul_left, inner_smul_right,
    norm_ne_zero_iff.mpr hξ, norm_ne_zero_iff.mpr hη]

theorem mem_kernel_projectiveFieldFilterEquiv_mk
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (x : X) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x)
    (ξ η : FiniteOperator.Hilbert n) (hξ : ξ ≠ 0) (hη : η ≠ 0) (a : Algebra X n) :
    a ∈ NormedSpace.birkhoffJamesKernel ℂ
      (projectiveFieldFilterEquiv n g
        (coefficientFilter n (x, Projectivization.mk ℂ ξ hξ,
          Projectivization.mk ℂ η hη)) : Set (Algebra X n)) ↔
      inner ℂ (U η) (a x ξ) = 0 := by
  rw [projectiveFieldFilterEquiv_coefficientFilter]
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientFilter n (x, Projectivization.mk ℂ ξ hξ,
      Projectivization.projectiveUnitaryAction (FiniteOperator.Hilbert n)
        (g x) (Projectivization.mk ℂ η hη)) : Set _) ↔ _
  rw [← hU, Projectivization.projectiveUnitaryAction_unitaryClass]
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientFilter n (x, Projectivization.mk ℂ ξ hξ,
      Projectivization.mk ℂ (U η) (by simpa only [map_zero] using U.injective.ne hη)) : Set _) ↔ _
  exact mem_kernel_coefficientFilter_mk n x ξ (U η) hξ _ a

/-- The arbitrary lifting has a pointwise nonzero scalar-unitary value at
`1`; the scalar may vary with the base point. -/
theorem exists_ne_zero_smul_unitary_apply_one_of_isKernelLifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (T : Algebra X n ≃ Algebra X n)
    (hT : NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
      (projectiveFieldFilterEquiv n g) T)
    (x : X) (U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n)
    (hU : Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x) :
    ∃ c : ℂ, c ≠ 0 ∧ T 1 x = c • (U : FiniteOperator.Algebra n) := by
  have hz (ξ η : FiniteOperator.Hilbert n) :
      inner ℂ η ξ = 0 ↔ inner ℂ (U η) (T 1 x ξ) = 0 := by
    by_cases hξ : ξ = 0
    · simp [hξ]
    by_cases hη : η = 0
    · simp [hη]
    let F := coefficientFilter n
      (x, Projectivization.mk ℂ ξ hξ, Projectivization.mk ℂ η hη)
    have hm : (1 : Algebra X n) ∈ NormedSpace.birkhoffJamesKernel ℂ (F : Set _) ↔
        T 1 ∈ NormedSpace.birkhoffJamesKernel ℂ
          (projectiveFieldFilterEquiv n g F : Set _) := by
      rw [← hT F]
      constructor
      · intro h
        exact ⟨1, h, rfl⟩
      · rintro ⟨a, ha, hTa⟩
        have ha1 : a = 1 := T.injective hTa
        simpa only [ha1] using ha
    simpa only [F, mem_kernel_coefficientFilter_mk,
      mem_kernel_projectiveFieldFilterEquiv_mk n g x U hU,
      ContinuousMap.one_apply, ContinuousLinearMap.one_apply] using hm
  let R : FiniteOperator.Algebra n := (U.symm : FiniteOperator.Algebra n) * T 1 x
  have hprofile (ξ η : FiniteOperator.Hilbert n) :
      inner ℂ η ((1 : FiniteOperator.Algebra n) ξ) = 0 ↔ inner ℂ η (R ξ) = 0 := by
    have hi := U.inner_map_map η (U.symm (T 1 x ξ))
    rw [U.apply_symm_apply] at hi
    change inner ℂ η ξ = 0 ↔ inner ℂ η (U.symm (T 1 x ξ)) = 0
    rw [← hi]
    exact hz ξ η
  obtain ⟨c, hc0, hc⟩ := ContinuousLinearMap.exists_ne_zero_eq_smul_of_forall_inner_eq_zero_iff
    (1 : FiniteOperator.Algebra n) R one_ne_zero hprofile
  refine ⟨c, hc0, ?_⟩
  ext ξ : 1
  have hi := congrArg (fun S : FiniteOperator.Algebra n => U (S ξ)) hc
  change U (U.symm (T 1 x ξ)) = U (c • ξ) at hi
  simpa only [U.apply_symm_apply, map_smul] using! hi

private def normalizedPhase (c : ℂ) (hc : c ≠ 0) : unitary ℂ := by
  have hn : ‖(‖c‖⁻¹ : ℂ) * c‖ = 1 := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      norm_ne_zero_iff.mpr hc]
  exact ⟨(‖c‖⁻¹ : ℂ) * c, by
    simp only [Unitary.mem_iff, RCLike.star_def, RCLike.conj_mul,
      RCLike.mul_conj, hn, one_pow, Complex.ofReal_one, and_self] <;> norm_num⟩

/-- A continuous operator field that is pointwise a nonzero scalar times a
representative of `g` has a continuous unitary normalization. The proof does
not assume the chosen scalar or representative fields to be continuous. -/
theorem exists_continuous_unitary_lift_of_pointwise_smul
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (b : Algebra X n)
    (hb : ∀ x, ∃ U : FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n,
      Projectivization.unitaryClass (FiniteOperator.Hilbert n) U = g x ∧
      ∃ c : ℂ, c ≠ 0 ∧ b x = c • (U : FiniteOperator.Algebra n)) :
    ∃ s : UnitaryField (X := X) n,
      (∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ∧
      ∀ x, (s x : FiniteOperator.Algebra n) = (‖b x‖⁻¹ : ℂ) • b x := by
  classical
  choose U hU c hc0 hc using hb
  let s : X → (FiniteOperator.Hilbert n ≃ₗᵢ[ℂ] FiniteOperator.Hilbert n) := fun x =>
    Projectivization.scalarUnitary (FiniteOperator.Hilbert n) (normalizedPhase (c x) (hc0 x)) * U x
  have hnorm (x : X) : ‖b x‖ = ‖c x‖ := by
    rw [hc x, norm_smul,
      (U x).norm_toContinuousLinearMap, mul_one]
  have hb0 (x : X) : b x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hnorm]
    exact norm_ne_zero_iff.mpr (hc0 x)
  have hvalue (x : X) : (s x : FiniteOperator.Algebra n) = (‖b x‖⁻¹ : ℂ) • b x := by
    rw [hnorm, hc x]
    ext ξ : 1
    change (((‖c x‖⁻¹ : ℂ) * c x) • (U x) ξ) =
      (‖c x‖⁻¹ : ℂ) • (c x • (U x) ξ)
    exact (smul_smul _ _ _).symm
  have hs : Continuous s := by
    apply (LinearIsometryEquiv.continuous_iff_coeContinuousLinearMap s).2
    simp_rw [hvalue, ← Complex.ofReal_inv]
    exact (Complex.continuous_ofReal.comp
      (b.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hb0 x)))).smul b.continuous
  refine ⟨⟨s, hs⟩, ?_, hvalue⟩
  intro x
  simpa only [s, ContinuousMap.coe_mk, Projectivization.unitaryClass_scalarUnitary_mul]
    using hU x

/-- Kernel lifting alone forces a continuous section for the given field.
The bijection `T` is otherwise entirely set-theoretic. -/
theorem exists_continuous_unitary_lift_of_isKernelLifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n))
    (T : Algebra X n ≃ Algebra X n)
    (hT : NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
      (projectiveFieldFilterEquiv n g) T) :
    ∃ s : UnitaryField (X := X) n,
      (∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ∧
      ∀ x, (s x : FiniteOperator.Algebra n) = (‖T 1 x‖⁻¹ : ℂ) • T 1 x := by
  apply exists_continuous_unitary_lift_of_pointwise_smul n g (T 1)
  intro x
  obtain ⟨U, hU⟩ := Projectivization.unitaryClass_surjective (FiniteOperator.Hilbert n) (g x)
  exact ⟨U, hU, exists_ne_zero_smul_unitary_apply_one_of_isKernelLifting n g T hT x U hU⟩

/-- Original-h equivalence of continuous section and an arbitrary bijective
kernel lifting. This is a proved direction of the full field criterion, not
a continuity assumption placed on the lifting. -/
theorem exists_continuous_unitary_lift_iff_exists_isKernelLifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ↔
    ∃ T : Algebra X n ≃ Algebra X n,
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting (projectiveFieldFilterEquiv n g) T := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨S, -, hS, -⟩ := exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs
    exact ⟨S.toEquiv, hS.1⟩
  · rintro ⟨T, hT⟩
    obtain ⟨s, hs, -⟩ := exists_continuous_unitary_lift_of_isKernelLifting n g T hT
    exact ⟨s, hs⟩

theorem exists_continuous_unitary_lift_iff_exists_isBirkhoffJamesLifting
    (g : X → Projectivization.ProjectiveUnitaryGroup (FiniteOperator.Hilbert n)) :
    (∃ s : UnitaryField (X := X) n,
      ∀ x, Projectivization.unitaryClass (FiniteOperator.Hilbert n) (s x) = g x) ↔
    ∃ T : Algebra X n ≃ Algebra X n,
      NormedSpace.MaximalBirkhoffJamesFilter.IsBirkhoffJamesLifting
        (projectiveFieldFilterEquiv n g) T := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨S, -, hS, -⟩ := exists_linearIsometryEquiv_of_continuous_unitary_lift n g s hs
    exact ⟨S.toEquiv, hS⟩
  · rintro ⟨T, hT⟩
    exact (exists_continuous_unitary_lift_iff_exists_isKernelLifting n g).2 ⟨T, hT.1⟩

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
