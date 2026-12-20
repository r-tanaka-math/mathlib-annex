/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientOperatorTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientTransition
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.Wigner

/-!
# Actual local coefficient actions and their operator transports

`HasCoefficientLocalForm` states the four cases with actual maximal filters
and unit vectors. It records the original given map, not a replacement map.
The operator constructor proves the profile image equality on all bounded
operators. The existence theorem from the original closure hypotheses is in
`LocalCoefficientImplementation`.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The same-type local form for the prescribed equivalence, with the
component's orientation chosen independently of other components. -/
def HasCoefficientLocalForm
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) : Prop :=
    (∃ U V : H ≃ₗᵢ[ℂ] K,
      (∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
            ((U.norm_map x).trans hx) ((V.norm_map y).trans hy)) ∨
      (∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
            ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] K,
      (∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
            ((U.norm_map x).trans hx) ((V.norm_map y).trans hy)) ∨
      (∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
            ((U.norm_map y).trans hy) ((V.norm_map x).trans hx)))

variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
  (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
  (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ B)

/-- The operator profile is evaluated at arbitrary nonzero representatives;
the positive real normalization factors are nonzero and cancel from the zero
coefficient equation. -/
theorem mem_coefficientKernelProfile_coefficientFilterPoint_iff
    (X : H →L[ℂ] H) (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    (coefficientFilterPoint pi hpi x y hx hy).val ∈
        coefficientKernelProfile pi hpi X ↔ inner ℂ y (X x) = 0 := by
  change coefficientMaximalBirkhoffJamesFilter pi hpi
      ((‖x‖⁻¹ : ℂ) • x) ((‖y‖⁻¹ : ℂ) • y)
      (norm_smul_inv_norm (𝕜 := ℂ) hx) (norm_smul_inv_norm (𝕜 := ℂ) hy) ∈ _ ↔ _
  rw [mem_coefficientKernelProfile_coefficientMaximalBirkhoffJamesFilter_iff]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp [map_smul, inner_smul_left, inner_smul_right, hxn, hyn]

section Evaluation

variable {σ σ' τ τ' : ℂ →+* ℂ}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]

/-- Wigner realization and actual projective coordinates give the action on
every nonzero pair of representatives. -/
theorem coefficientFilterPoint_action_of_projective_action
    (f g : ℙ ℂ H ≃ ℙ ℂ K)
    (U : H ≃ₛₗᵢ[σ] K) (V : H ≃ₛₗᵢ[τ] K)
    (hU : Projectivization.map U.toLinearEquiv.toLinearMap U.injective = f)
    (hV : Projectivization.map V.toLinearEquiv.toLinearMap V.injective = g)
    (hp : ∀ p : ℙ ℂ H × ℙ ℂ H,
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val)
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    h (coefficientFilterPoint pi hpi x y hx hy).val =
      (coefficientFilterPoint rho hrho (U x) (V y)
        (by simpa only [map_zero] using U.injective.ne hx)
        (by simpa only [map_zero] using V.injective.ne hy)).val := by
  have hxy := hp (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)
  simp only [← hU, ← hV, Projectivization.map_mk,
    coefficientFilterProjectivizationEquiv_mk] at hxy
  exact hxy

/-- The swapped action is evaluated with the same two realizations and the
same original equivalence. -/
theorem coefficientFilterPoint_action_of_projective_action_swapped
    (f g : ℙ ℂ H ≃ ℙ ℂ K)
    (U : H ≃ₛₗᵢ[σ] K) (V : H ≃ₛₗᵢ[τ] K)
    (hU : Projectivization.map U.toLinearEquiv.toLinearMap U.injective = f)
    (hV : Projectivization.map V.toLinearEquiv.toLinearMap V.injective = g)
    (hp : ∀ p : ℙ ℂ H × ℙ ℂ H,
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    h (coefficientFilterPoint pi hpi x y hx hy).val =
      (coefficientFilterPoint rho hrho (V y) (U x)
        (by simpa only [map_zero] using V.injective.ne hy)
        (by simpa only [map_zero] using U.injective.ne hx)).val := by
  have hxy := hp (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)
  simp only [← hU, ← hV, Projectivization.map_mk,
    coefficientFilterProjectivizationEquiv_mk] at hxy
  exact hxy

/-- Unit representatives need no rescaling after either realization. -/
theorem coefficientMaximalBirkhoffJamesFilter_action_of_projective_action
    (f g : ℙ ℂ H ≃ ℙ ℂ K)
    (U : H ≃ₛₗᵢ[σ] K) (V : H ≃ₛₗᵢ[τ] K)
    (hU : Projectivization.map U.toLinearEquiv.toLinearMap U.injective = f)
    (hV : Projectivization.map V.toLinearEquiv.toLinearMap V.injective = g)
    (hp : ∀ p : ℙ ℂ H × ℙ ℂ H,
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (f p.1, g p.2)).val)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
      coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
        ((U.norm_map x).trans hx) ((V.norm_map y).trans hy) := by
  have hxy := coefficientFilterPoint_action_of_projective_action
    pi hpi rho hrho h f g U V hU hV hp x y
    (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))
  simpa only [coefficientFilterPoint_of_norm_eq_one pi hpi x y hx hy,
    coefficientFilterPoint_of_norm_eq_one rho hrho (U x) (V y)
      ((U.norm_map x).trans hx) ((V.norm_map y).trans hy),
    coefficientFilterUnitPoint_val] using hxy

/-- Unit evaluation in the swapped case. -/
theorem coefficientMaximalBirkhoffJamesFilter_action_of_projective_action_swapped
    (f g : ℙ ℂ H ≃ ℙ ℂ K)
    (U : H ≃ₛₗᵢ[σ] K) (V : H ≃ₛₗᵢ[τ] K)
    (hU : Projectivization.map U.toLinearEquiv.toLinearMap U.injective = f)
    (hV : Projectivization.map V.toLinearEquiv.toLinearMap V.injective = g)
    (hp : ∀ p : ℙ ℂ H × ℙ ℂ H,
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (g p.2, f p.1)).val)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
      coefficientMaximalBirkhoffJamesFilter rho hrho (V y) (U x)
        ((V.norm_map y).trans hy) ((U.norm_map x).trans hx) := by
  have hxy := coefficientFilterPoint_action_of_projective_action_swapped
    pi hpi rho hrho h f g U V hU hV hp x y
    (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))
  simpa only [coefficientFilterPoint_of_norm_eq_one pi hpi x y hx hy,
    coefficientFilterPoint_of_norm_eq_one rho hrho (V y) (U x)
      ((V.norm_map y).trans hy) ((U.norm_map x).trans hx),
    coefficientFilterUnitPoint_val] using hxy

end Evaluation

/-- The local form for the inverse uses exactly the inverses of its two
realizing isometries. In a swapped component their roles are also exchanged. -/
theorem HasCoefficientLocalForm.symm
    (hloc : HasCoefficientLocalForm pi hpi rho hrho h) :
    HasCoefficientLocalForm rho hrho pi hpi h.symm := by
  rcases hloc with ⟨U, V, hUV⟩ | ⟨U, V, hUV⟩
  · rcases hUV with hUV | hUV
    · refine Or.inl ⟨U.symm, V.symm, Or.inl ?_⟩
      intro x y hx hy
      apply h.injective
      rw [h.apply_symm_apply]
      simpa only [U.apply_symm_apply, V.apply_symm_apply] using
        (hUV (U.symm x) (V.symm y)
          ((U.symm.norm_map x).trans hx) ((V.symm.norm_map y).trans hy)).symm
    · refine Or.inl ⟨V.symm, U.symm, Or.inr ?_⟩
      intro x y hx hy
      apply h.injective
      rw [h.apply_symm_apply]
      simpa only [U.apply_symm_apply, V.apply_symm_apply] using
        (hUV (V.symm y) (U.symm x)
          ((V.symm.norm_map y).trans hy) ((U.symm.norm_map x).trans hx)).symm
  · rcases hUV with hUV | hUV
    · refine Or.inr ⟨U.symm, V.symm, Or.inl ?_⟩
      intro x y hx hy
      apply h.injective
      rw [h.apply_symm_apply]
      simpa only [U.apply_symm_apply, V.apply_symm_apply] using
        (hUV (U.symm x) (V.symm y)
          ((U.symm.norm_map x).trans hx) ((V.symm.norm_map y).trans hy)).symm
    · refine Or.inr ⟨V.symm, U.symm, Or.inr ?_⟩
      intro x y hx hy
      apply h.injective
      rw [h.apply_symm_apply]
      simpa only [U.apply_symm_apply, V.apply_symm_apply] using
        (hUV (V.symm y) (U.symm x)
          ((V.symm.norm_map y).trans hy) ((U.symm.norm_map x).trans hx)).symm

/-- Every proved local form supplies the fixed shared datum, with the four
operator formulas and scalar types proved in `CoefficientOperatorTransport`. -/
theorem HasCoefficientLocalForm.nonempty_coefficientKernelTransport
    (hloc : HasCoefficientLocalForm pi hpi rho hrho h) :
    Nonempty (CoefficientKernelTransport pi hpi rho hrho h) := by
  rcases hloc with ⟨U, V, hUV⟩ | ⟨U, V, hUV⟩
  · rcases hUV with hUV | hUV
    · exact ⟨CoefficientKernelTransport.ofLinearIsometryEquiv U V hUV⟩
    · exact ⟨CoefficientKernelTransport.ofLinearIsometryEquivSwapped U V hUV⟩
  · rcases hUV with hUV | hUV
    · exact ⟨CoefficientKernelTransport.ofConjLinearIsometryEquiv U V hUV⟩
    · exact ⟨CoefficientKernelTransport.ofConjLinearIsometryEquivSwapped U V hUV⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
