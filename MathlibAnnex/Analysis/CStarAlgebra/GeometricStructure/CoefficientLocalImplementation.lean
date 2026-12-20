/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.GlobalCoefficientImplementation

/-!
# Chosen local realizations retaining both Hilbert-space maps

The four constructors retain the actual two unitaries or antiunitaries,
their common scalar type, the coordinate interchange, and the action of the
original maximal-filter equivalence. Existence is obtained from the proved
local-form suppliers. The reverse realization uses the inverses of these
same two maps, interchanging them in the swapped cases.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w z

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Actual same-type local realizations of the specified filter map. -/
inductive CoefficientLocalImplementation
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ B) : Type (max w z)
  | unitary (U V : H ≃ₗᵢ[ℂ] K)
      (action : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
            ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
  | unitarySwapped (U V : H ≃ₗᵢ[ℂ] K)
      (action : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
            ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))
  | antiunitary (U V : H ≃ₗᵢ⋆[ℂ] K)
      (action : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
            ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
  | antiunitarySwapped (U V : H ≃ₗᵢ⋆[ℂ] K)
      (action : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
        h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
          coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
            ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))

variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
  {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
  {h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ B}

/-- The data structure is inhabited exactly when the existing local-form
predicate holds. Its inhabitance is not a new mathematical premise. -/
theorem nonempty_coefficientLocalImplementation_iff :
    Nonempty (CoefficientLocalImplementation pi hpi rho hrho h) ↔
      HasCoefficientLocalForm pi hpi rho hrho h := by
  constructor
  · rintro ⟨d⟩
    cases d with
    | unitary U V hUV => exact Or.inl ⟨U, V, Or.inl hUV⟩
    | unitarySwapped U V hUV => exact Or.inl ⟨U, V, Or.inr hUV⟩
    | antiunitary U V hUV => exact Or.inr ⟨U, V, Or.inl hUV⟩
    | antiunitarySwapped U V hUV => exact Or.inr ⟨U, V, Or.inr hUV⟩
  · rintro (⟨U, V, hUV | hUV⟩ | ⟨U, V, hUV | hUV⟩)
    · exact ⟨.unitary U V hUV⟩
    · exact ⟨.unitarySwapped U V hUV⟩
    · exact ⟨.antiunitary U V hUV⟩
    · exact ⟨.antiunitarySwapped U V hUV⟩

namespace CoefficientLocalImplementation

/-- The scalar type of the two Hilbert-space realizations. -/
def conjugatesScalars (d : CoefficientLocalImplementation pi hpi rho hrho h) : Bool :=
  match d with
  | .unitary .. | .unitarySwapped .. => false
  | .antiunitary .. | .antiunitarySwapped .. => true

/-- Whether the actual coefficient action interchanges its two arguments. -/
def swapsCoordinates (d : CoefficientLocalImplementation pi hpi rho hrho h) : Bool :=
  match d with
  | .unitary .. | .antiunitary .. => false
  | .unitarySwapped .. | .antiunitarySwapped .. => true

private def projectivizationEquiv
    {σ τ : ℂ →+* ℂ} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (U : H ≃ₛₗᵢ[σ] K) : ℙ ℂ H ≃ ℙ ℂ K where
  toFun := Projectivization.map U.toLinearEquiv.toLinearMap U.injective
  invFun := Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h x hx =>
    simp only [Projectivization.map_mk, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, U.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with | h x hx =>
    simp only [Projectivization.map_mk, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, U.apply_symm_apply]

/-- The ray map of the first actual unitary or antiunitary. -/
def leftRayEquiv (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    ℙ ℂ H ≃ ℙ ℂ K :=
  match d with
  | .unitary U _ _ | .unitarySwapped U _ _ => projectivizationEquiv U
  | .antiunitary U _ _ | .antiunitarySwapped U _ _ => projectivizationEquiv U

/-- The ray map of the second actual unitary or antiunitary. -/
def rightRayEquiv (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    ℙ ℂ H ≃ ℙ ℂ K :=
  match d with
  | .unitary _ V _ | .unitarySwapped _ V _ => projectivizationEquiv V
  | .antiunitary _ V _ | .antiunitarySwapped _ V _ => projectivizationEquiv V

/-- Literal ray value of the retained left realization in the `unitary` case. -/
@[simp] theorem leftRayEquiv_unitary_apply
    (U V : H ≃ₗᵢ[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.unitary U V hUV).leftRayEquiv p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv U p = _
  have hp := congrArg (projectivizationEquiv U) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained right realization in the `unitary` case. -/
@[simp] theorem rightRayEquiv_unitary_apply
    (U V : H ≃ₗᵢ[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.unitary U V hUV).rightRayEquiv p =
      Projectivization.mk ℂ (V p.unitRepresentative)
        (by simpa only [map_zero] using V.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv V p = _
  have hp := congrArg (projectivizationEquiv V) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained left realization in the `unitarySwapped` case. -/
@[simp] theorem leftRayEquiv_unitarySwapped_apply
    (U V : H ≃ₗᵢ[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.unitarySwapped U V hUV).leftRayEquiv p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv U p = _
  have hp := congrArg (projectivizationEquiv U) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained right realization in the `unitarySwapped` case. -/
@[simp] theorem rightRayEquiv_unitarySwapped_apply
    (U V : H ≃ₗᵢ[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.unitarySwapped U V hUV).rightRayEquiv p =
      Projectivization.mk ℂ (V p.unitRepresentative)
        (by simpa only [map_zero] using V.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv V p = _
  have hp := congrArg (projectivizationEquiv V) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained left realization in the `antiunitary` case. -/
@[simp] theorem leftRayEquiv_antiunitary_apply
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.antiunitary U V hUV).leftRayEquiv p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv U p = _
  have hp := congrArg (projectivizationEquiv U) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained right realization in the `antiunitary` case. -/
@[simp] theorem rightRayEquiv_antiunitary_apply
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U x) (V y)
          ((U.norm_map x).trans hx) ((V.norm_map y).trans hy))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.antiunitary U V hUV).rightRayEquiv p =
      Projectivization.mk ℂ (V p.unitRepresentative)
        (by simpa only [map_zero] using V.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv V p = _
  have hp := congrArg (projectivizationEquiv V) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained left realization in the `antiunitarySwapped` case. -/
@[simp] theorem leftRayEquiv_antiunitarySwapped_apply
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.antiunitarySwapped U V hUV).leftRayEquiv p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv U p = _
  have hp := congrArg (projectivizationEquiv U) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Literal ray value of the retained right realization in the `antiunitarySwapped` case. -/
@[simp] theorem rightRayEquiv_antiunitarySwapped_apply
    (U V : H ≃ₗᵢ⋆[ℂ] K)
    (hUV : ∀ (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      h (coefficientMaximalBirkhoffJamesFilter pi hpi x y hx hy) =
        coefficientMaximalBirkhoffJamesFilter rho hrho (U y) (V x)
          ((U.norm_map y).trans hy) ((V.norm_map x).trans hx))
    (p : ℙ ℂ H) :
    (CoefficientLocalImplementation.antiunitarySwapped U V hUV).rightRayEquiv p =
      Projectivization.mk ℂ (V p.unitRepresentative)
        (by simpa only [map_zero] using V.injective.ne p.unitRepresentative_ne_zero) := by
  change projectivizationEquiv V p = _
  have hp := congrArg (projectivizationEquiv V) p.mk_unitRepresentative
  simp only [projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk] at hp
  exact hp.symm

/-- Forget the two realizations only after forming their actual operator
transport. This uses precisely the four established operator constructors. -/
def toCoefficientKernelTransport
    (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    CoefficientKernelTransport pi hpi rho hrho h :=
  match d with
  | .unitary U V hUV => .ofLinearIsometryEquiv U V hUV
  | .unitarySwapped U V hUV => .ofLinearIsometryEquivSwapped U V hUV
  | .antiunitary U V hUV => .ofConjLinearIsometryEquiv U V hUV
  | .antiunitarySwapped U V hUV => .ofConjLinearIsometryEquivSwapped U V hUV

/-- Reverse the same realizations. In a swapped component, the first
reverse realization is `V⁻¹` and the second is `U⁻¹`. -/
def symm (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    CoefficientLocalImplementation rho hrho pi hpi h.symm := by
  cases d with
  | unitary U V hUV =>
    refine .unitary U.symm V.symm ?_
    intro x y hx hy
    apply h.injective
    rw [h.apply_symm_apply]
    simpa only [U.apply_symm_apply, V.apply_symm_apply] using
      (hUV (U.symm x) (V.symm y)
        ((U.symm.norm_map x).trans hx) ((V.symm.norm_map y).trans hy)).symm
  | unitarySwapped U V hUV =>
    refine .unitarySwapped V.symm U.symm ?_
    intro x y hx hy
    apply h.injective
    rw [h.apply_symm_apply]
    simpa only [U.apply_symm_apply, V.apply_symm_apply] using
      (hUV (V.symm y) (U.symm x)
        ((V.symm.norm_map y).trans hy) ((U.symm.norm_map x).trans hx)).symm
  | antiunitary U V hUV =>
    refine .antiunitary U.symm V.symm ?_
    intro x y hx hy
    apply h.injective
    rw [h.apply_symm_apply]
    simpa only [U.apply_symm_apply, V.apply_symm_apply] using
      (hUV (U.symm x) (V.symm y)
        ((U.symm.norm_map x).trans hx) ((V.symm.norm_map y).trans hy)).symm
  | antiunitarySwapped U V hUV =>
    refine .antiunitarySwapped V.symm U.symm ?_
    intro x y hx hy
    apply h.injective
    rw [h.apply_symm_apply]
    simpa only [U.apply_symm_apply, V.apply_symm_apply] using
      (hUV (V.symm y) (U.symm x)
        ((V.symm.norm_map y).trans hy) ((U.symm.norm_map x).trans hx)).symm

@[simp] theorem symm_conjugatesScalars
    (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    d.symm.conjugatesScalars = d.conjugatesScalars := by
  cases d <;> rfl

@[simp] theorem symm_swapsCoordinates
    (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    d.symm.swapsCoordinates = d.swapsCoordinates := by
  cases d <;> rfl

/-- The first reverse ray map is the appropriate actual inverse, without a
fresh choice of a Wigner realization. -/
theorem symm_leftRayEquiv
    (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    d.symm.leftRayEquiv =
      if d.swapsCoordinates then d.rightRayEquiv.symm else d.leftRayEquiv.symm := by
  cases d <;> rfl

/-- The second reverse ray map is the other compatible actual inverse. -/
theorem symm_rightRayEquiv
    (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    d.symm.rightRayEquiv =
      if d.swapsCoordinates then d.leftRayEquiv.symm else d.rightRayEquiv.symm := by
  cases d <;> rfl

end CoefficientLocalImplementation

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
