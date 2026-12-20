/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability
import MathlibAnnex.LinearAlgebra.Projectivization.RealCollineation
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The projective unitary group and its faithful ray action

The quotient is constructed from the actual unitary ray action. In rank greater
than one its kernel is exactly the norm-one scalar unitaries, proved using the
existing pointwise-scalar rigidity theorem. Quotient equality, action, and
inverse are literal; no arbitrary representative is used in the action.
No topology on this quotient or local-section existence is asserted here.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u

namespace Projectivization

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def unitaryActionHom : (H ≃ₗᵢ[ℂ] H) →* Equiv.Perm (ℙ ℂ H) where
  toFun := ofLinearIsometryEquiv
  map_one' := by
    apply Equiv.ext
    intro p
    induction p using Projectivization.ind with
    | h x hx => rfl
  map_mul' U V := by
    apply Equiv.ext
    intro p
    induction p using Projectivization.ind with
    | h x hx => rfl

/-- The actual unitary group modulo its ray-action kernel. -/
abbrev ProjectiveUnitaryGroup := (H ≃ₗᵢ[ℂ] H) ⧸ (unitaryActionHom H).ker

def unitaryClass : (H ≃ₗᵢ[ℂ] H) →* ProjectiveUnitaryGroup H :=
  QuotientGroup.mk' (unitaryActionHom H).ker

def projectiveUnitaryAction : ProjectiveUnitaryGroup H →* Equiv.Perm (ℙ ℂ H) :=
  QuotientGroup.kerLift (unitaryActionHom H)

theorem projectiveUnitaryAction_injective : Function.Injective (projectiveUnitaryAction H) :=
  QuotientGroup.kerLift_injective (unitaryActionHom H)

@[simp]
theorem projectiveUnitaryAction_unitaryClass (U : H ≃ₗᵢ[ℂ] H) :
    projectiveUnitaryAction H (unitaryClass H U) = ofLinearIsometryEquiv U := rfl

theorem projectiveUnitaryAction_inv_apply (g : ProjectiveUnitaryGroup H) (p : ℙ ℂ H) :
    projectiveUnitaryAction H g⁻¹ p = (projectiveUnitaryAction H g).symm p := by
  rw [map_inv] <;> rfl

def projectiveUnitaryEquivRange :
    ProjectiveUnitaryGroup H ≃* (unitaryActionHom H).range :=
  QuotientGroup.quotientKerEquivRange (unitaryActionHom H)

variable {H}

/-- Two unitary actions agree precisely up to one unit phase. -/
theorem unitaryActionHom_eq_iff_exists_norm_one_smul
    (U V : H ≃ₗᵢ[ℂ] H) (hdim : 1 < Module.rank ℂ H) :
    unitaryActionHom H U = unitaryActionHom H V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, U x = c • V x := by
  letI : Nontrivial H := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hdim)
  constructor
  · intro h
    have hmap : Projectivization.map U.toLinearEquiv.toLinearMap U.injective =
        Projectivization.map V.toLinearEquiv.toLinearMap V.injective :=
      congrArg (fun e : Equiv.Perm (ℙ ℂ H) => (e : ℙ ℂ H → ℙ ℂ H)) h
    obtain ⟨c, hc0, hc⟩ :=
      (linearEquiv_map_eq_iff_exists_ne_zero_smul U.toLinearEquiv V.toLinearEquiv hdim).mp hmap
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hn := congrArg norm (hc x)
    change ‖U x‖ = ‖c • V x‖ at hn
    rw [U.norm_map, norm_smul, V.norm_map] at hn
    have hcn : ‖c‖ = 1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
      simpa only [one_mul] using hn.symm
    exact ⟨c, hcn, hc⟩
  · rintro ⟨c, hcn, hc⟩
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hcn
      exact zero_ne_one hcn
    have hmap :=
      (linearEquiv_map_eq_iff_exists_ne_zero_smul U.toLinearEquiv V.toLinearEquiv hdim).mpr
        ⟨c, hc0, hc⟩
    exact Equiv.ext (fun p => congrFun hmap p)

theorem unitaryClass_eq_iff_exists_norm_one_smul
    (U V : H ≃ₗᵢ[ℂ] H) (hdim : 1 < Module.rank ℂ H) :
    unitaryClass H U = unitaryClass H V ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, U x = c • V x := by
  rw [← (projectiveUnitaryAction_injective H).eq_iff,
    projectiveUnitaryAction_unitaryClass, projectiveUnitaryAction_unitaryClass]
  exact unitaryActionHom_eq_iff_exists_norm_one_smul U V hdim

theorem mem_unitaryActionHom_ker_iff (U : H ≃ₗᵢ[ℂ] H)
    (hdim : 1 < Module.rank ℂ H) :
    U ∈ (unitaryActionHom H).ker ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, U x = c • x := by
  rw [MonoidHom.mem_ker, ← map_one (unitaryActionHom H)]
  simpa only [LinearIsometryEquiv.coe_one, id_eq] using
    unitaryActionHom_eq_iff_exists_norm_one_smul U (1 : H ≃ₗᵢ[ℂ] H) hdim

theorem transitionProbability_projectiveUnitaryAction
    (g : ProjectiveUnitaryGroup H) (p q : ℙ ℂ H) :
    transitionProbability (projectiveUnitaryAction H g p)
      (projectiveUnitaryAction H g q) = transitionProbability p q := by
  induction g using QuotientGroup.induction_on with
  | H U => exact transitionProbability_ofLinearIsometryEquiv U p q

end Projectivization
