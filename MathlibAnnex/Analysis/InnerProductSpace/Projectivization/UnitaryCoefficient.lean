/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryTopology

/-!
# Continuous coefficient-weighted representatives of projective unitaries

Although a global unitary section need not exist, the operator
`star (inner ℂ η (U ξ)) • U` is independent of the unit phase of `U`.
It therefore descends to a continuous operator-valued map on the actual
projective-unitary quotient. It may vanish away from the chosen coefficient.
At a prescribed unitary, a unit-vector coefficient makes it equal to that
unitary exactly. This is sufficient for arbitrary-family kernel separation.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem star_inner_smul_unitary_eq_of_unitaryClass_eq
    (hdim : 1 < Module.rank ℂ H) (ξ η : H)
    (U V : H ≃ₗᵢ[ℂ] H) (hUV : unitaryClass H U = unitaryClass H V) :
    star (inner ℂ η (U ξ)) • (U : H →L[ℂ] H) =
      star (inner ℂ η (V ξ)) • (V : H →L[ℂ] H) := by
  obtain ⟨c, hcn, hc⟩ := (unitaryClass_eq_iff_exists_norm_one_smul U V hdim).1 hUV
  have hcc : star c * c = 1 := by
    simp only [RCLike.star_def, RCLike.conj_mul, hcn, RCLike.ofReal_one, one_pow]
  ext v
  simp only [ContinuousLinearMap.smul_apply, LinearIsometryEquiv.coe_coe'', hc, inner_smul_right,
    star_mul, smul_smul, mul_assoc, hcc, mul_one]

/-- A globally defined, phase-independent weighted representative. A proof
of rank greater than one is needed for its formula and continuity, not stored
as an unproved field of the definition. -/
def coefficientWeightedRepresentative (ξ η : H) (q : ProjectiveUnitaryGroup H) : H →L[ℂ] H :=
  let U := (unitaryClass_surjective H q).choose
  star (inner ℂ η (U ξ)) • (U : H →L[ℂ] H)

theorem coefficientWeightedRepresentative_eq
    (hdim : 1 < Module.rank ℂ H) (ξ η : H)
    (q : ProjectiveUnitaryGroup H) (U : H ≃ₗᵢ[ℂ] H) (hU : unitaryClass H U = q) :
    coefficientWeightedRepresentative ξ η q =
      star (inner ℂ η (U ξ)) • (U : H →L[ℂ] H) := by
  apply star_inner_smul_unitary_eq_of_unitaryClass_eq hdim ξ η
  exact (unitaryClass_surjective H q).choose_spec.trans hU.symm

@[simp] theorem coefficientWeightedRepresentative_unitaryClass
    (hdim : 1 < Module.rank ℂ H) (ξ η : H) (U : H ≃ₗᵢ[ℂ] H) :
    coefficientWeightedRepresentative ξ η (unitaryClass H U) =
      star (inner ℂ η (U ξ)) • (U : H →L[ℂ] H) :=
  coefficientWeightedRepresentative_eq hdim ξ η _ U rfl

@[fun_prop] theorem continuous_coefficientWeightedRepresentative
    (hdim : 1 < Module.rank ℂ H) (ξ η : H) :
    Continuous (coefficientWeightedRepresentative ξ η) := by
  apply (continuous_projectiveUnitary_iff H _).2
  change Continuous (fun U : H ≃ₗᵢ[ℂ] H =>
    coefficientWeightedRepresentative ξ η (unitaryClass H U))
  simp_rw [coefficientWeightedRepresentative_unitaryClass hdim]
  exact (Continuous.inner (𝕜 := ℂ) (continuous_const (y := η))
    (LinearIsometryEquiv.continuous_apply_const ξ)).star.smul
    LinearIsometryEquiv.continuous_coeContinuousLinearMap

/-- The chosen coefficient detects the specified class with scalar exactly
one, so a witness never disappears at its selected base point. -/
theorem coefficientWeightedRepresentative_unitaryClass_self
    (hdim : 1 < Module.rank ℂ H) (U : H ≃ₗᵢ[ℂ] H) (ξ : H) (hξ : ‖ξ‖ = 1) :
    coefficientWeightedRepresentative ξ (U ξ) (unitaryClass H U) =
      (U : H →L[ℂ] H) := by
  rw [coefficientWeightedRepresentative_unitaryClass hdim,
    U.inner_map_map, inner_self_eq_one_of_norm_eq_one hξ, star_one, one_smul]

end Projectivization
