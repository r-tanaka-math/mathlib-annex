/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalCoefficientImplementation
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalOperatorParity
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local coefficient realization as actual finite-product data

The established same-type local-form theorem already proves the existence of
the two isometries and the ruling bit.  This file only packages those proved
realizations into the operator implementation used by finite products.  It
also records the literal inverse and semilinear dimension preservation.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

universe u v w z

namespace MathlibAnnex.Analysis.CStarAlgebra.LocalOperatorImplementation

variable {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Inverting a swapped implementation also exchanges its two isometries. -/
def symm : LocalOperatorImplementation H K → LocalOperatorImplementation K H
  | .linear U V false => .linear U.symm V.symm false
  | .linear U V true => .linear V.symm U.symm true
  | .conjugate U V false => .conjugate U.symm V.symm false
  | .conjugate U V true => .conjugate V.symm U.symm true

@[simp] theorem symm_symm (d : LocalOperatorImplementation H K) : d.symm.symm = d := by
  cases d with
  | linear U V b => cases b <;> rfl
  | conjugate U V b => cases b <;> rfl

@[simp] theorem parity_symm (d : LocalOperatorImplementation H K) :
    d.symm.parity = d.parity := by
  cases d with
  | linear U V b => cases b <;> rfl
  | conjugate U V b => cases b <;> rfl

/-- The inverse ray map is the inverse of the same two specified isometries. -/
@[simp] theorem rayAction_symm (d : LocalOperatorImplementation H K) :
    d.symm.rayAction = d.rayAction.symm := by
  cases d with
  | linear U V b =>
    cases b <;> apply Equiv.ext <;> intro p <;> rfl
  | conjugate U V b =>
    cases b <;> apply Equiv.ext <;> intro p <;> rfl

/-- Semilinearity with scalar conjugation preserves complex dimension as well.
No finite-dimensional or nontriviality assumption is needed for this identity. -/
theorem finrank_eq (d : LocalOperatorImplementation H K) :
    Module.finrank ℂ H = Module.finrank ℂ K := by
  cases d with
  | linear U V b => exact U.toLinearEquiv.finrank_eq
  | conjugate U V b =>
    have hr := lift_rank_eq_of_equiv_equiv
      (fun c : ℂ => star c) U.toLinearEquiv.toAddEquiv
      (show Function.Bijective (star : ℂ → ℂ) from star_involutive.bijective)
      (fun c x => U.map_smulₛₗ c x)
    simpa only [Module.finrank, Cardinal.toNat_lift] using congrArg Cardinal.toNat hr

end MathlibAnnex.Analysis.CStarAlgebra.LocalOperatorImplementation

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type w} {K : Type z}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
  (rho : NonUnitalCStarRepresentation B K) (hrho : rho.IsIrreducible)
  (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
    NormedSpace.MaximalBirkhoffJamesFilter ℂ B)

/-- The target coefficient uses the mapped source unit representatives, so
the target's independent representative choices cause no phase ambiguity. -/
theorem coefficientFilterProjectivizationEquiv_rayAction
    (d : LocalOperatorImplementation H K) (p : ℙ ℂ H × ℙ ℂ H) :
    (coefficientFilterProjectivizationEquiv rho hrho (d.rayAction p)).val =
      coefficientMaximalBirkhoffJamesFilter rho hrho (d.inputUnit p) (d.outputUnit p)
        (d.norm_inputUnit p) (d.norm_outputUnit p) := by
  rw [d.rayAction_eq_mk_unit,
    coefficientFilterProjectivizationEquiv_mk_of_norm_eq_one
      rho hrho (d.inputUnit p) (d.outputUnit p) (d.norm_inputUnit p) (d.norm_outputUnit p)]
  rfl

/-- Package the already proved local form without introducing a new
existence assumption for local data. -/
theorem HasCoefficientLocalForm.exists_localOperatorImplementation
    (hloc : HasCoefficientLocalForm pi hpi rho hrho h) :
    ∃ d : LocalOperatorImplementation H K,
      ∀ p : ℙ ℂ H × ℙ ℂ H,
        h (coefficientFilterProjectivizationEquiv pi hpi p).val =
          (coefficientFilterProjectivizationEquiv rho hrho (d.rayAction p)).val := by
  rcases hloc with ⟨U, V, hUV⟩ | ⟨U, V, hUV⟩
  · rcases hUV with hUV | hUV
    · refine ⟨.linear U V false, ?_⟩
      intro p
      rw [coefficientFilterProjectivizationEquiv_rayAction]
      exact hUV p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative
    · refine ⟨.linear U V true, ?_⟩
      intro p
      rw [coefficientFilterProjectivizationEquiv_rayAction]
      exact hUV p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative
  · rcases hUV with hUV | hUV
    · refine ⟨.conjugate U V false, ?_⟩
      intro p
      rw [coefficientFilterProjectivizationEquiv_rayAction]
      exact hUV p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative
    · refine ⟨.conjugate U V true, ?_⟩
      intro p
      rw [coefficientFilterProjectivizationEquiv_rayAction]
      exact hUV p.1.unitRepresentative p.2.unitRepresentative
        p.1.norm_unitRepresentative p.2.norm_unitRepresentative

/-- The same chosen local datum realizes the inverse; no second Wigner
choice or independent implementation is made. -/
theorem localOperatorImplementation_symm_action
    (d : LocalOperatorImplementation H K)
    (hd : ∀ p : ℙ ℂ H × ℙ ℂ H,
      h (coefficientFilterProjectivizationEquiv pi hpi p).val =
        (coefficientFilterProjectivizationEquiv rho hrho (d.rayAction p)).val)
    (q : ℙ ℂ K × ℙ ℂ K) :
    h.symm (coefficientFilterProjectivizationEquiv rho hrho q).val =
      (coefficientFilterProjectivizationEquiv pi hpi (d.symm.rayAction q)).val := by
  apply h.injective
  rw [h.apply_symm_apply, hd, d.rayAction_symm, d.rayAction.apply_symm_apply]

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
