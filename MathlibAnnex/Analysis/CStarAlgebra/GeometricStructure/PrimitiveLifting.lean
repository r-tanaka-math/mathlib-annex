/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PrimitiveKernelLifting
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.KernelLiftingClassification
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalCoefficientImplementation

/-!
# Prescribed liftings from a faithful irreducible representation

These wrappers use the actual cyclic target representation returned by the
local coefficient implementation theorem. The conditional descent theorem is
applied to that same representation and its supplied transport datum.

The implementation of `LocalCoefficientImplementation` is an external source
dependency. This file introduces no assumption or placeholder for its theorem.
-/

set_option autoImplicit false

noncomputable section

universe u v w

namespace NormedSpace.MaximalBirkhoffJamesFilter

open MathlibAnnex.Analysis.CStarAlgebra

variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]
variable {H : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The target has the actual faithful irreducible cyclic representation
chosen by the coefficient-transport supplier. No primitive typeclass is
postulated or substituted for this witness. -/
theorem exists_injective_cyclicRepresentation_of_preservesClosures_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : PreservesClosures h) :
    ∃ (f : StrongDual ℂ B) (hf : f ≠ 0),
      f ∈ (Metric.closedBall (0 : StrongDual ℂ B) 1).extremePoints ℝ ∧
      (NonUnitalFunctional.cyclicRepresentation f hf).IsIrreducible ∧
      Function.Injective (NonUnitalFunctional.cyclicRepresentation f hf) := by
  obtain ⟨f, hf, hfext, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_preservesClosures
      pi hpi h hh
  have hfaithful :=
    (exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf)
      hrho h hh.1 d).1
  exact ⟨f, hf, hfext, hrho, hfaithful⟩

/-- The supplied faithful irreducible representation and the two raw closure
laws give the same prescribed kernel, BJ, and filter lifting. -/
theorem exists_isKernelLifting_of_preservesClosures_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : PreservesClosures h) :
    ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsKernelLifting h S ∧ IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S := by
  obtain ⟨f, hf, _, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_preservesClosures
      pi hpi h hh
  obtain ⟨_, S, _, hadd, hsmul, hnorm, hkernel, hBJ, hfilter⟩ :=
    exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf)
      hrho h hh.1 d
  refine ⟨S, hadd, ?_, hnorm, hkernel, hBJ, hfilter⟩
  cases htype : d.conjugatesScalars
  · exact Or.inl (by simpa [htype] using hsmul)
  · exact Or.inr (by simpa [htype] using hsmul)

/-- A homeomorphism for both raw closures has the prescribed semilinear
isometric BJ lifting when the source has a faithful irreducible representation. -/
theorem exists_isBirkhoffJamesLifting_of_preservesClosures_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : PreservesClosures h) :
    ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S := by
  obtain ⟨S, hadd, hsmul, hnorm, _, hBJ, hfilter⟩ :=
    exists_isKernelLifting_of_preservesClosures_of_injective
      pi hpi hpi_injective h hh
  exact ⟨S, hadd, hsmul, hnorm, hBJ, hfilter⟩

/-- The same descended reference map classifies every bijective kernel
lifting of the original prescribed equivalence. The reference map is obtained
from the actual cyclic representation and actual transport supplied above. -/
theorem exists_classified_lifting_of_preservesClosures_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : PreservesClosures h) :
    ∃ S : A ≃ B,
      (∀ a b, S (a + b) = S a + S b) ∧
      ((∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a)) ∧
      (∀ a, ‖S a‖ = ‖a‖) ∧
      IsBirkhoffJamesLifting h S ∧ IsFilterLifting h S ∧
      ∀ T : A ≃ B,
        (IsKernelLifting h T ↔ T 0 = 0 ∧
          ∃ scalar : {a : A // a ≠ 0} → ℂ,
            ∀ a : {a : A // a ≠ 0}, scalar a ≠ 0 ∧ T a = scalar a • S a) ∧
        (IsKernelLifting h T → IsBirkhoffJamesLifting h T ∧ IsFilterLifting h T) := by
  obtain ⟨f, hf, _, hrho, ⟨d⟩⟩ :=
    NonUnitalCStarRepresentation.exists_cyclicRepresentation_coefficientKernelTransport_of_preservesClosures
      pi hpi h hh
  obtain ⟨hrho_injective, S, _, hadd, hsmul, hnorm, hkernel, hBJ, hfilter⟩ :=
    exists_isBirkhoffJamesLifting_of_coefficientKernelTransport
      pi hpi hpi_injective (NonUnitalFunctional.cyclicRepresentation f hf)
      hrho h hh.1 d
  have hscalar :
      (∀ (c : ℂ) a, S (c • a) = c • S a) ∨
        (∀ (c : ℂ) a, S (c • a) = star c • S a) := by
    cases htype : d.conjugatesScalars
    · exact Or.inl (by simpa [htype] using hsmul)
    · exact Or.inr (by simpa [htype] using hsmul)
  refine ⟨S, hadd, hscalar, hnorm, hBJ, hfilter, fun T => ?_⟩
  refine ⟨isKernelLifting_iff_exists_ne_zero_scalar
    (NonUnitalFunctional.cyclicRepresentation f hf) hrho hrho_injective hkernel T, ?_⟩
  intro hT
  have hTBJ := hT.isBirkhoffJamesLifting_of_faithful_reference
    (NonUnitalFunctional.cyclicRepresentation f hf) hrho hrho_injective hBJ
  exact ⟨hTBJ, hTBJ.isFilterLifting⟩

/-- Under the original primitive hypotheses, full semilinear surjective
isometric liftings of the same `h` have the same scalar type and differ by a
fixed unimodular scalar, with the actual C⋆-algebra exclusion of `ℂ`. -/
theorem IsKernelLifting.exists_unimodular_smul_of_preservesClosures_of_injective
    (pi : NonUnitalCStarRepresentation A H)
    (hpi : pi.IsIrreducible) (hpi_injective : Function.Injective pi)
    {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}
    (hh : PreservesClosures h) {S T : A ≃ B}
    (hT : IsKernelLifting h T) (hS : IsKernelLifting h S)
    (hA : ¬ Nonempty (A ≃⋆ₐ[ℂ] ℂ)) (p q : Bool)
    (hS_add : ∀ a b : A, S (a + b) = S a + S b)
    (hS_smul : ∀ (c : ℂ) (a : A), S (c • a) =
      (if p then star c else c) • S a)
    (hS_norm : ∀ a : A, ‖S a‖ = ‖a‖)
    (hT_add : ∀ a b : A, T (a + b) = T a + T b)
    (hT_smul : ∀ (c : ℂ) (a : A), T (c • a) =
      (if q then star c else c) • T a)
    (hT_norm : ∀ a : A, ‖T a‖ = ‖a‖) :
    p = q ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ a : A, T a = c • S a := by
  obtain ⟨f, hf, _, hrho, hrho_injective⟩ :=
    exists_injective_cyclicRepresentation_of_preservesClosures_of_injective
      pi hpi hpi_injective h hh
  exact hT.exists_unimodular_smul_of_not_starAlgEquiv_complex
    (NonUnitalFunctional.cyclicRepresentation f hf) hrho hrho_injective hS
    hA p q hS_add hS_smul hS_norm hT_add hT_smul hT_norm

end NormedSpace.MaximalBirkhoffJamesFilter
