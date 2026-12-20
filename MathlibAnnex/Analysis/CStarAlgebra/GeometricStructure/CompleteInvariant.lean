/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.OriginalDescent
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.IsomorphismImplications
import MathlibAnnex.Analysis.Normed.GeometricStructure.PhaseClosures
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# The geometric complete invariant on the original nonzero algebras

The four propositions use the actual phase quotient, complex-linear
isometry, algebraic complex-linear Jordan star isomorphism, and complex
BJ bijection. The original nonzero standing hypothesis is retained; no
unit, separability, order data, dimension bound, local realization, or
range-equality hypothesis is introduced.

The forward geometric implication uses the proved general spectral
recognition supplier. The three reverse implications are independent
proofs in `IsomorphismImplications`.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]

/-- The maximal-filter form of the complete invariant with the algebraic
Jordan star formulation; automatic isometry is not an input on the right. -/
theorem exists_preservesClosures_iff_exists_linearEquiv_map_star_map_mul_add_mul :
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
      NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) ↔
    ∃ e : A ≃ₗ[ℂ] B,
      (∀ a, e (star a) = star (e a)) ∧
        (∀ a b, e (a * b + b * a) = e a * e b + e b * e a) := by
  constructor
  · rintro ⟨h, hh⟩
    exact exists_linearEquiv_map_star_map_mul_add_mul_of_preservesClosures h hh
  · exact exists_preservesClosures_of_exists_linearEquiv_map_star_map_mul_add_mul

/-- Surjective complex-linear isometry and the same two raw closure
structures have the same isomorphism classes. -/
theorem exists_preservesClosures_iff_nonempty_linearIsometryEquiv :
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
      NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) ↔
    Nonempty (A ≃ₗᵢ[ℂ] B) := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨coefficientJordanRestrictionOfPreservesClosures h hh⟩
  · intro he
    exact exists_preservesClosures_of_exists_birkhoffJamesEquiv
      (exists_birkhoffJamesEquiv_of_nonempty_linearIsometryEquiv he)

/-- The BJ statement quantifies over all bijections; no continuity,
linearity, or regularity assumption is inserted into it. -/
theorem exists_preservesClosures_iff_exists_birkhoffJamesEquiv :
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
      NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) ↔
    ∃ T : A ≃ B, ∀ x y : A,
      NormedSpace.BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
        NormedSpace.BirkhoffJamesOrthogonal ℂ x y := by
  constructor
  · intro hh
    exact exists_birkhoffJamesEquiv_of_nonempty_linearIsometryEquiv
      (exists_preservesClosures_iff_nonempty_linearIsometryEquiv.mp hh)
  · exact exists_preservesClosures_of_exists_birkhoffJamesEquiv

/-- Theorem 1.1, with the actual existing unit-scalar quotient in the first
condition and precisely the four original propositions in their paper order. -/
theorem phaseOrbit_isomorphism_conditions_tfae :
    List.TFAE [
      (∃ e : Quotient (NormedSpace.MaximalUnitBallFace.unitScalarSetoid ℂ A) ≃
          Quotient (NormedSpace.MaximalUnitBallFace.unitScalarSetoid ℂ B),
        NormedSpace.MaximalUnitBallFace.QuotientPreservesClosures e),
      Nonempty (A ≃ₗᵢ[ℂ] B),
      (∃ e : A ≃ₗ[ℂ] B,
        (∀ a, e (star a) = star (e a)) ∧
          (∀ a b, e (a * b + b * a) = e a * e b + e b * e a)),
      (∃ T : A ≃ B, ∀ x y : A,
        NormedSpace.BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
          NormedSpace.BirkhoffJamesOrthogonal ℂ x y)] := by
  tfae_have 1 → 3 := by
    intro he
    exact exists_preservesClosures_iff_exists_linearEquiv_map_star_map_mul_add_mul.mp
      (NormedSpace.MaximalUnitBallFace.exists_quotientPreservesClosures_iff.mp he)
  tfae_have 3 → 2 :=
    nonempty_linearIsometryEquiv_of_exists_linearEquiv_map_star_map_mul_add_mul
  tfae_have 2 → 4 := exists_birkhoffJamesEquiv_of_nonempty_linearIsometryEquiv
  tfae_have 4 → 1 := by
    intro hT
    exact NormedSpace.MaximalUnitBallFace.exists_quotientPreservesClosures_iff.mpr
      (exists_preservesClosures_of_exists_birkhoffJamesEquiv hT)
  tfae_finish

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
