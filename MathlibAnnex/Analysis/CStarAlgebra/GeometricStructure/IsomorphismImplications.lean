/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.JordanHom.Isometry
import MathlibAnnex.Analysis.Normed.GeometricStructure.MaximalFilterLifting
import MathlibAnnex.Analysis.Normed.GeometricStructure.SemilinearOrthogonality

/-!
# Original-hypothesis reverse implications for the geometric invariant

The algebraic Jordan star isomorphism is automatically isometric by the
nonunital argument in `JordanHom.Isometry`. A complex-linear isometry
preserves complex BJ orthogonality, and the existing actual-image maximal
filter equivalence preserves both raw closures.

All implications here are independent of spectral multiplier recognition.
They include the zero algebra and make no canonical coefficient-carrier,
unit, order, or separability assumption.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The actual surjective complex-linear isometry is the BJ equivalence. -/
theorem exists_birkhoffJamesEquiv_of_nonempty_linearIsometryEquiv
    (he : Nonempty (A ≃ₗᵢ[ℂ] B)) :
    ∃ T : A ≃ B, ∀ x y : A,
      NormedSpace.BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
        NormedSpace.BirkhoffJamesOrthogonal ℂ x y := by
  obtain ⟨e⟩ := he
  exact ⟨e.toEquiv, fun x y => e.birkhoffJamesOrthogonal_map_iff x y⟩

/-- The same BJ bijection induces the actual-image filter equivalence;
the two closures are the raw closure operators, including their empty sets. -/
theorem exists_preservesClosures_of_exists_birkhoffJamesEquiv
    (hT : ∃ T : A ≃ B, ∀ x y : A,
      NormedSpace.BirkhoffJamesOrthogonal ℂ (T x) (T y) ↔
        NormedSpace.BirkhoffJamesOrthogonal ℂ x y) :
    ∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
      NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h := by
  obtain ⟨T, hBJ⟩ := hT
  exact ⟨NormedSpace.MaximalBirkhoffJamesFilter.equivOfBirkhoffJames T hBJ,
    NormedSpace.MaximalBirkhoffJamesFilter.preservesClosures_equivOfBirkhoffJames T hBJ⟩

/-- The algebraic Jordan star identities force a surjective complex-linear
isometry without adding continuity or a norm hypothesis. -/
theorem nonempty_linearIsometryEquiv_of_exists_linearEquiv_map_star_map_mul_add_mul
    (he : ∃ e : A ≃ₗ[ℂ] B,
      (∀ a, e (star a) = star (e a)) ∧
        (∀ a b, e (a * b + b * a) = e a * e b + e b * e a)) :
    Nonempty (A ≃ₗᵢ[ℂ] B) := by
  obtain ⟨e, hstar, hJordan⟩ := he
  exact ⟨e.toLinearIsometryEquivOfMapStarOfMapMulSelf hstar
    (e.toLinearMap.map_mul_self_of_map_mul_add_mul hJordan)⟩

/-- The Jordan star isomorphism itself, not a differently chosen map, is
a complex BJ equivalence. -/
theorem birkhoffJamesOrthogonal_map_iff_of_linearEquiv_map_star_map_mul_add_mul
    (e : A ≃ₗ[ℂ] B) (hstar : ∀ a, e (star a) = star (e a))
    (hJordan : ∀ a b, e (a * b + b * a) = e a * e b + e b * e a) (x y : A) :
    NormedSpace.BirkhoffJamesOrthogonal ℂ (e x) (e y) ↔
      NormedSpace.BirkhoffJamesOrthogonal ℂ x y :=
  (e.toLinearIsometryEquivOfMapStarOfMapMulSelf hstar
    (e.toLinearMap.map_mul_self_of_map_mul_add_mul hJordan)).birkhoffJamesOrthogonal_map_iff x y

/-- This entire implication uses no multiplier recognition or descent. -/
theorem exists_preservesClosures_of_exists_linearEquiv_map_star_map_mul_add_mul
    (he : ∃ e : A ≃ₗ[ℂ] B,
      (∀ a, e (star a) = star (e a)) ∧
        (∀ a b, e (a * b + b * a) = e a * e b + e b * e a)) :
    ∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ B,
      NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h := by
  obtain ⟨e, hstar, hJordan⟩ := he
  apply exists_preservesClosures_of_exists_birkhoffJamesEquiv
  exact ⟨e.toEquiv,
    birkhoffJamesOrthogonal_map_iff_of_linearEquiv_map_star_map_mul_add_mul e hstar hJordan⟩

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
