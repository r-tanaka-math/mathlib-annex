/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordan
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.RankOneProjection

/-!
# The same local implementer on actual rank-one projections

Unitary conjugation and antiunitary Jordan conjugation carry a ray's
orthogonal projection to the projection of the ray of that same map.
The inverse formulas use the actual inverse operator map and inverse
Hilbert-space map. No normal state or bidual identification is built into
the definition of these projections.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace LinearIsometryEquiv

universe u v
variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The two-sided unitary operator map sends the literal rank-one link to
the link with its output and input vectors transformed by the same two maps. -/
theorem operatorCongr_rankOne (U V : H ≃ₗᵢ[ℂ] K) (x y : H) :
    U.operatorCongr V (InnerProductSpace.rankOne ℂ x y) =
      InnerProductSpace.rankOne ℂ (V x) (U y) := by
  apply ContinuousLinearMap.ext
  intro z
  have hi : inner ℂ (U y) z = inner ℂ y (U.symm z) := by
    simpa only [U.apply_symm_apply] using U.inner_map_map y (U.symm z)
  simp only [operatorCongr_apply, InnerProductSpace.rankOne_apply, map_smul, hi]

/-- The antiunitary coefficient conjugation is the actual conjugation of
the inner-product coefficient, so no scalar parity is suppressed. -/
theorem operatorCongrConj_rankOne (U V : H ≃ₗᵢ⋆[ℂ] K) (x y : H) :
    U.operatorCongrConj V (InnerProductSpace.rankOne ℂ x y) =
      InnerProductSpace.rankOne ℂ (V x) (U y) := by
  apply ContinuousLinearMap.ext
  intro z
  have hi : inner ℂ (U y) z = star (inner ℂ y (U.symm z)) := by
    simpa only [U.apply_symm_apply] using U.inner_map_map_conj y (U.symm z)
  simp only [operatorCongrConj_apply, InnerProductSpace.rankOne_apply,
    map_smulₛₗ, starRingEnd_apply, hi]

/-- The adjoint in the complex-linear antiunitary Jordan map interchanges
the two vectors of a rank-one operator. -/
theorem operatorJordanConj_rankOne (U : H ≃ₗᵢ⋆[ℂ] K) (x y : H) :
    U.operatorJordanConj (InnerProductSpace.rankOne ℂ x y) =
      InnerProductSpace.rankOne ℂ (U y) (U x) := by
  change U.operatorCongrConj U (star (InnerProductSpace.rankOne ℂ x y)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    operatorCongrConj_rankOne]

/-- Literal unitary value on the same unit representative used by the ray
and pure-state coordinate maps. -/
theorem operatorCongr_rankOneProjection (U : H ≃ₗᵢ[ℂ] K) (p : ℙ ℂ H) :
    U.operatorCongr U p.rankOneProjection =
      (Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero)).rankOneProjection := by
  rw [Projectivization.rankOneProjection_mk_of_norm_eq_one _
    ((U.norm_map _).trans p.norm_unitRepresentative)]
  exact U.operatorCongr_rankOne U p.unitRepresentative p.unitRepresentative

/-- Literal antiunitary Jordan value, with the same first map `U` even in
applications whose original two-coordinate transformation is swapped. -/
theorem operatorJordanConj_rankOneProjection (U : H ≃ₗᵢ⋆[ℂ] K) (p : ℙ ℂ H) :
    U.operatorJordanConj p.rankOneProjection =
      (Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero)).rankOneProjection := by
  rw [Projectivization.rankOneProjection_mk_of_norm_eq_one _
    ((U.norm_map _).trans p.norm_unitRepresentative)]
  exact U.operatorJordanConj_rankOne p.unitRepresentative p.unitRepresentative

/-- The corresponding equality on the actual projective map. -/
theorem operatorCongr_rankOneProjection_map (U : H ≃ₗᵢ[ℂ] K) (p : ℙ ℂ H) :
    U.operatorCongr U p.rankOneProjection =
      (Projectivization.map U.toLinearEquiv.toLinearMap U.injective p).rankOneProjection := by
  have hp : Projectivization.map U.toLinearEquiv.toLinearMap U.injective p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
    simpa only [Projectivization.map_mk] using!
      congrArg (Projectivization.map U.toLinearEquiv.toLinearMap U.injective)
        p.mk_unitRepresentative.symm
  rw [hp]
  exact U.operatorCongr_rankOneProjection p

theorem operatorJordanConj_rankOneProjection_map (U : H ≃ₗᵢ⋆[ℂ] K) (p : ℙ ℂ H) :
    U.operatorJordanConj p.rankOneProjection =
      (Projectivization.map U.toLinearEquiv.toLinearMap U.injective p).rankOneProjection := by
  have hp : Projectivization.map U.toLinearEquiv.toLinearMap U.injective p =
      Projectivization.mk ℂ (U p.unitRepresentative)
        (by simpa only [map_zero] using U.injective.ne p.unitRepresentative_ne_zero) := by
    simpa only [Projectivization.map_mk] using!
      congrArg (Projectivization.map U.toLinearEquiv.toLinearMap U.injective)
        p.mk_unitRepresentative.symm
  rw [hp]
  exact U.operatorJordanConj_rankOneProjection p

/-- The literal inverse of unitary operator conjugation acts on the ray
by the actual inverse unitary. -/
theorem operatorCongr_symm_rankOneProjection (U : H ≃ₗᵢ[ℂ] K) (q : ℙ ℂ K) :
    (U.operatorCongr U).symm q.rankOneProjection =
      (Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective q).rankOneProjection := by
  rw [operatorCongr_symm]
  exact U.symm.operatorCongr_rankOneProjection_map q

/-- The literal inverse antiunitary Jordan map uses the same inverse
antiunitary; no independent Wigner witness is chosen. -/
theorem operatorJordanConj_symm_rankOneProjection (U : H ≃ₗᵢ⋆[ℂ] K) (q : ℙ ℂ K) :
    U.operatorJordanConj.symm q.rankOneProjection =
      (Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective q).rankOneProjection := by
  rw [operatorJordanConj_symm]
  exact U.symm.operatorJordanConj_rankOneProjection_map q

/-- Unitary conjugation has exactly the actual target ray projections as
the image of the source ray projections. -/
theorem image_range_rankOneProjection_operatorCongr (U : H ≃ₗᵢ[ℂ] K) :
    U.operatorCongr U '' Set.range (Projectivization.rankOneProjection (H := H)) =
      Set.range (Projectivization.rankOneProjection (H := K)) := by
  apply Set.ext
  intro Y
  constructor
  · rintro ⟨X, ⟨p, rfl⟩, rfl⟩
    exact ⟨Projectivization.map U.toLinearEquiv.toLinearMap U.injective p,
      (U.operatorCongr_rankOneProjection_map p).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(U.operatorCongr U).symm q.rankOneProjection, ?_,
      (U.operatorCongr U).apply_symm_apply q.rankOneProjection⟩
    exact ⟨Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective q,
      (U.operatorCongr_symm_rankOneProjection q).symm⟩

/-- The same exact image statement for antiunitary Jordan conjugation. -/
theorem image_range_rankOneProjection_operatorJordanConj (U : H ≃ₗᵢ⋆[ℂ] K) :
    U.operatorJordanConj '' Set.range (Projectivization.rankOneProjection (H := H)) =
      Set.range (Projectivization.rankOneProjection (H := K)) := by
  apply Set.ext
  intro Y
  constructor
  · rintro ⟨X, ⟨p, rfl⟩, rfl⟩
    exact ⟨Projectivization.map U.toLinearEquiv.toLinearMap U.injective p,
      (U.operatorJordanConj_rankOneProjection_map p).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨U.operatorJordanConj.symm q.rankOneProjection, ?_,
      U.operatorJordanConj.apply_symm_apply q.rankOneProjection⟩
    exact ⟨Projectivization.map U.symm.toLinearEquiv.toLinearMap U.symm.injective q,
      (U.operatorJordanConj_symm_rankOneProjection q).symm⟩

end LinearIsometryEquiv
