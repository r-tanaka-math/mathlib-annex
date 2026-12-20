/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2QuaternionPlanes
import MathlibAnnex.Analysis.Quaternion.ConjugationRotation

/-!
# Quaternion projective stars are actual maximal-filter unitary graphs

Every nonzero quaternion is normalized inside the actual real subspace. Its
conjugation rotation is supplied by quaternion multiplication, then realized
by the existing actual unitary/Bloch equivalence. This gives equality of the
whole star and a whole unitary graph, hence raw second-closedness.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem exists_unitaryGraph_quaternionStar_of_norm_eq_one (q : ℍ) (hq : ‖q‖ = 1) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      quaternionStar q = coordinateEquiv 2 '' unitaryGraph U := by
  obtain ⟨U, hU, hUi⟩ := Quaternion.exists_unitary_conjugationRotation q hq
  refine ⟨U, ?_⟩
  have hp (p : RayPair 2) : coordinateEquiv 2 p ∈ quaternionStar q ↔ p ∈ unitaryGraph U := by
    change q ∈ (filterQuaternionPlaneEquiv (coordinateEquiv 2 p)).toSubmodule ↔ _
    rw [filterQuaternionPlaneEquiv_coordinate, Quaternion.OrientedTwoPlane.toSubmodule_ofImaginaryPair,
      Quaternion.mem_intertwiningPlane_iff_sphereGraph q hq]
    simp only [Quaternion.ImaginaryUnit.toBlochSphere_ofBlochSphere]
    rw [← hU]
    exact blochPairEquiv_mem_sphereGraph_iff U p
  ext F
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  constructor
  · intro h
    exact ⟨p, (hp p).mp h, rfl⟩
  · rintro ⟨r, hr, hpr⟩
    have heq := (coordinateEquiv 2).injective hpr
    subst r
    exact (hp p).mpr hr

/-- Every real projective point has an actual unitary graph as its full star. -/
theorem exists_unitaryGraph_quaternionStar (q : ℍ) (hq : q ≠ 0) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      quaternionStar q = coordinateEquiv 2 '' unitaryGraph U := by
  let c : ℝ := ‖q‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hq)
  have hn : ‖c • q‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  obtain ⟨U, hU⟩ := exists_unitaryGraph_quaternionStar_of_norm_eq_one (c • q) hn
  exact ⟨U, (quaternionStar_smul q hc).symm.trans hU⟩

theorem meetClosure_quaternionStar (q : ℍ) (hq : q ≠ 0) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2) (quaternionStar q) =
      quaternionStar q := by
  obtain ⟨U, hU⟩ := exists_unitaryGraph_quaternionStar q hq
  rw [hU]
  exact (image_coordinateMeetClosure 2 (unitaryGraph U)).symm.trans
    (congrArg (Set.image (coordinateEquiv 2)) (coordinateMeetClosure_unitaryGraph U))

theorem exists_unitaryGraph_realProjectiveQuaternionStar (p : Projectivization ℝ ℍ) :
    ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      realProjectiveQuaternionStar p = coordinateEquiv 2 '' unitaryGraph U := by
  induction p using Projectivization.ind with
  | h q hq => exact exists_unitaryGraph_quaternionStar q hq

theorem meetClosure_realProjectiveQuaternionStar (p : Projectivization ℝ ℍ) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
        (realProjectiveQuaternionStar p) = realProjectiveQuaternionStar p := by
  induction p using Projectivization.ind with
  | h q hq => exact meetClosure_quaternionStar q hq

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
