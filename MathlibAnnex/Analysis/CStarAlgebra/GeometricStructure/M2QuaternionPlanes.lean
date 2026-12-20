/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2BlochGraphs
import MathlibAnnex.Analysis.Quaternion.OrientedPlane

/-!
# Whole maximal filters and actual oriented quaternion planes

The complete existing maximal-filter coordinate equivalence is used, in both
directions. Simultaneous orthogonal rays become ordinary orientation reversal,
and the corresponding two-point closed sets are exactly the fibers of the
underlying real plane. Real projective quaternion points have actual incidence
stars, defined through membership in those subspaces.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization

/-- The entire actual maximal-filter carrier, as oriented real two-planes. -/
def filterQuaternionPlaneEquiv :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃ Quaternion.OrientedTwoPlane :=
  (((coordinateEquiv 2).symm.trans blochPairEquiv).trans
    Quaternion.OrientedTwoPlane.blochPairEquiv)

@[simp] theorem filterQuaternionPlaneEquiv_coordinate (p : RayPair 2) :
    filterQuaternionPlaneEquiv (coordinateEquiv 2 p) =
      Quaternion.OrientedTwoPlane.ofImaginaryPair
        (Quaternion.ImaginaryUnit.ofBlochSphere (bloch p.1),
         Quaternion.ImaginaryUnit.ofBlochSphere (bloch p.2)) := by
  simp only [filterQuaternionPlaneEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    blochPairEquiv, Quaternion.OrientedTwoPlane.blochPairEquiv,
    Quaternion.OrientedTwoPlane.imaginaryPairEquiv, Quaternion.ImaginaryUnit.blochSphereEquiv,
    Equiv.prodCongr_apply]
  rfl

theorem filterQuaternionPlaneEquiv_symm_apply (P : Quaternion.OrientedTwoPlane) :
    filterQuaternionPlaneEquiv.symm P =
      coordinateEquiv 2
        (rayOfBloch ((Quaternion.OrientedTwoPlane.coordinates P).1.toBlochSphere),
         rayOfBloch ((Quaternion.OrientedTwoPlane.coordinates P).2.toBlochSphere)) := rfl

theorem finrank_filterQuaternionPlane
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    Module.finrank ℝ (filterQuaternionPlaneEquiv U).toSubmodule = 2 :=
  Quaternion.OrientedTwoPlane.finrank_toSubmodule _

theorem filterQuaternionPlaneEquiv_simultaneousOrthogonal (p : RayPair 2) :
    filterQuaternionPlaneEquiv (coordinateEquiv 2 (simultaneousOrthogonal p)) =
      (filterQuaternionPlaneEquiv (coordinateEquiv 2 p)).reverse := by
  apply Quaternion.OrientedTwoPlane.imaginaryPairEquiv.symm.injective
  change Quaternion.OrientedTwoPlane.coordinates
      (filterQuaternionPlaneEquiv (coordinateEquiv 2 (simultaneousOrthogonal p))) =
    Quaternion.OrientedTwoPlane.coordinates
      (filterQuaternionPlaneEquiv (coordinateEquiv 2 p)).reverse
  simp only [filterQuaternionPlaneEquiv_coordinate,
    Quaternion.OrientedTwoPlane.coordinates_ofImaginaryPair,
    Quaternion.OrientedTwoPlane.coordinates_reverse, simultaneousOrthogonal_apply,
    bloch_orthogonalRay, Quaternion.ImaginaryUnit.ofBlochSphere_antipode]

theorem filterQuaternionPlaneEquiv_coordinateFilterMap_simultaneousOrthogonal
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterQuaternionPlaneEquiv (coordinateFilterMap 2 simultaneousOrthogonal U) =
      (filterQuaternionPlaneEquiv U).reverse := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  rw [coordinateFilterMap_apply]
  exact filterQuaternionPlaneEquiv_simultaneousOrthogonal p

/-- The ordinary plane fiber is exactly the existing orthogonal pair. -/
theorem filterQuaternionPlane_fiber
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    {V | (filterQuaternionPlaneEquiv V).toSubmodule =
        (filterQuaternionPlaneEquiv U).toSubmodule} =
      {U, coordinateFilterMap 2 simultaneousOrthogonal U} := by
  ext V
  rw [Set.mem_setOf_eq, eq_comm, Quaternion.OrientedTwoPlane.toSubmodule_eq_iff]
  rw [← filterQuaternionPlaneEquiv_coordinateFilterMap_simultaneousOrthogonal,
    filterQuaternionPlaneEquiv.injective.eq_iff, filterQuaternionPlaneEquiv.injective.eq_iff]
  rfl

theorem meetClosure_filterQuaternionPlane_fiber
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)
        {V | (filterQuaternionPlaneEquiv V).toSubmodule =
          (filterQuaternionPlaneEquiv U).toSubmodule} =
      {V | (filterQuaternionPlaneEquiv V).toSubmodule =
        (filterQuaternionPlaneEquiv U).toSubmodule} := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  rw [filterQuaternionPlane_fiber, coordinateFilterMap_apply]
  have h := image_coordinateMeetClosure 2 {p, simultaneousOrthogonal p}
  rw [coordinateMeetClosure_orthogonalPair, Set.image_insert_eq, Set.image_singleton] at h
  exact h.symm

/-- The star of an actual quaternion vector consists of all actual maximal
filters whose corresponding plane contains that vector. -/
def quaternionStar (q : ℍ) : Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :=
  {U | q ∈ (filterQuaternionPlaneEquiv U).toSubmodule}

theorem mem_quaternionStar_iff_conjugate (q : ℍ) (hq : q ≠ 0)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    U ∈ quaternionStar q ↔
      q⁻¹ * ((Quaternion.OrientedTwoPlane.coordinates (filterQuaternionPlaneEquiv U)).1 : ℍ) * q =
        ((Quaternion.OrientedTwoPlane.coordinates (filterQuaternionPlaneEquiv U)).2 : ℍ) :=
  Quaternion.OrientedTwoPlane.mem_toSubmodule_iff_conjugate _ hq

theorem quaternionStar_smul (q : ℍ) {c : ℝ} (hc : c ≠ 0) :
    quaternionStar (c • q) = quaternionStar q := by
  ext U
  change c • q ∈ (filterQuaternionPlaneEquiv U).toSubmodule ↔
    q ∈ (filterQuaternionPlaneEquiv U).toSubmodule
  constructor
  · intro h
    have hh := (filterQuaternionPlaneEquiv U).toSubmodule.smul_mem c⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
  · exact (filterQuaternionPlaneEquiv U).toSubmodule.smul_mem c

/-- Actual projective-point incidence, independent of the nonzero real
representative by a proved scale law. -/
def realProjectiveQuaternionStar : ℙ ℝ ℍ →
    Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :=
  Projectivization.lift (fun q => quaternionStar q.val) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro hc
      apply a.property
      simpa only [hc, zero_smul] using h
    rw [h, quaternionStar_smul _ hc])

@[simp] theorem realProjectiveQuaternionStar_mk (q : ℍ) (hq : q ≠ 0) :
    realProjectiveQuaternionStar (Projectivization.mk ℝ q hq) = quaternionStar q := rfl

theorem mem_realProjectiveQuaternionStar_iff (p : ℙ ℝ ℍ)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    U ∈ realProjectiveQuaternionStar p ↔
      p.submodule ≤ (filterQuaternionPlaneEquiv U).toSubmodule := by
  induction p using Projectivization.ind with
  | h q hq =>
    rw [realProjectiveQuaternionStar_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    rfl

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
