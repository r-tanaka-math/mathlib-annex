/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NaturalProjectiveAction
import MathlibAnnex.Analysis.Quaternion.OrientedPlaneManifold

/-!
# Actual M₂ maximal filters and the ordinary analytic oriented Grassmannian

The whole existing maximal-filter coordinate equivalence is retained. Its
ordinary oriented-plane value is exactly the value of the analytic
Grassmannian diffeomorphism on the existing native sphere coordinates, and
the same inverse identity is proved. The natural real-linear maximal-filter
action and its actual inverse match the ordinary Grassmannian analytic
action. No replacement maximal-filter carrier or extra topology assumption
is introduced.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Quaternion Projectivization.BlochSphere

theorem nativeOrientedPlaneDiffeomorph_filterNativeSphereEquiv
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    nativeOrientedPlaneDiffeomorph (filterNativeSphereEquiv F) =
      filterQuaternionPlaneEquiv F :=
  nativeOrientedPlaneEquiv_filterNativeSphereEquiv F

theorem nativeOrientedPlaneDiffeomorph_symm_filterQuaternionPlaneEquiv
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    nativeOrientedPlaneDiffeomorph.symm (filterQuaternionPlaneEquiv F) =
      filterNativeSphereEquiv F := by
  rw [← nativeOrientedPlaneDiffeomorph_filterNativeSphereEquiv,
    Diffeomorph.symm_apply_apply]

theorem filterNativeSphereEquiv_filterQuaternionPlaneEquiv_symm
    (P : OrientedTwoPlane) :
    filterNativeSphereEquiv (filterQuaternionPlaneEquiv.symm P) =
      nativeOrientedPlaneDiffeomorph.symm P := by
  apply nativeOrientedPlaneDiffeomorph.injective
  change nativeOrientedPlaneDiffeomorph (filterNativeSphereEquiv (filterQuaternionPlaneEquiv.symm P)) =
    nativeOrientedPlaneDiffeomorph (nativeOrientedPlaneDiffeomorph.symm P)
  rw [nativeOrientedPlaneDiffeomorph_filterNativeSphereEquiv,
    Equiv.apply_symm_apply, Diffeomorph.apply_symm_apply]

theorem filterQuaternionPlaneEquiv_filterPlaneLinearDiffeomorph
    (U : ℍ ≃ₗ[ℝ] ℍ) (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterQuaternionPlaneEquiv (filterPlaneLinearEquiv U F) =
      OrientedTwoPlane.mapLinearDiffeomorph U (filterQuaternionPlaneEquiv F) := by
  rw [OrientedTwoPlane.mapLinearDiffeomorph_apply,
    filterQuaternionPlaneEquiv_filterPlaneLinearEquiv]

theorem filterQuaternionPlaneEquiv_filterPlaneLinearDiffeomorph_symm
    (U : ℍ ≃ₗ[ℝ] ℍ) (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterQuaternionPlaneEquiv ((filterPlaneLinearEquiv U).symm F) =
      (OrientedTwoPlane.mapLinearDiffeomorph U).symm (filterQuaternionPlaneEquiv F) := by
  rw [filterPlaneLinearEquiv_symm,
    OrientedTwoPlane.mapLinearDiffeomorph_symm_apply,
    filterQuaternionPlaneEquiv_filterPlaneLinearEquiv]

/-- The original whole-carrier identification, its actual inverse, and the
ordinary graph atlas all refer to the same oriented-plane realization. -/
theorem m2_filter_ordinary_oriented_grassmannian :
    (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      nativeOrientedPlaneDiffeomorph (filterNativeSphereEquiv F) =
        filterQuaternionPlaneEquiv F) ∧
    (∀ P : OrientedTwoPlane,
      filterNativeSphereEquiv (filterQuaternionPlaneEquiv.symm P) =
        nativeOrientedPlaneDiffeomorph.symm P) ∧
    (∀ B : OrthonormalBasis (Fin 4) ℝ ℍ,
      orientedPlaneGraphChart B ∈
        IsManifold.maximalAtlas ((𝓡 2).prod (𝓡 2)) ω OrientedTwoPlane) ∧
    (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      Module.finrank ℝ (filterQuaternionPlaneEquiv F).toSubmodule = 2) :=
  ⟨nativeOrientedPlaneDiffeomorph_filterNativeSphereEquiv,
    filterNativeSphereEquiv_filterQuaternionPlaneEquiv_symm,
    orientedPlaneGraphChart_mem_maximalAtlas, finrank_filterQuaternionPlane⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
