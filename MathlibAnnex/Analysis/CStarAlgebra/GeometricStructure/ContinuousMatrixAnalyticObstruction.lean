/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ContinuousMatrixObstruction
import MathlibAnnex.Analysis.Quaternion.ProjectiveUnitaryActionManifold

/-!
# The same reduced-invariant counterexample is real analytic

The whole existing maximal-filter carrier of C(PU(2),M₂) is identified with
ordinary RP³ × S² × S². RP³ has its nonzero-vector quotient topology and the
four usual real-affine manifold charts. S² is Mathlib's native sphere. Under
this actual identification the prescribed filter map and its actual inverse
are precisely the forward and inverse maps of the analytic diffeomorphism
constructed from quaternion matrix multiplication.

Thus the analytic clause and the four closure/lifting clauses refer to one
specified h. Analyticity is not inferred merely from an ambient formula.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix

open Quaternion Projectivization.BlochSphere

local instance : T2Space ProjectiveUnitaryPlane := projectiveUnitaryPlane_t2Space

def projectiveUnitaryFilterManifoldEquiv :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra ≃
      RealProjectiveSpherePair :=
  (coordinateEquiv (X := ProjectiveUnitaryPlane) 2).symm.trans
    (projectiveUnitaryRealProjectiveHomeomorph.toEquiv.prodCongr
      (nativeRayEquiv.prodCongr nativeRayEquiv))

@[simp] theorem projectiveUnitaryFilterManifoldEquiv_coefficientFilter
    (g : ProjectiveUnitaryPlane) (p q : ℙ ℂ (FiniteOperator.Hilbert 2)) :
    projectiveUnitaryFilterManifoldEquiv (coefficientFilter 2 (g, p, q)) =
      (projectiveUnitaryRealProjectiveHomeomorph g, nativeRayEquiv p, nativeRayEquiv q) := by
  simp only [projectiveUnitaryFilterManifoldEquiv, Equiv.trans_apply,
    coordinateEquiv_symm_apply_apply, Equiv.prodCongr_apply]
  rfl

@[simp] theorem projectiveUnitaryFilterManifoldEquiv_symm_apply
    (z : RealProjectiveSpherePair) :
    projectiveUnitaryFilterManifoldEquiv.symm z =
      coefficientFilter 2 (projectiveUnitaryRealProjectiveHomeomorph.symm z.1,
        nativeRayEquiv.symm z.2.1, nativeRayEquiv.symm z.2.2) := rfl

/-- Literal forward conjugacy for the one prescribed whole-carrier map. -/
theorem projectiveUnitaryFilterManifoldEquiv_apply_h
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra) :
    projectiveUnitaryFilterManifoldEquiv (projectiveUnitaryFilterEquiv F) =
      realProjectiveFieldDiffeomorph (projectiveUnitaryFilterManifoldEquiv F) := by
  obtain ⟨⟨g, p, q⟩, rfl⟩ := coefficientFilter_surjective 2 F
  rw [projectiveUnitaryFilterEquiv_coefficientFilter,
    projectiveUnitaryFilterManifoldEquiv_coefficientFilter,
    projectiveUnitaryFilterManifoldEquiv_coefficientFilter,
    realProjectiveFieldDiffeomorph_apply]
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  simp only [realProjectiveAction, Homeomorph.symm_apply_apply,
    nativeProjectiveAction_nativeRayEquiv]

/-- The inverse is the same h.symm and the inverse of the same diffeomorphism. -/
theorem projectiveUnitaryFilterManifoldEquiv_apply_h_symm
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra) :
    projectiveUnitaryFilterManifoldEquiv (projectiveUnitaryFilterEquiv.symm F) =
      realProjectiveFieldDiffeomorph.symm (projectiveUnitaryFilterManifoldEquiv F) := by
  apply realProjectiveFieldDiffeomorph.injective
  change realProjectiveFieldDiffeomorph
      (projectiveUnitaryFilterManifoldEquiv (projectiveUnitaryFilterEquiv.symm F)) =
    realProjectiveFieldDiffeomorph
      (realProjectiveFieldDiffeomorph.symm (projectiveUnitaryFilterManifoldEquiv F))
  rw [← projectiveUnitaryFilterManifoldEquiv_apply_h,
    Equiv.apply_symm_apply, Diffeomorph.apply_symm_apply]

/-- All original counterexample clauses, including an actual analytic
diffeomorphism and both exact conjugacies, use the prescribed h. -/
theorem projectiveUnitary_analytic_reduced_counterexample :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv ∧
    (∀ F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra,
      G ∈ (NormedSpace.MaximalBirkhoffJamesFilter.joinClosureSpace
        ℂ ProjectiveUnitaryMatrixAlgebra).component F →
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        {F, G} = Set.univ ↔
      NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra
        {projectiveUnitaryFilterEquiv F, projectiveUnitaryFilterEquiv G} = Set.univ)) ∧
    (¬ ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ ProjectiveUnitaryMatrixAlgebra)
      projectiveUnitaryFilterEquiv) ∧
    (¬ ∃ T : ProjectiveUnitaryMatrixAlgebra ≃ ProjectiveUnitaryMatrixAlgebra,
      NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting projectiveUnitaryFilterEquiv T) ∧
    (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra,
      projectiveUnitaryFilterManifoldEquiv (projectiveUnitaryFilterEquiv F) =
        realProjectiveFieldDiffeomorph (projectiveUnitaryFilterManifoldEquiv F)) ∧
    (∀ F : NormedSpace.MaximalBirkhoffJamesFilter ℂ ProjectiveUnitaryMatrixAlgebra,
      projectiveUnitaryFilterManifoldEquiv (projectiveUnitaryFilterEquiv.symm F) =
        realProjectiveFieldDiffeomorph.symm (projectiveUnitaryFilterManifoldEquiv F)) :=
  ⟨projectiveUnitary_reduced_counterexample.1,
    projectiveUnitary_reduced_counterexample.2.1,
    projectiveUnitary_reduced_counterexample.2.2.1,
    projectiveUnitary_reduced_counterexample.2.2.2,
    projectiveUnitaryFilterManifoldEquiv_apply_h,
    projectiveUnitaryFilterManifoldEquiv_apply_h_symm⟩

end MathlibAnnex.Analysis.CStarAlgebra.ContinuousMatrix
