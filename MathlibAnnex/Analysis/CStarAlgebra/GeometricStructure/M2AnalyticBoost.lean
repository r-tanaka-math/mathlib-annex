/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2BoostClosures
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochAnalyticAtlas

/-!
# The same maximal-filter boost in native analytic sphere coordinates

The coordinate equivalence is onto the entire actual maximal-filter carrier.
The full raw-closure statements and the native analytic diffeomorphism are
assembled for one and the same map and its actual inverse.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization.BlochSphere

/-- Whole actual maximal filters to the native stereographic sphere product. -/
def filterNativeSphereEquiv :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃ NativeSpherePair :=
  ((coordinateEquiv 2).symm.trans blochPairEquiv).trans nativePairEquiv

theorem filterNativeSphereEquiv_boost (t : ℝ)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterNativeSphereEquiv (boostFilterEquiv t U) =
      nativeBoostDiffeomorph t (filterNativeSphereEquiv U) := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective U
  simp only [boostFilterEquiv_apply, filterNativeSphereEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, nativeBoostDiffeomorph_apply,
    nativeBoostEquiv_nativePairEquiv, blochPairEquiv_boostRayEquiv]

theorem filterNativeSphereEquiv_boost_symm (t : ℝ)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterNativeSphereEquiv ((boostFilterEquiv t).symm U) =
      (nativeBoostDiffeomorph t).symm (filterNativeSphereEquiv U) := by
  rw [boostFilterEquiv_symm_apply, nativeBoostDiffeomorph_symm_apply,
    filterNativeSphereEquiv_boost]

/-- The prescribed actual h has a native analytic realization, both inverse
identities, and preserves the entire second closure while failing the first.
The sphere charts are Mathlib's intrinsic analytic stereographic charts. -/
theorem analytic_boost_raw_closure_independence {t : ℝ} (ht : t ≠ 0) :
    ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      (∀ U, filterNativeSphereEquiv (boostFilterEquiv t U) =
        nativeBoostDiffeomorph t (filterNativeSphereEquiv U)) ∧
      (∀ U, filterNativeSphereEquiv ((boostFilterEquiv t).symm U) =
        (nativeBoostDiffeomorph t).symm (filterNativeSphereEquiv U)) :=
  ⟨isClosureEquiv_meetClosure_boostFilterEquiv t,
    not_isClosureEquiv_joinClosure_boostFilterEquiv ht,
    filterNativeSphereEquiv_boost t, filterNativeSphereEquiv_boost_symm t⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
