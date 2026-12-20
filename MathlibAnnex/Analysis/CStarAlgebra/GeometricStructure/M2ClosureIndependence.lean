/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2AffineBoost
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2WeightedIndependence

/-!
# Both closure noninclusions, with the analytic second witness

The first witness is the existing weighted-left action. The second is the
boost at parameter one, with its native analytic diffeomorphism and the same
inverse. Every closure assertion concerns the whole existing MF carrier.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization.BlochSphere

/-- The two raw-closure automorphism conditions are independent; the second
noninclusion is realized by a genuine analytic diffeomorphism of the usual
native sphere-product coordinates, with its actual inverse. -/
theorem two_raw_closure_automorphism_conditions_independent_analytic :
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) h ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) ∧
    (∃ h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
        NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
      ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) h ∧
      ∃ d : NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ NativeSpherePair,
        (∀ U, filterNativeSphereEquiv (h U) = d (filterNativeSphereEquiv U)) ∧
        (∀ U, filterNativeSphereEquiv (h.symm U) = d.symm (filterNativeSphereEquiv U))) := by
  refine ⟨⟨weightedFilterMap, weightedFilterMap_preserves_joinClosure,
    weightedFilterMap_not_preserves_meetClosure⟩, ?_⟩
  refine ⟨boostFilterEquiv 1, isClosureEquiv_meetClosure_boostFilterEquiv 1,
    not_isClosureEquiv_joinClosure_boostFilterEquiv (by norm_num), nativeBoostDiffeomorph 1,
    filterNativeSphereEquiv_boost 1, filterNativeSphereEquiv_boost_symm 1⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
