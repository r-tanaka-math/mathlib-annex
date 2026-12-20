/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2BlochGraphs

/-!
# The hyperbolic boost preserves the entire raw second closure

The actual norming profiles are transported in both directions: zero gives the
whole set, rank-one witnesses give singletons, and the Bloch/unitary theorem
transports every full unitary graph. Thus the theorem concerns arbitrary input
families, including the empty family. The inverse is the original boost at the
negative parameter. Analytic manifold regularity is recorded separately.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem boostRayEquiv_realized_profiles (t : ℝ) (a : Algebra 2) :
    ∃ b : Algebra 2, normingProfile 2 b = boostRayEquiv t '' normingProfile 2 a := by
  rcases normingProfile_trichotomy a with h | ⟨p, hp⟩ | ⟨U, hU⟩
  · exact ⟨0, by rw [normingProfile_zero, h, Set.image_univ_of_surjective (boostRayEquiv t).surjective]⟩
  · exact ⟨rankOneWitness 2 (boostRayEquiv t p), by
      rw [normingProfile_rankOneWitness, hp, Set.image_singleton]⟩
  · obtain ⟨V, hV⟩ := boostRayEquiv_image_unitaryGraph t U
    exact ⟨V.toContinuousLinearMap, by rw [normingProfile_unitary, hU, hV]⟩

theorem boostRayEquiv_realized_profiles_reverse (t : ℝ) (b : Algebra 2) :
    ∃ a : Algebra 2, normingProfile 2 b = boostRayEquiv t '' normingProfile 2 a := by
  obtain ⟨a, ha⟩ := boostRayEquiv_realized_profiles (-t) b
  refine ⟨a, ?_⟩
  rw [ha, Set.image_image]
  have hinv : boostRayEquiv t ∘ boostRayEquiv (-t) = id := by
    funext p
    change boostRayEquiv t (boostRayEquiv (-t) p) = p
    rw [← boostRayEquiv_symm_apply, Equiv.apply_symm_apply]
  change normingProfile 2 b = (boostRayEquiv t ∘ boostRayEquiv (-t)) '' normingProfile 2 b
  rw [hinv, Set.image_id]

/-- Preservation for every subset of the actual ray-pair carrier. -/
theorem isClosureEquiv_coordinateMeetClosure_boostRayEquiv (t : ℝ) :
    ClosureOperator.IsClosureEquiv (coordinateMeetClosure 2) (coordinateMeetClosure 2)
      (boostRayEquiv t) :=
  isClosureEquiv_coordinateMeetClosure_of_profiles 2 (boostRayEquiv t)
    (boostRayEquiv_realized_profiles t) (boostRayEquiv_realized_profiles_reverse t)

/-- Preservation of the raw second closure on all actual maximal filters. -/
theorem isClosureEquiv_meetClosure_boostFilterEquiv (t : ℝ) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (boostFilterEquiv t) :=
  isClosureEquiv_meetClosure_coordinateFilterMap 2 (boostRayEquiv t)
    (isClosureEquiv_coordinateMeetClosure_boostRayEquiv t)

/-- The same one-parameter map, its actual inverse, full raw second-closure
preservation and first-closure failure. This endpoint makes no claim about a
projective manifold structure; that additional assertion is a separate theorem. -/
theorem boostFilterEquiv_closure_independence {t : ℝ} (ht : t ≠ 0) :
    ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      ∀ U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2),
        (boostFilterEquiv t).symm U = boostFilterEquiv (-t) U :=
  ⟨isClosureEquiv_meetClosure_boostFilterEquiv t,
    not_isClosureEquiv_joinClosure_boostFilterEquiv ht, boostFilterEquiv_symm_apply t⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
