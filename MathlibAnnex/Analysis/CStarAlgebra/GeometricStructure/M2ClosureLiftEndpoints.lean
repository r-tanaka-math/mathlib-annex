/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2HomogeneousFilterLift

/-!
# Boolean orbit choices and the exact actual-M₂ lifting biconditional

Arbitrary Boolean functions on the genuine antipodal two-point orbits give
involutions of the same actual maximal-filter carrier. The lifting converse
uses literal filter images, so the same prescribed equivalence occurs on
both sides of the final biconditional.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem independentOrbitSwap_image_orbit (S : Set OrthogonalPairOrbit) (p : RayPair 2) :
    independentOrbitSwap S '' {p, simultaneousOrthogonal p} =
      {p, simultaneousOrthogonal p} := by
  by_cases hp : orthogonalPairOrbit p ∈ S
  · simp [Set.image_insert_eq, Set.image_singleton, independentOrbitSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk, hp, -simultaneousOrthogonal_apply,
      orthogonalPairOrbit_simultaneousOrthogonal, simultaneousOrthogonal_involutive p,
      Set.pair_comm]
  · simp [Set.image_insert_eq, Set.image_singleton, independentOrbitSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk, hp, -simultaneousOrthogonal_apply,
      orthogonalPairOrbit_simultaneousOrthogonal]

def booleanOrbitSwap (ε : OrthogonalPairOrbit → Bool) : RayPair 2 ≃ RayPair 2 :=
  independentOrbitSwap {O | ε O = true}

def booleanOrbitFilterSwap (ε : OrthogonalPairOrbit → Bool) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  independentOrbitFilterSwap {O | ε O = true}

theorem booleanOrbitSwap_involutive (ε : OrthogonalPairOrbit → Bool) :
    Function.Involutive (booleanOrbitSwap ε) :=
  independentOrbitSwap_involutive _

theorem booleanOrbitSwap_image_orbit (ε : OrthogonalPairOrbit → Bool) (p : RayPair 2) :
    booleanOrbitSwap ε '' {p, simultaneousOrthogonal p} = {p, simultaneousOrthogonal p} :=
  independentOrbitSwap_image_orbit _ p

theorem booleanOrbitSwap_image_unitaryGraph (ε : OrthogonalPairOrbit → Bool)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) :
    booleanOrbitSwap ε '' unitaryGraph U = unitaryGraph U :=
  independentOrbitSwap_image_unitaryGraph _ U

theorem booleanOrbitFilterSwap_involutive (ε : OrthogonalPairOrbit → Bool) :
    Function.Involutive (booleanOrbitFilterSwap ε) :=
  independentOrbitFilterSwap_involutive _

theorem booleanOrbitFilterSwap_preserves_meetClosure (ε : OrthogonalPairOrbit → Bool) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (booleanOrbitFilterSwap ε) :=
  independentOrbitFilterSwap_preserves_meetClosure _

theorem meetEquiv_iff_exists_homogeneous_norm_preserving_filterLift
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h ↔
    ∃ T : Algebra 2 ≃ Algebra 2,
      (∀ c : ℂ, ∀ a, T (c • a) = c • T a) ∧ (∀ a, ‖T a‖ = ‖a‖) ∧
        NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h T := by
  constructor
  · exact exists_homogeneous_norm_preserving_filterLift_of_meetEquiv h
  · rintro ⟨T, hscalar, hnorm, himage⟩
    exact himage.isClosureEquiv_meetClosure

theorem homogeneousFilterLift_zero
    (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2))
    (hh : ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2)) h) :
    homogeneousFilterLift h hh 0 = 0 := by
  have h0 := (homogeneousFilterLift_properties h hh).1 0 0
  erw [zero_smul ℂ (0 : Algebra 2), zero_smul ℂ (homogeneousFilterLift h hh 0)] at h0
  exact h0

/-- An explicit same-carrier invariance predicate for a proposed closure
construction from the two-sorted membership structure with zero, complex
scalar multiplication, and individual norms. -/
def IsInvariantUnderNormedFilterIncidence
    (c : ClosureOperator
      (Set (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)))) : Prop :=
  ∀ (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) (T : Algebra 2 ≃ Algebra 2),
    T 0 = 0 → (∀ z : ℂ, ∀ a, T (z • a) = z • T a) →
    (∀ a, ‖T a‖ = ‖a‖) → NormedSpace.MaximalBirkhoffJamesFilter.IsFilterLifting h T →
      ClosureOperator.IsClosureEquiv c c h

theorem joinClosure_not_invariantUnderNormedFilterIncidence :
    ¬ IsInvariantUnderNormedFilterIncidence
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) := by
  intro hInvariant
  exact axisTransposition_not_preserves_joinClosure
    (hInvariant axisTransposition piecewiseDiagonalSwapEquiv piecewiseDiagonalSwap_zero
      piecewiseDiagonalSwap_smul norm_piecewiseDiagonalSwap piecewiseDiagonalSwap_isFilterLifting)

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
