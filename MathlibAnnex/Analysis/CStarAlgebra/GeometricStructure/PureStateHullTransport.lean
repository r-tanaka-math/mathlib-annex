/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateTransport
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.LocalPureStateZero

/-!
# Zero-set images and two-sided hull transport for the same four maps

The local zero-set theorem is applied on the component of the particular
state. The reverse maps use the very same local realizations with `.symm`.
All four forward hull laws are proved before the inverse composition formulas
are used to obtain exact hull-family image equalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter
open scoped ComplexOrder LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
variable [Nontrivial A] [Nontrivial B]
variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

private theorem image_eq_of_mem_iff {X : Type*} {Y : Type*}
    (e : X ≃ Y) (S : Set X) (T : Set Y) (he : ∀ x, x ∈ S ↔ e x ∈ T) :
    e '' S = T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (he x).1 hx
  · intro y hy
    refine ⟨e.symm y, (he (e.symm y)).2 ?_, e.apply_symm_apply y⟩
    simpa only [e.apply_symm_apply] using hy

/-- The first actual pure-state zero-set image, with all elements of the
actual image-profile kernel intersection. -/
theorem image_zeroSet_leftPureStateEquiv (a : A) (ha : 0 ≤ a) :
    leftPureStateEquiv h hj d '' PureNonUnitalState.zeroSet a =
      ⋂ b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a, birkhoffJamesKernel ℂ (V : Set B)),
        PureNonUnitalState.zeroSet (star b * b) := by
  apply image_eq_of_mem_iff
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ := pureStateOfCoordinates_surjective omega
  rw [leftPureStateEquiv_coordinates]
  simpa only [Set.mem_iInter, PureNonUnitalState.mem_zeroSet, pureStateOfCoordinates] using
    (d q).rayPureState_eq_zero_iff_forall_leftRay_star_mul_self hj a ha p

/-- The second actual image uses `b b*`, not `b* b`. -/
theorem image_zeroSet_rightPureStateEquiv (a : A) (ha : 0 ≤ a) :
    rightPureStateEquiv h hj d '' PureNonUnitalState.zeroSet a =
      ⋂ b ∈ (⋂ V ∈ h '' kernelZeroProfile ℂ A a, birkhoffJamesKernel ℂ (V : Set B)),
        PureNonUnitalState.zeroSet (b * star b) := by
  apply image_eq_of_mem_iff
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ := pureStateOfCoordinates_surjective omega
  rw [rightPureStateEquiv_coordinates]
  simpa only [Set.mem_iInter, PureNonUnitalState.mem_zeroSet, pureStateOfCoordinates] using
    (d q).rayPureState_eq_zero_iff_forall_rightRay_mul_star_self hj a ha p

/-- The first compatible reverse map has its forward zero-set law from the
inverse of the same local data, without a new witness choice. -/
theorem image_zeroSet_leftReversePureStateEquiv (b : B) (hb : 0 ≤ b) :
    leftReversePureStateEquiv h hj d '' PureNonUnitalState.zeroSet b =
      ⋂ a ∈ (⋂ U ∈ h.symm '' kernelZeroProfile ℂ B b, birkhoffJamesKernel ℂ (U : Set A)),
        PureNonUnitalState.zeroSet (star a * a) := by
  apply image_eq_of_mem_iff
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ :=
    (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).surjective omega
  rw [leftReversePureStateEquiv_coordinates]
  simpa only [Set.mem_iInter, PureNonUnitalState.mem_zeroSet, pureStateOfCoordinates,
    reindexedPureStateCoordinatesEquiv_apply] using
    (d q).symm.rayPureState_eq_zero_iff_forall_leftRay_star_mul_self hj.symm b hb p

theorem image_zeroSet_rightReversePureStateEquiv (b : B) (hb : 0 ≤ b) :
    rightReversePureStateEquiv h hj d '' PureNonUnitalState.zeroSet b =
      ⋂ a ∈ (⋂ U ∈ h.symm '' kernelZeroProfile ℂ B b, birkhoffJamesKernel ℂ (U : Set A)),
        PureNonUnitalState.zeroSet (a * star a) := by
  apply image_eq_of_mem_iff
  intro omega
  obtain ⟨⟨q, p⟩, rfl⟩ :=
    (reindexedPureStateCoordinatesEquiv (coefficientComponentEquiv h hj)).surjective omega
  rw [rightReversePureStateEquiv_coordinates]
  simpa only [Set.mem_iInter, PureNonUnitalState.mem_zeroSet, pureStateOfCoordinates,
    reindexedPureStateCoordinatesEquiv_apply] using
    (d q).symm.rayPureState_eq_zero_iff_forall_rightRay_mul_star_self hj.symm b hb p

private theorem iInter_star_mul_self_zeroSet_mem_hullFamily
    {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (S : Set C) :
    (⋂ c ∈ S, PureNonUnitalState.zeroSet (star c * c)) ∈
      ClosedLeftIdeal.pureStateHullFamily (A := C) := by
  apply ClosedLeftIdeal.iInter_mem_pureStateHullFamily
  intro c
  apply ClosedLeftIdeal.iInter_mem_pureStateHullFamily
  intro _
  exact ClosedLeftIdeal.zeroSet_mem_pureStateHullFamily _ (star_mul_self_nonneg c)

private theorem iInter_mul_star_self_zeroSet_mem_hullFamily
    {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (S : Set C) :
    (⋂ c ∈ S, PureNonUnitalState.zeroSet (c * star c)) ∈
      ClosedLeftIdeal.pureStateHullFamily (A := C) := by
  apply ClosedLeftIdeal.iInter_mem_pureStateHullFamily
  intro c
  apply ClosedLeftIdeal.iInter_mem_pureStateHullFamily
  intro _
  exact ClosedLeftIdeal.zeroSet_mem_pureStateHullFamily _
    (by simpa only [star_star] using star_mul_self_nonneg (star c))

/-- All four forward hull laws follow from proved zero-set images and actual
closed-left-ideal hull intersections. -/
theorem pureStateEquivs_mapsTo_hullFamily :
    Set.MapsTo (Set.image (leftPureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) (ClosedLeftIdeal.pureStateHullFamily (A := B)) ∧
    Set.MapsTo (Set.image (rightPureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) (ClosedLeftIdeal.pureStateHullFamily (A := B)) ∧
    Set.MapsTo (Set.image (leftReversePureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := B)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) ∧
    Set.MapsTo (Set.image (rightReversePureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := B)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z hZ
    apply ClosedLeftIdeal.image_mem_pureStateHullFamily_of_image_zeroSet _ _ hZ
    intro a ha
    rw [image_zeroSet_leftPureStateEquiv h hj d a ha]
    exact iInter_star_mul_self_zeroSet_mem_hullFamily _
  · intro Z hZ
    apply ClosedLeftIdeal.image_mem_pureStateHullFamily_of_image_zeroSet _ _ hZ
    intro a ha
    rw [image_zeroSet_rightPureStateEquiv h hj d a ha]
    exact iInter_mul_star_self_zeroSet_mem_hullFamily _
  · intro Z hZ
    apply ClosedLeftIdeal.image_mem_pureStateHullFamily_of_image_zeroSet _ _ hZ
    intro b hb
    rw [image_zeroSet_leftReversePureStateEquiv h hj d b hb]
    exact iInter_star_mul_self_zeroSet_mem_hullFamily _
  · intro Z hZ
    apply ClosedLeftIdeal.image_mem_pureStateHullFamily_of_image_zeroSet _ _ hZ
    intro b hb
    rw [image_zeroSet_rightReversePureStateEquiv h hj d b hb]
    exact iInter_mul_star_self_zeroSet_mem_hullFamily _

/-- Exact hull-family transport by the actual `F` and `G`. Inverse
preservation is proved by the same four-map compositions, with no clopen
condition on the swapped components. -/
theorem pureStateEquivs_image_hullFamily :
    Set.image (Set.image (leftPureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) ∧
    Set.image (Set.image (rightPureStateEquiv h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) := by
  obtain ⟨hF, hG, hH, hK⟩ := pureStateEquivs_mapsTo_hullFamily h hj d
  have hP : Set.MapsTo (Set.image (leftPureStateComposite h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
    intro S hS
    simpa only [leftPureStateComposite, Equiv.coe_trans, Function.comp_def, Set.image_image] using hH (hF hS)
  have hQ : Set.MapsTo (Set.image (rightPureStateComposite h hj d))
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
    intro S hS
    simpa only [rightPureStateComposite, Equiv.coe_trans, Function.comp_def, Set.image_image] using hK (hG hS)
  have hFinv : Set.MapsTo (Set.image (leftPureStateEquiv h hj d).symm)
      (ClosedLeftIdeal.pureStateHullFamily (A := B)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
    intro S hS
    rw [leftPureStateEquiv_symm_eq]
    simpa only [Equiv.coe_trans, Function.comp_def, Set.image_image] using hQ (hH hS)
  have hGinv : Set.MapsTo (Set.image (rightPureStateEquiv h hj d).symm)
      (ClosedLeftIdeal.pureStateHullFamily (A := B)) (ClosedLeftIdeal.pureStateHullFamily (A := A)) := by
    intro S hS
    rw [rightPureStateEquiv_symm_eq]
    simpa only [Equiv.coe_trans, Function.comp_def, Set.image_image] using hP (hK hS)
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨S, hS, rfl⟩
      exact hF hS
    · intro S hS
      refine ⟨(leftPureStateEquiv h hj d).symm '' S, hFinv hS, ?_⟩
      ext omega
      simp only [Set.mem_image]
      constructor
      · rintro ⟨psi, ⟨tau, htau, rfl⟩, heq⟩
        have hto : tau = omega := by simpa only [Equiv.apply_symm_apply] using heq
        exact hto ▸ htau
      · intro homega
        exact ⟨(leftPureStateEquiv h hj d).symm omega, ⟨omega, homega, rfl⟩,
          (leftPureStateEquiv h hj d).apply_symm_apply omega⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨S, hS, rfl⟩
      exact hG hS
    · intro S hS
      refine ⟨(rightPureStateEquiv h hj d).symm '' S, hGinv hS, ?_⟩
      ext omega
      simp only [Set.mem_image]
      constructor
      · rintro ⟨psi, ⟨tau, htau, rfl⟩, heq⟩
        have hto : tau = omega := by simpa only [Equiv.apply_symm_apply] using heq
        exact hto ▸ htau
      · intro homega
        exact ⟨(rightPureStateEquiv h hj d).symm omega, ⟨omega, homega, rfl⟩,
          (rightPureStateEquiv h hj d).apply_symm_apply omega⟩

/-- The full original hypotheses supply the data of the exact hull theorem. -/
theorem pureStateEquivPairOfPreservesClosures_image_hullFamily
    (hh : PreservesClosures h) :
    Set.image (Set.image (pureStateEquivPairOfPreservesClosures h hh).1)
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) ∧
    Set.image (Set.image (pureStateEquivPairOfPreservesClosures h hh).2)
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) :=
  pureStateEquivs_image_hullFamily h hh.1 (coefficientComponentLocalImplementation h hh)

/-- The reduced entrance also supplies actual two-sided hull transport. Its
conclusion concerns pure-state hulls, not a general lifting of the given `h`. -/
theorem pureStateEquivPairOfPairDegeneracy_image_hullFamily
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    Set.image (Set.image (pureStateEquivPairOfPairDegeneracy h hj hdeg).1)
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) ∧
    Set.image (Set.image (pureStateEquivPairOfPairDegeneracy h hj hdeg).2)
      (ClosedLeftIdeal.pureStateHullFamily (A := A)) = ClosedLeftIdeal.pureStateHullFamily (A := B) :=
  pureStateEquivs_image_hullFamily h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
