/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedIdealEquiv
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateHullTransport
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductProjection

/-!
# The same Jordan map transports the actual q-closed family

The existing hull family is identified with actual q-closed lower-ray
sections. The same first local implementer acts on the operators and rays.
Projection uniqueness then proves q-closedness in both directions, without
changing the meaning of q-closedness or assuming any multiplier descent.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Among actual projections, a lower-ray section is an original ideal
hull exactly when the projection has an actual closed bidual lift. -/
theorem isQClosedProjection_iff_section_mem_hullFamily
    (P : CoefficientOperatorProduct A) (hP : IsStarProjection P) :
    IsQClosedProjection P ↔
      pureStateProjectionSection P ∈ ClosedLeftIdeal.pureStateHullFamily (A := A) := by
  rw [← image_pureStateProjectionSection_qClosedProjections]
  constructor
  · intro hp
    exact ⟨P, hp, rfl⟩
  · rintro ⟨Q, hQ, hQP⟩
    have heq : Q = P := by
      apply eq_of_forall_coefficientRayProjection_le_iff hQ.isStarProjection hP
      intro i r
      simpa only [pureStateOfCoordinates_mem_projectionSection] using
        (Set.ext_iff.mp hQP (pureStateOfCoordinates ⟨i, r⟩))
    exact heq ▸ hQ

variable {B : Type v} [NonUnitalCStarAlgebra B] [Nontrivial B]
variable [PartialOrder B] [StarOrderedRing B]
variable (h : NormedSpace.MaximalBirkhoffJamesFilter ℂ A ≃
  NormedSpace.MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A)
  (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem isStarProjection_coefficientProductJordanEquiv_iff (P : CoefficientOperatorProduct A) :
    IsStarProjection (coefficientProductJordanEquiv h hj d P) ↔ IsStarProjection P :=
  OperatorBoundedProduct.isStarProjection_jordanEquiv_iff _ _ P

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem isStarProjection_coefficientProductJordanEquiv_symm_iff (Q : CoefficientOperatorProduct B) :
    IsStarProjection ((coefficientProductJordanEquiv h hj d).symm Q) ↔ IsStarProjection Q :=
  OperatorBoundedProduct.isStarProjection_jordanEquiv_symm_iff _ _ Q

/-- The lower test uses the same `F`, the same component permutation and
the same first unitary or antiunitary, even in a swapped component. -/
theorem leftPureStateEquiv_mem_projectionSection_iff
    (P : CoefficientOperatorProduct A) (omega : PureNonUnitalState A) :
    leftPureStateEquiv h hj d omega ∈
      pureStateProjectionSection (coefficientProductJordanEquiv h hj d P) ↔
        omega ∈ pureStateProjectionSection P := by
  obtain ⟨⟨q, p⟩, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
  have he := leftPureStateEquiv_coordinates h hj d q p
  have hmem := congrArg (fun x => x ∈ pureStateProjectionSection
    (coefficientProductJordanEquiv h hj d P)) he
  have hb := pureStateOfCoordinates_mem_projectionSection (A := B)
    (coefficientProductJordanEquiv h hj d P)
    ⟨coefficientComponentEquiv h hj q, (d q).leftRayEquiv p⟩
  have ha := pureStateOfCoordinates_mem_projectionSection (A := A) P ⟨q, p⟩
  have hle := congrArg₂ (· ≤ ·)
    (operatorJordan_leftImplementer_rankOneProjection h hj d q p).symm
    (coefficientProductJordanEquiv_apply_apply h hj d P q)
  have hiff := LinearIsometryEquiv.operatorJordan_le_iff
    (d q).leftImplementer p.rankOneProjection (P q)
  exact (iff_of_eq hmem).trans (hb.trans ((iff_of_eq hle).trans (hiff.trans ha.symm)))

theorem image_projectionSection_leftPureStateEquiv (P : CoefficientOperatorProduct A) :
    leftPureStateEquiv h hj d '' pureStateProjectionSection P =
      pureStateProjectionSection (coefficientProductJordanEquiv h hj d P) := by
  ext tau
  obtain ⟨omega, rfl⟩ := (leftPureStateEquiv h hj d).surjective tau
  rw [leftPureStateEquiv_mem_projectionSection_iff]
  constructor
  · rintro ⟨psi, hpsi, he⟩
    exact (leftPureStateEquiv h hj d).injective he ▸ hpsi
  · intro homega
    exact ⟨omega, homega, rfl⟩

/-- The inverse section formula refers literally to `.symm` of both
previous maps; it does not select a new reverse realization. -/
theorem image_projectionSection_leftPureStateEquiv_symm (Q : CoefficientOperatorProduct B) :
    (leftPureStateEquiv h hj d).symm '' pureStateProjectionSection Q =
      pureStateProjectionSection ((coefficientProductJordanEquiv h hj d).symm Q) := by
  have he := image_projectionSection_leftPureStateEquiv h hj d
    ((coefficientProductJordanEquiv h hj d).symm Q)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [← he]
  ext omega
  constructor
  · rintro ⟨tau, ⟨psi, hpsi, rfl⟩, hto⟩
    have heq : psi = omega := by simpa only [Equiv.symm_apply_apply] using hto
    exact heq ▸ hpsi
  · intro homega
    exact ⟨leftPureStateEquiv h hj d omega, ⟨omega, homega, rfl⟩,
      (leftPureStateEquiv h hj d).symm_apply_apply omega⟩

/-- Exact membership in the whole hull family, not just preservation on
one selected hull. Injectivity of the same `F` proves reflection. -/
theorem image_mem_hullFamily_leftPureStateEquiv_iff (S : Set (PureNonUnitalState A)) :
    leftPureStateEquiv h hj d '' S ∈ ClosedLeftIdeal.pureStateHullFamily (A := B) ↔
      S ∈ ClosedLeftIdeal.pureStateHullFamily (A := A) := by
  rw [← (pureStateEquivs_image_hullFamily h hj d).1]
  constructor
  · rintro ⟨T, hT, he⟩
    have hTS : T = S := by
      ext omega
      constructor
      · intro homega
        have hm : leftPureStateEquiv h hj d omega ∈ leftPureStateEquiv h hj d '' S :=
          he ▸ ⟨omega, homega, rfl⟩
        obtain ⟨psi, hpsi, heq⟩ := hm
        exact (leftPureStateEquiv h hj d).injective heq ▸ hpsi
      · intro homega
        have hm : leftPureStateEquiv h hj d omega ∈ leftPureStateEquiv h hj d '' T :=
          he.symm ▸ ⟨omega, homega, rfl⟩
        obtain ⟨psi, hpsi, heq⟩ := hm
        exact (leftPureStateEquiv h hj d).injective heq ▸ hpsi
    exact hTS ▸ hT
  · intro hS
    exact ⟨S, hS, rfl⟩

/-- Both directions use the original Akemann-image predicate. -/
theorem isQClosedProjection_coefficientProductJordanEquiv_iff
    (P : CoefficientOperatorProduct A) :
    IsQClosedProjection (coefficientProductJordanEquiv h hj d P) ↔ IsQClosedProjection P := by
  by_cases hp : IsStarProjection P
  · rw [isQClosedProjection_iff_section_mem_hullFamily _
      ((isStarProjection_coefficientProductJordanEquiv_iff h hj d P).mpr hp),
      isQClosedProjection_iff_section_mem_hullFamily P hp,
      ← image_projectionSection_leftPureStateEquiv,
      image_mem_hullFamily_leftPureStateEquiv_iff]
  · constructor
    · intro hq
      exact (hp ((isStarProjection_coefficientProductJordanEquiv_iff h hj d P).mp
        hq.isStarProjection)).elim
    · intro hq
      exact (hp hq.isStarProjection).elim

theorem isQClosedProjection_coefficientProductJordanEquiv_symm_iff
    (Q : CoefficientOperatorProduct B) :
    IsQClosedProjection ((coefficientProductJordanEquiv h hj d).symm Q) ↔ IsQClosedProjection Q := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (isQClosedProjection_coefficientProductJordanEquiv_iff h hj d
      ((coefficientProductJordanEquiv h hj d).symm Q)).symm

/-- Actual image equality for the whole q-closed family. -/
theorem image_qClosedProjections_coefficientProductJordanEquiv :
    coefficientProductJordanEquiv h hj d '' qClosedProjections A = qClosedProjections B := by
  apply Set.ext
  intro Q
  constructor
  · rintro ⟨P, hp, rfl⟩
    exact (isQClosedProjection_coefficientProductJordanEquiv_iff h hj d P).mpr hp
  · intro hQ
    exact ⟨(coefficientProductJordanEquiv h hj d).symm Q,
      (isQClosedProjection_coefficientProductJordanEquiv_symm_iff h hj d Q).mpr hQ,
      (coefficientProductJordanEquiv h hj d).apply_symm_apply Q⟩

theorem image_qClosedProjections_coefficientProductJordanEquiv_symm :
    (coefficientProductJordanEquiv h hj d).symm '' qClosedProjections B = qClosedProjections A := by
  apply Set.ext
  intro P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (isQClosedProjection_coefficientProductJordanEquiv_symm_iff h hj d Q).mpr hQ
  · intro hP
    exact ⟨coefficientProductJordanEquiv h hj d P,
      (isQClosedProjection_coefficientProductJordanEquiv_iff h hj d P).mpr hP,
      (coefficientProductJordanEquiv h hj d).symm_apply_apply P⟩

/-- Restriction uses the same actual operator map and its actual inverse. -/
def coefficientQClosedProjectionEquiv :
    {P : CoefficientOperatorProduct A // IsQClosedProjection P} ≃
      {Q : CoefficientOperatorProduct B // IsQClosedProjection Q} where
  toFun P := ⟨coefficientProductJordanEquiv h hj d P.val,
    (isQClosedProjection_coefficientProductJordanEquiv_iff h hj d P.val).mpr P.property⟩
  invFun Q := ⟨(coefficientProductJordanEquiv h hj d).symm Q.val,
    (isQClosedProjection_coefficientProductJordanEquiv_symm_iff h hj d Q.val).mpr Q.property⟩
  left_inv P := Subtype.ext ((coefficientProductJordanEquiv h hj d).symm_apply_apply P.val)
  right_inv Q := Subtype.ext ((coefficientProductJordanEquiv h hj d).apply_symm_apply Q.val)

@[simp]
theorem coefficientQClosedProjectionEquiv_apply
    (P : {P : CoefficientOperatorProduct A // IsQClosedProjection P}) :
    (coefficientQClosedProjectionEquiv h hj d P).val =
      coefficientProductJordanEquiv h hj d P.val := rfl

@[simp]
theorem coefficientQClosedProjectionEquiv_symm_apply
    (Q : {Q : CoefficientOperatorProduct B // IsQClosedProjection Q}) :
    ((coefficientQClosedProjectionEquiv h hj d).symm Q).val =
      (coefficientProductJordanEquiv h hj d).symm Q.val := rfl

/-- Full hypotheses supply the local implementations in this statement. -/
theorem image_qClosedProjections_of_preservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    coefficientProductJordanEquivOfPreservesClosures h hh '' qClosedProjections A =
      qClosedProjections B :=
  image_qClosedProjections_coefficientProductJordanEquiv h hh.1
    (coefficientComponentLocalImplementation h hh)

/-- The reduced original entrance supplies this same family equality;
it does not claim a prescribed second-closure lifting. -/
theorem image_qClosedProjections_of_pairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    coefficientProductJordanEquiv h hj
      (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg) ''
        qClosedProjections A = qClosedProjections B :=
  image_qClosedProjections_coefficientProductJordanEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
