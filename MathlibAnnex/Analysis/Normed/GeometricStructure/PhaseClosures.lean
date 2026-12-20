/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.PhaseFilter
import MathlibAnnex.Order.Closure.Induced

/-!
# The two raw closures on the existing unit-scalar phase quotient

The existing quotient is transported through its actual scalar-cone
equivalence to maximal BJ filters. The two closures and the two directions
of equivalence use this same map and its literal inverse. No closure-space
empty-set axiom is imposed; in particular the complex one-dimensional
second closure retains its exceptional empty value.
-/

set_option autoImplicit false
noncomputable section

universe u v

namespace NormedSpace.MaximalUnitBallFace

section RCLike

variable (𝕜 : Type v) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- First raw closure on the existing phase quotient. -/
def quotientJoinClosure : ClosureOperator (Set (Quotient (unitScalarSetoid 𝕜 E))) :=
  ClosureOperator.induced (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E)
    (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E)

/-- Second raw closure on the existing phase quotient. Its empty value is
inherited, not changed by a closure-space conversion. -/
def quotientMeetClosure : ClosureOperator (Set (Quotient (unitScalarSetoid 𝕜 E))) :=
  ClosureOperator.induced (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E)
    (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E)

theorem isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_joinClosure :
    ClosureOperator.IsClosureEquiv (quotientJoinClosure 𝕜 E)
      (MaximalBirkhoffJamesFilter.joinClosure 𝕜 E)
      (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E) :=
  fun S => ClosureOperator.image_induced _ _
    (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E).surjective S

theorem isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_meetClosure :
    ClosureOperator.IsClosureEquiv (quotientMeetClosure 𝕜 E)
      (MaximalBirkhoffJamesFilter.meetClosure 𝕜 E)
      (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E) :=
  fun S => ClosureOperator.image_induced _ _
    (quotientEquivMaximalBirkhoffJamesFilter 𝕜 E).surjective S

end RCLike

section Complex

variable {A : Type u} {B : Type v}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [Nontrivial A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]

/-- The same phase-quotient equivalence preserves the two raw closures. -/
def QuotientPreservesClosures
    (e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B)) : Prop :=
  ClosureOperator.IsClosureEquiv (quotientJoinClosure ℂ A) (quotientJoinClosure ℂ B) e ∧
    ClosureOperator.IsClosureEquiv (quotientMeetClosure ℂ A) (quotientMeetClosure ℂ B) e

/-- Transport the specified maximal-filter map through the existing quotient
equivalences, without choosing representatives or a second filter map. -/
def quotientEquivOfMaximalBirkhoffJamesFilterEquiv
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B) :
    Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B) :=
  (quotientEquivMaximalBirkhoffJamesFilter ℂ A).trans
    (h.trans (quotientEquivMaximalBirkhoffJamesFilter ℂ B).symm)

@[simp]
theorem quotientEquivOfMaximalBirkhoffJamesFilterEquiv_apply
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (q : Quotient (unitScalarSetoid ℂ A)) :
    quotientEquivMaximalBirkhoffJamesFilter ℂ B
        (quotientEquivOfMaximalBirkhoffJamesFilterEquiv h q) =
      h (quotientEquivMaximalBirkhoffJamesFilter ℂ A q) := by
  simp only [quotientEquivOfMaximalBirkhoffJamesFilterEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]

@[simp]
theorem quotientEquivOfMaximalBirkhoffJamesFilterEquiv_symm_apply
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (q : Quotient (unitScalarSetoid ℂ B)) :
    quotientEquivMaximalBirkhoffJamesFilter ℂ A
        ((quotientEquivOfMaximalBirkhoffJamesFilterEquiv h).symm q) =
      h.symm (quotientEquivMaximalBirkhoffJamesFilter ℂ B q) := by
  simp only [quotientEquivOfMaximalBirkhoffJamesFilterEquiv, Equiv.symm_trans,
    Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem quotientPreservesClosures_quotientEquivOfMaximalBirkhoffJamesFilterEquiv
    (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
    (hh : MaximalBirkhoffJamesFilter.PreservesClosures h) :
    QuotientPreservesClosures (quotientEquivOfMaximalBirkhoffJamesFilterEquiv h) :=
  ⟨(isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_joinClosure ℂ A).trans
      (hh.1.trans
        (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_joinClosure ℂ B).symm),
    (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_meetClosure ℂ A).trans
      (hh.2.trans
        (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_meetClosure ℂ B).symm)⟩

/-- The inverse transport of an actual phase-quotient equivalence. -/
def maximalBirkhoffJamesFilterEquivOfQuotientEquiv
    (e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B)) :
    MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B :=
  (quotientEquivMaximalBirkhoffJamesFilter ℂ A).symm.trans
    (e.trans (quotientEquivMaximalBirkhoffJamesFilter ℂ B))

@[simp]
theorem maximalBirkhoffJamesFilterEquivOfQuotientEquiv_apply
    (e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B))
    (q : Quotient (unitScalarSetoid ℂ A)) :
    maximalBirkhoffJamesFilterEquivOfQuotientEquiv e
        (quotientEquivMaximalBirkhoffJamesFilter ℂ A q) =
      quotientEquivMaximalBirkhoffJamesFilter ℂ B (e q) := by
  simp only [maximalBirkhoffJamesFilterEquivOfQuotientEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

@[simp]
theorem maximalBirkhoffJamesFilterEquivOfQuotientEquiv_symm_apply
    (e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B))
    (q : Quotient (unitScalarSetoid ℂ B)) :
    (maximalBirkhoffJamesFilterEquivOfQuotientEquiv e).symm
        (quotientEquivMaximalBirkhoffJamesFilter ℂ B q) =
      quotientEquivMaximalBirkhoffJamesFilter ℂ A (e.symm q) := by
  simp only [maximalBirkhoffJamesFilterEquivOfQuotientEquiv, Equiv.symm_trans,
    Equiv.trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem preservesClosures_maximalBirkhoffJamesFilterEquivOfQuotientEquiv
    (e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B))
    (he : QuotientPreservesClosures e) :
    MaximalBirkhoffJamesFilter.PreservesClosures
      (maximalBirkhoffJamesFilterEquivOfQuotientEquiv e) :=
  ⟨(isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_joinClosure ℂ A).symm.trans
      (he.1.trans
        (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_joinClosure ℂ B)),
    (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_meetClosure ℂ A).symm.trans
      (he.2.trans
        (isClosureEquiv_quotientEquivMaximalBirkhoffJamesFilter_meetClosure ℂ B))⟩

/-- This identifies the phase-orbit form of the geometric invariant with
the maximal-filter form on the same carriers. -/
theorem exists_quotientPreservesClosures_iff :
    (∃ e : Quotient (unitScalarSetoid ℂ A) ≃ Quotient (unitScalarSetoid ℂ B),
      QuotientPreservesClosures e) ↔
    ∃ h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B,
      MaximalBirkhoffJamesFilter.PreservesClosures h := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨maximalBirkhoffJamesFilterEquivOfQuotientEquiv e,
      preservesClosures_maximalBirkhoffJamesFilterEquivOfQuotientEquiv e he⟩
  · rintro ⟨h, hh⟩
    exact ⟨quotientEquivOfMaximalBirkhoffJamesFilterEquiv h,
      quotientPreservesClosures_quotientEquivOfMaximalBirkhoffJamesFilterEquiv h hh⟩

/-- The existing complex one-dimensional raw empty exception survives
passage to actual phase orbits. -/
theorem quotientMeetClosure_empty_complex :
    quotientMeetClosure ℂ ℂ ∅ = Set.univ := by
  change (quotientEquivMaximalBirkhoffJamesFilter ℂ ℂ) ⁻¹'
    (MaximalBirkhoffJamesFilter.meetClosure ℂ ℂ
      ((quotientEquivMaximalBirkhoffJamesFilter ℂ ℂ) '' ∅)) = Set.univ
  rw [Set.image_empty, MaximalBirkhoffJamesFilter.meetClosure_empty_complex,
    Set.preimage_univ]

end Complex

end NormedSpace.MaximalUnitBallFace
