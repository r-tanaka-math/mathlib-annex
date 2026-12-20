/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientOperatorProduct
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.PureStateTransport
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordanProjection

/-!
# Actual pure-state ray projections and their transport

The projection has one literal rank-one coordinate and zero elsewhere in
the actual bounded operator product. Its left annihilator on the original
algebra is the state's actual null ideal. The Jordan map defined by the
first local implementer carries it to the projection of the same pure-state
map `F`, with the same literal inverse.

These are concrete projection and annihilator statements. The identification
with normal state supports in an atomic bidual, and the q-closed projection
classification of hulls, are not used as hypotheses or definitions here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped ENNReal LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]

/-- One actual rank-one coordinate, with zero in every other class. -/
def coefficientRayProjection (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) : CoefficientOperatorProduct A := by
  classical
  exact lp.single ∞ q p.rankOneProjection

@[simp]
theorem coefficientRayProjection_apply_self (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    coefficientRayProjection q p q = p.rankOneProjection := by
  classical
  simp [coefficientRayProjection, lp.coeFn_single]

theorem coefficientRayProjection_apply_of_ne (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) (r : CoefficientComponentIndex A) (hr : r ≠ q) :
    coefficientRayProjection q p r = 0 := by
  classical
  simp [coefficientRayProjection, lp.coeFn_single, hr]

theorem isStarProjection_coefficientRayProjection (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) : IsStarProjection (coefficientRayProjection q p) := by
  constructor
  · rw [isIdempotentElem_iff]
    apply lp.ext
    funext r
    by_cases hr : r = q
    · subst r
      simpa only [lp.infty_coeFn_mul, Pi.mul_apply, coefficientRayProjection_apply_self] using
        p.isStarProjection_rankOneProjection.isIdempotentElem.eq
    · simp only [lp.infty_coeFn_mul, Pi.mul_apply, coefficientRayProjection_apply_of_ne q p r hr,
        zero_mul]
  · rw [isSelfAdjoint_iff]
    apply lp.ext
    funext r
    by_cases hr : r = q
    · subst r
      simpa only [lp.star_apply, coefficientRayProjection_apply_self] using p.star_rankOneProjection
    · simp only [lp.star_apply, coefficientRayProjection_apply_of_ne q p r hr, star_zero]

theorem coefficientRayProjection_ne_zero (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) : coefficientRayProjection q p ≠ 0 := by
  intro h
  apply p.rankOneProjection_ne_zero
  simpa only [coefficientRayProjection_apply_self, lp.coeFn_zero, Pi.zero_apply] using
    congrArg (fun X : CoefficientOperatorProduct A => X q) h

/-- The coordinate and the ray are both recovered from the actual operator
family, rather than recorded as extra fields. -/
theorem coefficientRayProjection_injective :
    Function.Injective (fun p : PureStateCoordinates A => coefficientRayProjection p.1 p.2) := by
  rintro ⟨q, p⟩ ⟨r, t⟩ h
  have hqr : q = r := by
    by_contra hqr
    apply p.rankOneProjection_ne_zero
    have he := congrArg (fun X : CoefficientOperatorProduct A => X q) h
    simpa only [coefficientRayProjection_apply_self,
      coefficientRayProjection_apply_of_ne r t q hqr] using he
  cases hqr
  have hp : p = t := by
    apply Projectivization.rankOneProjection_injective
    simpa only [coefficientRayProjection_apply_self] using
      congrArg (fun X : CoefficientOperatorProduct A => X q) h
  cases hp
  rfl

/-- Left multiplication tests the actual input ray on its actual coordinate. -/
theorem mul_coefficientRayProjection_eq_zero_iff
    (X : CoefficientOperatorProduct A) (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    X * coefficientRayProjection q p = 0 ↔ X q p.unitRepresentative = 0 := by
  constructor
  · intro h
    apply (p.mul_rankOneProjection_eq_zero_iff (X q)).mp
    simpa only [lp.infty_coeFn_mul, Pi.mul_apply, coefficientRayProjection_apply_self,
      lp.coeFn_zero, Pi.zero_apply] using congrArg (fun Y : CoefficientOperatorProduct A => Y q) h
  · intro h
    apply lp.ext
    funext r
    by_cases hr : r = q
    · subst r
      simpa only [lp.infty_coeFn_mul, Pi.mul_apply, coefficientRayProjection_apply_self,
        lp.coeFn_zero, Pi.zero_apply] using (p.mul_rankOneProjection_eq_zero_iff (X q)).mpr h
    · simp only [lp.infty_coeFn_mul, Pi.mul_apply, coefficientRayProjection_apply_of_ne q p r hr,
        mul_zero, lp.coeFn_zero, Pi.zero_apply]

variable [PartialOrder A] [StarOrderedRing A]

/-- The concrete ray projection of an actual pure nonunital state. -/
def pureStateRayProjection (omega : PureNonUnitalState A) : CoefficientOperatorProduct A :=
  let p := (pureStateCoordinatesEquiv (A := A)).symm omega
  coefficientRayProjection p.1 p.2

@[simp]
theorem pureStateRayProjection_coordinates (q : CoefficientComponentIndex A)
    (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    pureStateRayProjection (pureStateOfCoordinates ⟨q, p⟩) = coefficientRayProjection q p := by
  unfold pureStateRayProjection
  rw [pureStateCoordinatesEquiv_symm_apply_apply]

theorem isStarProjection_pureStateRayProjection (omega : PureNonUnitalState A) :
    IsStarProjection (pureStateRayProjection omega) :=
  isStarProjection_coefficientRayProjection _ _

theorem pureStateRayProjection_ne_zero (omega : PureNonUnitalState A) :
    pureStateRayProjection omega ≠ 0 :=
  coefficientRayProjection_ne_zero _ _

theorem pureStateRayProjection_injective :
    Function.Injective (pureStateRayProjection (A := A)) := by
  intro omega tau h
  apply (pureStateCoordinatesEquiv (A := A)).symm.injective
  exact coefficientRayProjection_injective h

/-- This is the actual nonunital left-ideal direction: multiplication by
the state projection is on the right of the original algebra element. -/
theorem coefficientProductEmbedding_mul_pureStateRayProjection_eq_zero_iff
    (a : A) (omega : PureNonUnitalState A) :
    coefficientProductEmbedding (A := A) a * pureStateRayProjection omega = 0 ↔
      omega.val (star a * a) = 0 := by
  obtain ⟨⟨q, p⟩, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
  rw [pureStateCoordinatesEquiv_apply, pureStateRayProjection_coordinates,
    mul_coefficientRayProjection_eq_zero_iff, coefficientProductEmbedding_apply]
  exact (matrixCoefficient_self_star_mul_self_eq_zero_iff
    (coefficientComponentRepresentation q) a p.unitRepresentative).symm

theorem mem_nullIdeal_iff_coefficientProductEmbedding_mul_rayProjection_eq_zero
    (omega : PureNonUnitalState A) (a : A) :
    a ∈ omega.nullIdeal ↔ coefficientProductEmbedding (A := A) a * pureStateRayProjection omega = 0 := by
  rw [PureNonUnitalState.mem_nullIdeal,
    coefficientProductEmbedding_mul_pureStateRayProjection_eq_zero_iff]

/-- Membership in an existing actual hull is an actual right-annihilator
condition. No q-closed predicate is defined from this equality. -/
theorem mem_pureStateHull_iff_forall_mul_rayProjection_eq_zero
    (L : ClosedLeftIdeal A) (omega : PureNonUnitalState A) :
    omega ∈ L.pureStateHull ↔
      ∀ a ∈ L, coefficientProductEmbedding (A := A) a * pureStateRayProjection omega = 0 := by
  rw [ClosedLeftIdeal.mem_pureStateHull]
  simp only [coefficientProductEmbedding_mul_pureStateRayProjection_eq_zero_iff]

omit [PartialOrder A] [StarOrderedRing A] in
/-- All coordinate minimal-projection tests determine an actual projection
family. The order in every test is the existing operator Loewner order. -/
theorem eq_of_forall_coefficientRayProjection_le_iff
    {P Q : CoefficientOperatorProduct A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : ∀ q : CoefficientComponentIndex A, ∀ p : ℙ ℂ (CoefficientComponentHilbert q),
      p.rankOneProjection ≤ P q ↔ p.rankOneProjection ≤ Q q) : P = Q := by
  apply lp.ext
  funext q
  apply (Projectivization.eq_iff_forall_rankOneProjection_le_iff
    (hP.map (OperatorBoundedProduct.coordinateEvaluation q))
    (hQ.map (OperatorBoundedProduct.coordinateEvaluation q))).mpr
  exact h q

/-- The same determining tests can be indexed by all actual pure states,
using the proved coordinate equivalence rather than assumed representatives. -/
theorem eq_iff_forall_pureState_ray_le_iff
    {P Q : CoefficientOperatorProduct A} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P = Q ↔ ∀ omega : PureNonUnitalState A,
      let p := (pureStateCoordinatesEquiv (A := A)).symm omega
      p.2.rankOneProjection ≤ P p.1 ↔ p.2.rankOneProjection ≤ Q p.1 := by
  constructor
  · rintro rfl omega
    rfl
  · intro h
    apply eq_of_forall_coefficientRayProjection_le_iff hP hQ
    intro q p
    have he := h (pureStateCoordinatesEquiv (A := A) ⟨q, p⟩)
    dsimp only at he
    rw [Equiv.symm_apply_apply] at he
    exact he

section Transport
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
/-- On each component the Jordan map and the ray map use the same first
implementer, including swapped and antiunitary components. -/
theorem operatorJordan_leftImplementer_rankOneProjection
    (q : CoefficientComponentIndex A) (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    LinearIsometryEquiv.operatorJordan (d q).leftImplementer p.rankOneProjection =
      ((d q).leftRayEquiv p).rankOneProjection := by
  cases hd : d q with
  | unitary U V hUV =>
      simpa only [CoefficientLocalImplementation.leftImplementer,
        LinearIsometryEquiv.operatorJordan, CoefficientLocalImplementation.leftRayEquiv_unitary_apply] using
        U.operatorCongr_rankOneProjection p
  | unitarySwapped U V hUV =>
      simpa only [CoefficientLocalImplementation.leftImplementer,
        LinearIsometryEquiv.operatorJordan, CoefficientLocalImplementation.leftRayEquiv_unitarySwapped_apply] using
        U.operatorCongr_rankOneProjection p
  | antiunitary U V hUV =>
      simpa only [CoefficientLocalImplementation.leftImplementer,
        LinearIsometryEquiv.operatorJordan, CoefficientLocalImplementation.leftRayEquiv_antiunitary_apply] using
        U.operatorJordanConj_rankOneProjection p
  | antiunitarySwapped U V hUV =>
      simpa only [CoefficientLocalImplementation.leftImplementer,
        LinearIsometryEquiv.operatorJordan, CoefficientLocalImplementation.leftRayEquiv_antiunitarySwapped_apply] using
        U.operatorJordanConj_rankOneProjection p

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem coefficientProductJordanEquiv_coefficientRayProjection
    (q : CoefficientComponentIndex A) (p : ℙ ℂ (CoefficientComponentHilbert q)) :
    coefficientProductJordanEquiv h hj d (coefficientRayProjection q p) =
      coefficientRayProjection (coefficientComponentEquiv h hj q) ((d q).leftRayEquiv p) := by
  apply lp.ext
  funext s
  obtain ⟨r, rfl⟩ := (coefficientComponentEquiv h hj).surjective s
  rw [coefficientProductJordanEquiv_apply_apply]
  by_cases hr : r = q
  · subst r
    rw [coefficientRayProjection_apply_self, coefficientRayProjection_apply_self]
    exact operatorJordan_leftImplementer_rankOneProjection h hj d q p
  · rw [coefficientRayProjection_apply_of_ne q p r hr,
      coefficientRayProjection_apply_of_ne _ _ _ ((coefficientComponentEquiv h hj).injective.ne hr),
      map_zero]

/-- The actual same-F identity on all concrete pure-state ray projections. -/
theorem coefficientProductJordanEquiv_pureStateRayProjection (omega : PureNonUnitalState A) :
    coefficientProductJordanEquiv h hj d (pureStateRayProjection omega) =
      pureStateRayProjection (leftPureStateEquiv h hj d omega) := by
  obtain ⟨⟨q, p⟩, rfl⟩ := (pureStateCoordinatesEquiv (A := A)).surjective omega
  rw [pureStateCoordinatesEquiv_apply, pureStateRayProjection_coordinates,
    coefficientProductJordanEquiv_coefficientRayProjection, leftPureStateEquiv_coordinates]
  exact (pureStateRayProjection_coordinates _ _).symm

/-- The same literal Jordan inverse acts by the inverse of the same F. -/
theorem coefficientProductJordanEquiv_symm_pureStateRayProjection (tau : PureNonUnitalState B) :
    (coefficientProductJordanEquiv h hj d).symm (pureStateRayProjection tau) =
      pureStateRayProjection ((leftPureStateEquiv h hj d).symm tau) := by
  apply (coefficientProductJordanEquiv h hj d).injective
  rw [(coefficientProductJordanEquiv h hj d).apply_symm_apply,
    coefficientProductJordanEquiv_pureStateRayProjection,
    (leftPureStateEquiv h hj d).apply_symm_apply]

end Transport
end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
