/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClopenProjectionEquiv
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClosedProjectionTransport

/-!
# Native multiplier projections under the specified coefficient Jordan map

Projection recognition supplies a genuine map between all native
multiplier projections. Its value is the original same-h Jordan image,
and its inverse is the literal inverse of that same map. The theorem
does not assert multiplier recognition for arbitrary self-adjoint elements.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]
variable [NonUnitalCStarAlgebra B] [Nontrivial B]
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

theorem isQClopenProjection_coefficientProductJordanEquiv_iff
    (q : CoefficientOperatorProduct A) :
    IsQClopenProjection (coefficientProductJordanEquiv h hj d q) ↔ IsQClopenProjection q := by
  unfold IsQClopenProjection
  have he := coefficientProductJordanEquiv_identity h hj d
  rw [← he, ← map_sub, isQClosedProjection_coefficientProductJordanEquiv_iff,
    isQClosedProjection_coefficientProductJordanEquiv_iff]

theorem isQClopenProjection_coefficientProductJordanEquiv_symm_iff
    (q : CoefficientOperatorProduct B) :
    IsQClopenProjection ((coefficientProductJordanEquiv h hj d).symm q) ↔
      IsQClopenProjection q := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (isQClopenProjection_coefficientProductJordanEquiv_iff h hj d
      ((coefficientProductJordanEquiv h hj d).symm q)).symm

/-- The q-clopen restriction uses the same forward and inverse functions. -/
def coefficientQClopenProjectionEquiv :
    {q : CoefficientOperatorProduct A // IsQClopenProjection q} ≃
      {q : CoefficientOperatorProduct B // IsQClopenProjection q} where
  toFun q := ⟨coefficientProductJordanEquiv h hj d q.val,
    (isQClopenProjection_coefficientProductJordanEquiv_iff h hj d q.val).mpr q.property⟩
  invFun q := ⟨(coefficientProductJordanEquiv h hj d).symm q.val,
    (isQClopenProjection_coefficientProductJordanEquiv_symm_iff h hj d q.val).mpr q.property⟩
  left_inv q := Subtype.ext ((coefficientProductJordanEquiv h hj d).symm_apply_apply q.val)
  right_inv q := Subtype.ext ((coefficientProductJordanEquiv h hj d).apply_symm_apply q.val)

/-- All native multiplier projections are transported, with the actual
native inverse supplied by q-clopen recognition on each side. -/
def coefficientMultiplierProjectionEquiv :
    {m : DoubleCentralizer ℂ A // IsStarProjection m} ≃
      {m : DoubleCentralizer ℂ B // IsStarProjection m} :=
  ((multiplierProjectionEquivQClopen (A := A)).trans
    (coefficientQClopenProjectionEquiv h hj d)).trans
      (multiplierProjectionEquivQClopen (A := B)).symm

/-- The native output has exactly the same original Jordan image. -/
theorem coefficientMultiplierEmbedding_projectionEquiv
    (m : {m : DoubleCentralizer ℂ A // IsStarProjection m}) :
    coefficientMultiplierEmbedding (A := B) (coefficientMultiplierProjectionEquiv h hj d m).val =
      coefficientProductJordanEquiv h hj d (coefficientMultiplierEmbedding (A := A) m.val) := by
  let q := coefficientQClopenProjectionEquiv h hj d
    ((multiplierProjectionEquivQClopen (A := A)) m)
  exact coefficientMultiplierEmbedding_qclopenMultiplier q.val q.property.1 q.property.2

/-- Its inverse uses J.symm, without a new reverse choice of local data. -/
theorem coefficientMultiplierEmbedding_projectionEquiv_symm
    (n : {n : DoubleCentralizer ℂ B // IsStarProjection n}) :
    coefficientMultiplierEmbedding (A := A) ((coefficientMultiplierProjectionEquiv h hj d).symm n).val =
      (coefficientProductJordanEquiv h hj d).symm (coefficientMultiplierEmbedding (A := B) n.val) := by
  let q := (coefficientQClopenProjectionEquiv h hj d).symm
    ((multiplierProjectionEquivQClopen (A := B)) n)
  exact coefficientMultiplierEmbedding_qclopenMultiplier q.val q.property.1 q.property.2

theorem coefficientMultiplierProjectionEquiv_injective :
    Function.Injective (coefficientMultiplierProjectionEquiv h hj d) :=
  (coefficientMultiplierProjectionEquiv h hj d).injective

theorem coefficientMultiplierProjectionEquiv_surjective :
    Function.Surjective (coefficientMultiplierProjectionEquiv h hj d) :=
  (coefficientMultiplierProjectionEquiv h hj d).surjective

theorem coefficientMultiplierProjectionEquiv_inverse
    (m : {m : DoubleCentralizer ℂ A // IsStarProjection m})
    (n : {n : DoubleCentralizer ℂ B // IsStarProjection n}) :
    (coefficientMultiplierProjectionEquiv h hj d).symm
        (coefficientMultiplierProjectionEquiv h hj d m) = m ∧
      coefficientMultiplierProjectionEquiv h hj d
        ((coefficientMultiplierProjectionEquiv h hj d).symm n) = n :=
  ⟨(coefficientMultiplierProjectionEquiv h hj d).symm_apply_apply m,
    (coefficientMultiplierProjectionEquiv h hj d).apply_symm_apply n⟩

theorem norm_coefficientMultiplierProjectionEquiv
    (m : {m : DoubleCentralizer ℂ A // IsStarProjection m}) :
    ‖(coefficientMultiplierProjectionEquiv h hj d m).val‖ = ‖m.val‖ := by
  rw [← norm_coefficientMultiplierEmbedding,
    coefficientMultiplierEmbedding_projectionEquiv,
    LinearIsometryEquiv.norm_map, norm_coefficientMultiplierEmbedding]

/-- The full image equality concerns all native projection values. -/
theorem image_multiplierProjection_range_coefficientProductJordanEquiv :
    coefficientProductJordanEquiv h hj d ''
      Set.range (fun m : {m : DoubleCentralizer ℂ A // IsStarProjection m} =>
        coefficientMultiplierEmbedding (A := A) m.val) =
      Set.range (fun n : {n : DoubleCentralizer ℂ B // IsStarProjection n} =>
        coefficientMultiplierEmbedding (A := B) n.val) := by
  apply Set.ext
  intro Y
  constructor
  · rintro ⟨X, ⟨m, rfl⟩, rfl⟩
    exact ⟨coefficientMultiplierProjectionEquiv h hj d m,
      coefficientMultiplierEmbedding_projectionEquiv h hj d m⟩
  · rintro ⟨n, rfl⟩
    refine ⟨coefficientMultiplierEmbedding (A := A)
      ((coefficientMultiplierProjectionEquiv h hj d).symm n).val,
      ⟨(coefficientMultiplierProjectionEquiv h hj d).symm n, rfl⟩, ?_⟩
    rw [coefficientMultiplierEmbedding_projectionEquiv_symm,
      LinearIsometryEquiv.apply_symm_apply]

/-- Full original closure hypotheses provide the local data in this
projection-level conclusion. No general lifting is inferred. -/
def coefficientMultiplierProjectionEquivOfPreservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    {m : DoubleCentralizer ℂ A // IsStarProjection m} ≃
      {m : DoubleCentralizer ℂ B // IsStarProjection m} :=
  coefficientMultiplierProjectionEquiv h hh.1 (coefficientComponentLocalImplementation h hh)

/-- Reduced pair-degeneracy data give the same projection-level output;
the specified map need not preserve the entire second closure. -/
def coefficientMultiplierProjectionEquivOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    {m : DoubleCentralizer ℂ A // IsStarProjection m} ≃
      {m : DoubleCentralizer ℂ B // IsStarProjection m} :=
  coefficientMultiplierProjectionEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
