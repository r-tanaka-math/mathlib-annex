/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientAtomicEquiv

/-!
# The same componentwise Jordan map on the actual atomic support corners

The proved actual corner identifications transport the existing bounded
operator-product Jordan isometry. The given maximal-filter equivalence,
component permutation, retained local implementers and actual inverse are
unchanged. Normality and descent to the original algebras remain separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNonUnitalNonAssocSemiringSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instSeminormedAddCommGroupSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instNormedAddCommGroupSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instAddSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instMulSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instStarSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instSMulComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instDistribMulActionComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instModuleComplexSubtypeContinuousLinearMapIdMemStarSubalgebraNonUnitalStarSubalgebra
attribute [local instance] MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation.instEMetricSpaceSubtypeContinuousLinearMapComplexIdMemStarSubalgebraNonUnitalStarSubalgebra

universe u v
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
variable [Nontrivial A] [Nontrivial B]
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

/-- The actual atomic Jordan isometry, with the same component data. -/
def coefficientAtomicJordanEquiv :
    coefficientAtomicCorner (A := A) ≃ₗᵢ[ℂ] coefficientAtomicCorner (A := B) :=
  ((coefficientAtomicCornerLinearIsometryEquiv (A := A)).trans
    (coefficientProductJordanEquiv h hj d)).trans
      (coefficientAtomicCornerLinearIsometryEquiv (A := B)).symm

/-- The concrete product-coordinate square commutes for the same map. -/
theorem coefficientAtomicJordanEquiv_product (S : coefficientAtomicCorner (A := A)) :
    (coefficientAtomicCornerEquiv (A := B)) (coefficientAtomicJordanEquiv h hj d S) =
      coefficientProductJordanEquiv h hj d ((coefficientAtomicCornerEquiv (A := A)) S) := by
  change (coefficientAtomicCornerEquiv (A := B))
    ((coefficientAtomicCornerEquiv (A := B)).symm
      (coefficientProductJordanEquiv h hj d ((coefficientAtomicCornerEquiv (A := A)) S))) = _
  exact (coefficientAtomicCornerEquiv (A := B)).apply_symm_apply _

/-- The actual inverse uses the inverse of the same bounded-product map. -/
theorem coefficientAtomicJordanEquiv_symm_product (T : coefficientAtomicCorner (A := B)) :
    (coefficientAtomicCornerEquiv (A := A)) ((coefficientAtomicJordanEquiv h hj d).symm T) =
      (coefficientProductJordanEquiv h hj d).symm ((coefficientAtomicCornerEquiv (A := B)) T) := by
  change (coefficientAtomicCornerEquiv (A := A))
    ((coefficientAtomicCornerEquiv (A := A)).symm
      ((coefficientProductJordanEquiv h hj d).symm ((coefficientAtomicCornerEquiv (A := B)) T))) = _
  exact (coefficientAtomicCornerEquiv (A := A)).apply_symm_apply _

/-- Literal coordinate value: the first of the same two local implementers
acts at the same component selected by the original h. -/
theorem coefficientAtomicJordanEquiv_apply_apply
    (S : coefficientAtomicCorner (A := A)) (q : CoefficientComponentIndex A) :
    (coefficientAtomicCornerEquiv (A := B)) (coefficientAtomicJordanEquiv h hj d S)
        (coefficientComponentEquiv h hj q) =
      LinearIsometryEquiv.operatorJordan (d q).leftImplementer
        ((coefficientAtomicCornerEquiv (A := A)) S q) := by
  have he := coefficientAtomicJordanEquiv_product h hj d S
  have hc := congrArg (fun X : CoefficientOperatorProduct B => X (coefficientComponentEquiv h hj q)) he
  have hp := coefficientProductJordanEquiv_apply_apply h hj d
    (coefficientAtomicCornerEquiv (A := A) S) q
  exact hc.trans hp

/-- Literal inverse coordinate value, with no new component or local choice. -/
theorem coefficientAtomicJordanEquiv_symm_apply_apply
    (T : coefficientAtomicCorner (A := B)) (q : CoefficientComponentIndex A) :
    (coefficientAtomicCornerEquiv (A := A)) ((coefficientAtomicJordanEquiv h hj d).symm T) q =
      (LinearIsometryEquiv.operatorJordan (d q).leftImplementer).symm
        ((coefficientAtomicCornerEquiv (A := B)) T (coefficientComponentEquiv h hj q)) := by
  have he := coefficientAtomicJordanEquiv_symm_product h hj d T
  have hc := congrArg (fun X : CoefficientOperatorProduct A => X q) he
  have hp := coefficientProductJordanEquiv_symm_apply h hj d
    (coefficientAtomicCornerEquiv (A := B) T) q
  exact hc.trans hp

@[simp]
theorem coefficientAtomicJordanEquiv_star (S : coefficientAtomicCorner (A := A)) :
    coefficientAtomicJordanEquiv h hj d (star S) =
      star (coefficientAtomicJordanEquiv h hj d S) := by
  apply (coefficientAtomicCornerEquiv (A := B)).injective
  let e := coefficientAtomicCornerEquiv (A := A)
  let f := coefficientAtomicCornerEquiv (A := B)
  let J := coefficientAtomicJordanEquiv h hj d
  let K := coefficientProductJordanEquiv h hj d
  have h₁ := coefficientAtomicJordanEquiv_product h hj d (star S)
  have h₂ := congrArg K (e.map_star' S)
  have h₃ := coefficientProductJordanEquiv_star h hj d (e S)
  have h₄ := f.map_star' (J S)
  have h₅ := congrArg (fun X : CoefficientOperatorProduct B => star X)
    (coefficientAtomicJordanEquiv_product h hj d S)
  exact (h₁.trans (h₂.trans h₃)).trans (h₄.trans h₅).symm

set_option maxHeartbeats 3900000 in
/-- The actual inherited Jordan product is preserved in both support corners. -/
theorem coefficientAtomicJordanEquiv_mul_add_mul
    (S T : coefficientAtomicCorner (A := A)) :
    coefficientAtomicJordanEquiv h hj d (S * T + T * S) =
      coefficientAtomicJordanEquiv h hj d S * coefficientAtomicJordanEquiv h hj d T +
        coefficientAtomicJordanEquiv h hj d T * coefficientAtomicJordanEquiv h hj d S := by
  apply (coefficientAtomicCornerEquiv (A := B)).injective
  let e := coefficientAtomicCornerEquiv (A := A)
  let f := coefficientAtomicCornerEquiv (A := B)
  let J := coefficientAtomicJordanEquiv h hj d
  let K := coefficientProductJordanEquiv h hj d
  have h₁ := coefficientAtomicJordanEquiv_product h hj d (S * T + T * S)
  have hsource := (e.map_add' (S * T) (T * S)).trans
    (congrArg₂ (fun U V : CoefficientOperatorProduct A => U + V)
      (e.map_mul' S T) (e.map_mul' T S))
  have h₂ := congrArg K hsource
  have h₃ := coefficientProductJordanEquiv_mul_add_mul h hj d (e S) (e T)
  have h₄ := (f.map_add' (J S * J T) (J T * J S)).trans
    (congrArg₂ (fun U V : CoefficientOperatorProduct B => U + V)
      (f.map_mul' (J S) (J T)) (f.map_mul' (J T) (J S)))
  have h₅ := congrArg₂ (fun U V : CoefficientOperatorProduct B => U * V + V * U)
    (coefficientAtomicJordanEquiv_product h hj d S)
    (coefficientAtomicJordanEquiv_product h hj d T)
  exact (h₁.trans (h₂.trans h₃)).trans (h₄.trans h₅).symm

@[simp]
theorem coefficientAtomicJordanEquiv_unit :
    coefficientAtomicJordanEquiv h hj d (coefficientAtomicCornerUnit (A := A)) =
      coefficientAtomicCornerUnit (A := B) := by
  apply (coefficientAtomicCornerEquiv (A := B)).injective
  have h₁ := coefficientAtomicJordanEquiv_product h hj d (coefficientAtomicCornerUnit (A := A))
  have h₂ := congrArg (coefficientProductJordanEquiv h hj d) (coefficientAtomicCornerEquiv_unit (A := A))
  have h₃ := coefficientProductJordanEquiv_identity h hj d
  exact (h₁.trans (h₂.trans h₃)).trans (coefficientAtomicCornerEquiv_unit (A := B)).symm

@[simp]
theorem norm_coefficientAtomicJordanEquiv (S : coefficientAtomicCorner (A := A)) :
    ‖coefficientAtomicJordanEquiv h hj d S‖ = ‖S‖ :=
  (coefficientAtomicJordanEquiv h hj d).norm_map S

theorem coefficientAtomicJordanEquiv_bijective :
    Function.Bijective (coefficientAtomicJordanEquiv h hj d) :=
  (coefficientAtomicJordanEquiv h hj d).bijective

/-- The original full closure hypotheses supply the same actual atomic map. -/
def coefficientAtomicJordanEquivOfPreservesClosures
    (hh : NormedSpace.MaximalBirkhoffJamesFilter.PreservesClosures h) :
    coefficientAtomicCorner (A := A) ≃ₗᵢ[ℂ] coefficientAtomicCorner (A := B) :=
  coefficientAtomicJordanEquiv h hh.1 (coefficientComponentLocalImplementation h hh)

/-- Raw join and component pair degeneracy also supply the same construction.
No original-algebra range preservation is asserted by this definition. -/
def coefficientAtomicJordanEquivOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    coefficientAtomicCorner (A := A) ≃ₗᵢ[ℂ] coefficientAtomicCorner (A := B) :=
  coefficientAtomicJordanEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
