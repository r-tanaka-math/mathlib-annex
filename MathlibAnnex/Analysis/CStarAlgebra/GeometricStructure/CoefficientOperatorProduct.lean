/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.KernelZeroComponents
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct

/-!
# The full coefficient-class bounded operator product

The index covers all irreducible unitary classes. The algebra is embedded
isometrically by its actual representations. The Jordan map uses the first
of the same local Hilbert-space maps used for the pure-state map `F`.

Identification with the atomic central summand of the actual bidual and
weak-star normality are separate theorems, not definitions in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2048
noncomputable section
open Set NormedSpace NormedSpace.MaximalBirkhoffJamesFilter

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w z
variable {A : Type u} {B : Type v}
variable [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [Nontrivial A] [Nontrivial B]

/-- All selected unitary classes jointly separate the actual algebra. -/
theorem eq_zero_of_coefficientComponentRepresentation_eq_zero
    (a : A) (ha : ∀ q : CoefficientComponentIndex A, coefficientComponentRepresentation q a = 0) :
    a = 0 := by
  have hmem : a ∈ (⋂ U : MaximalBirkhoffJamesFilter ℂ A,
      birkhoffJamesKernel ℂ (U : Set A)) := by
    apply Set.mem_iInter.mpr
    intro U
    let q := coefficientComponentIndexMk A U
    have hfamily : U ∈ coefficientMaximalBirkhoffJamesFilterFamily
        (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q) := by
      erw [← (cyclicCoefficientComponentData A q).component_eq_family]
      rfl
    have hprofile : U ∈ coefficientKernelProfile
        (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
        (coefficientComponentRepresentation q a) := by
      rw [ha q, coefficientKernelProfile_zero]
      exact hfamily
    rw [coefficientKernelProfile_apply] at hprofile
    exact hprofile.2
  rw [iInter_birkhoffJamesKernel_eq_singleton_zero ℂ A] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- The actual bounded product over all coefficient classes. -/
abbrev CoefficientOperatorProduct (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A] :=
  OperatorBoundedProduct (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)

/-- The canonical nonunital star-algebra embedding with literal coordinates. -/
def coefficientProductEmbedding : A →⋆ₙₐ[ℂ] CoefficientOperatorProduct A :=
  OperatorBoundedProduct.ofRepresentations (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q)

@[simp]
theorem coefficientProductEmbedding_apply (a : A) (q : CoefficientComponentIndex A) :
    coefficientProductEmbedding (A := A) a q = coefficientComponentRepresentation q a := rfl

theorem coefficientProductEmbedding_injective :
    Function.Injective (coefficientProductEmbedding (A := A)) :=
  OperatorBoundedProduct.ofRepresentations_injective (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q)
    eq_zero_of_coefficientComponentRepresentation_eq_zero

@[simp]
theorem norm_coefficientProductEmbedding (a : A) : ‖coefficientProductEmbedding (A := A) a‖ = ‖a‖ :=
  OperatorBoundedProduct.norm_ofRepresentations (A := A)
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (fun q => coefficientComponentRepresentation q)
    eq_zero_of_coefficientComponentRepresentation_eq_zero a

/-- No range completion or additional operators are inserted in the original
algebra image. -/
theorem mem_range_coefficientProductEmbedding_iff (X : CoefficientOperatorProduct A) :
    X ∈ Set.range (coefficientProductEmbedding (A := A)) ↔
      ∃ a : A, ∀ q : CoefficientComponentIndex A, coefficientComponentRepresentation q a = X q := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ => rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, lp.ext (funext ha)⟩

namespace CoefficientLocalImplementation

variable {H : Type w} {K : Type z}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {pi : NonUnitalCStarRepresentation A H} {hpi : pi.IsIrreducible}
variable {rho : NonUnitalCStarRepresentation B K} {hrho : rho.IsIrreducible}
variable {h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B}

/-- Retain the first of the same two local maps, including its scalar type. -/
def leftImplementer (d : CoefficientLocalImplementation pi hpi rho hrho h) :
    (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K) :=
  match d with
  | .unitary U _ _ | .unitarySwapped U _ _ => Sum.inl U
  | .antiunitary U _ _ | .antiunitarySwapped U _ _ => Sum.inr U

end CoefficientLocalImplementation

variable (h : MaximalBirkhoffJamesFilter ℂ A ≃ MaximalBirkhoffJamesFilter ℂ B)
variable (hj : ClosureOperator.IsClosureEquiv (joinClosure ℂ A) (joinClosure ℂ B) h)
variable (d : ∀ q : CoefficientComponentIndex A,
  CoefficientLocalImplementation
    (coefficientComponentRepresentation q) (isIrreducible_coefficientComponentRepresentation q)
    (coefficientComponentRepresentation (coefficientComponentEquiv h hj q))
    (isIrreducible_coefficientComponentRepresentation (coefficientComponentEquiv h hj q)) h)

/-- The complex-linear Jordan isometry of actual bounded families. -/
def coefficientProductJordanEquiv :
    CoefficientOperatorProduct A ≃ₗᵢ[ℂ] CoefficientOperatorProduct B :=
  OperatorBoundedProduct.jordanEquiv
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (K := fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientComponentEquiv h hj) fun q => (d q).leftImplementer

@[simp]
theorem coefficientProductJordanEquiv_apply_apply
    (X : CoefficientOperatorProduct A) (q : CoefficientComponentIndex A) :
    coefficientProductJordanEquiv h hj d X (coefficientComponentEquiv h hj q) =
      LinearIsometryEquiv.operatorJordan (d q).leftImplementer (X q) :=
  OperatorBoundedProduct.jordanEquiv_apply_apply
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (K := fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) X q

@[simp]
theorem coefficientProductJordanEquiv_symm_apply
    (Y : CoefficientOperatorProduct B) (q : CoefficientComponentIndex A) :
    (coefficientProductJordanEquiv h hj d).symm Y q =
      (LinearIsometryEquiv.operatorJordan (d q).leftImplementer).symm
        (Y (coefficientComponentEquiv h hj q)) := rfl

theorem coefficientProductJordanEquiv_identity :
    coefficientProductJordanEquiv h hj d
      (OperatorBoundedProduct.identity (fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)) =
      OperatorBoundedProduct.identity (fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q) :=
  OperatorBoundedProduct.jordanEquiv_identity
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (K := fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer)

@[simp]
theorem coefficientProductJordanEquiv_star (X : CoefficientOperatorProduct A) :
    coefficientProductJordanEquiv h hj d (star X) = star (coefficientProductJordanEquiv h hj d X) :=
  OperatorBoundedProduct.jordanEquiv_star
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (K := fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) X

theorem coefficientProductJordanEquiv_mul_add_mul (X Y : CoefficientOperatorProduct A) :
    coefficientProductJordanEquiv h hj d (X * Y + Y * X) =
      coefficientProductJordanEquiv h hj d X * coefficientProductJordanEquiv h hj d Y +
        coefficientProductJordanEquiv h hj d Y * coefficientProductJordanEquiv h hj d X :=
  OperatorBoundedProduct.jordanEquiv_mul_add_mul
    (H := fun q : CoefficientComponentIndex A => CoefficientComponentHilbert q)
    (K := fun q : CoefficientComponentIndex B => CoefficientComponentHilbert q)
    (coefficientComponentEquiv h hj) (fun q => (d q).leftImplementer) X Y

theorem coefficientProductJordanEquiv_bijective :
    Function.Bijective (coefficientProductJordanEquiv h hj d) :=
  (coefficientProductJordanEquiv h hj d).bijective

/-- The full hypotheses supply this same product map without an assumed
local implementation or a completed atomic descent. -/
def coefficientProductJordanEquivOfPreservesClosures (hh : PreservesClosures h) :
    CoefficientOperatorProduct A ≃ₗᵢ[ℂ] CoefficientOperatorProduct B :=
  coefficientProductJordanEquiv h hh.1 (coefficientComponentLocalImplementation h hh)

/-- The reduced hypotheses likewise construct the bounded-family Jordan map. -/
def coefficientProductJordanEquivOfPairDegeneracy
    (hdeg : ∀ q : CoefficientComponentIndex A,
      PreservesCoefficientPairDegeneracy (coefficientComponentRepresentation q)
        (isIrreducible_coefficientComponentRepresentation q) h) :
    CoefficientOperatorProduct A ≃ₗᵢ[ℂ] CoefficientOperatorProduct B :=
  coefficientProductJordanEquiv h hj
    (coefficientComponentLocalImplementationOfPairDegeneracy h hj hdeg)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
