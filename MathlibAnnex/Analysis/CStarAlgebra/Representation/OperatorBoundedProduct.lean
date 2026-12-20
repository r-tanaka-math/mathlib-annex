/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorJordan
import MathlibAnnex.Analysis.Normed.Lp.Isometry
import MathlibAnnex.Analysis.CStarAlgebra.NonUnital.Representation
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Jordan maps on actual bounded operator products

The carrier is the existing complete C*-ring `lp (fun i => H i →L[ℂ] H i) ∞`.
An explicit identity family is constructed even when some fibers are zero;
this avoids imposing `NormOneClass` on zero operator rings just to obtain the
standard `lp` unital instance.  The coordinatewise Jordan map uses the given
component permutation and given unitary/antiunitary witnesses.  This module
does not identify the product with an atomic bidual or assert weak* normality.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace LinearIsometryEquiv

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The concrete complex-linear Jordan equivalence associated to a specified
unitary or antiunitary, without selecting a new realization. -/
def operatorJordan (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] K) :=
  match U with
  | Sum.inl V => V.operatorCongr V
  | Sum.inr V => V.operatorJordanConj

/-- Unit preservation in both cases. -/
@[simp] theorem operatorJordan_one (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) :
    operatorJordan U (1 : H →L[ℂ] H) = 1 := by
  rcases U with U | U
  · change U.operatorCongr U (1 : H →L[ℂ] H) = 1
    rw [U.operatorCongr_self_eq_conjStarAlgEquiv, map_one]
  · exact U.operatorJordanConj_one

/-- Star preservation in both cases. -/
theorem operatorJordan_star (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K))
    (X : H →L[ℂ] H) : operatorJordan U (star X) = star (operatorJordan U X) := by
  rcases U with U | U
  · exact (U.star_operatorCongr U X).symm
  · exact U.operatorJordanConj_star X

/-- Preservation of the symmetrized product in both local types. -/
theorem operatorJordan_mul_add_mul (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K))
    (X Y : H →L[ℂ] H) :
    operatorJordan U (X * Y + Y * X) =
      operatorJordan U X * operatorJordan U Y + operatorJordan U Y * operatorJordan U X := by
  rcases U with U | U
  · change U.operatorCongr U (X * Y + Y * X) =
      U.operatorCongr U X * U.operatorCongr U Y + U.operatorCongr U Y * U.operatorCongr U X
    rw [map_add, U.operatorCongr_mul U U, U.operatorCongr_mul U U]
  · exact U.operatorJordanConj_mul_add_mul X Y

/-- The chosen inverse comes from the same unitary or antiunitary inverse. -/
theorem operatorJordan_symm (U : (H ≃ₗᵢ[ℂ] K) ⊕ (H ≃ₗᵢ⋆[ℂ] K)) :
    (operatorJordan U).symm =
      operatorJordan (Sum.map (fun V => V.symm) (fun V => V.symm) U) := by
  rcases U with U | U
  · exact U.operatorCongr_symm U
  · exact U.operatorJordanConj_symm

end LinearIsometryEquiv

namespace MathlibAnnex.Analysis.CStarAlgebra

universe uι uκ uH uK uA

/-- The actual bounded product of all bounded operators, as an existing `lp`
space.  There is no finiteness or separability condition on either index or
Hilbert fibers. -/
abbrev OperatorBoundedProduct {ι : Type uι} (H : ι → Type uH)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] :=
  lp (fun i => H i →L[ℂ] H i) ∞

namespace OperatorBoundedProduct

variable {ι : Type uι} {κ : Type uκ} {H : ι → Type uH} {K : κ → Type uK}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
  [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
  [∀ j, CompleteSpace (K j)]

/-- The identity family is bounded by one, even if a Hilbert fiber is zero. -/
def identity (H : ι → Type uH)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] :
    OperatorBoundedProduct H :=
  ⟨fun _ => 1, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul]⟩⟩

/-- Evaluation of the explicit identity. -/
@[simp] theorem identity_apply (i : ι) : identity H i = 1 := rfl

/-- The explicit identity is a left unit on the actual bounded carrier. -/
@[simp] theorem identity_mul (X : OperatorBoundedProduct H) : identity H * X = X := by
  apply lp.ext
  funext i
  exact one_mul (X i)

/-- The explicit identity is a right unit on the actual bounded carrier. -/
@[simp] theorem mul_identity (X : OperatorBoundedProduct H) : X * identity H = X := by
  apply lp.ext
  funext i
  exact mul_one (X i)

/-- Where the standard `lp` unit instance is available, it is this same family. -/
theorem identity_eq_one [∀ i, Nontrivial (H i)] : identity H = 1 := by
  apply lp.ext
  rfl

/-- Evaluation at an actual coordinate, as a nonunital star-algebra homomorphism. -/
def coordinateEvaluation (i : ι) : OperatorBoundedProduct H →⋆ₙₐ[ℂ] (H i →L[ℂ] H i) where
  toFun X := X i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- The coordinate map does not change operator values. -/
@[simp] theorem coordinateEvaluation_apply (i : ι) (X : OperatorBoundedProduct H) :
    coordinateEvaluation i X = X i := rfl

/-- The actual supremum norm detects coordinate bounds, also for an empty index. -/
theorem norm_le_iff (X : OperatorBoundedProduct H) {C : ℝ} (hC : 0 ≤ C) :
    ‖X‖ ≤ C ↔ ∀ i, ‖X i‖ ≤ C := by
  constructor
  · intro h i
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero X i).trans h
  · exact lp.norm_le_of_forall_le hC

/-- The C*-identity of the existing complete bounded product. -/
theorem norm_star_mul_self (X : OperatorBoundedProduct H) :
    ‖star X * X‖ = ‖X‖ * ‖X‖ :=
  CStarRing.norm_star_mul_self (x := X)

/-- Assemble the local complex-linear Jordan maps along the actual component
permutation.  The value at `e i` is the chosen operator map at `i`. -/
def jordanEquiv (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i))) :
    OperatorBoundedProduct H ≃ₗᵢ[ℂ] OperatorBoundedProduct K :=
  LinearIsometryEquiv.lpInftyCongr e (fun i => LinearIsometryEquiv.operatorJordan (U i))

/-- Forward values use the prescribed index map. -/
@[simp] theorem jordanEquiv_apply_apply (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (X : OperatorBoundedProduct H) (i : ι) :
    jordanEquiv e U X (e i) = LinearIsometryEquiv.operatorJordan (U i) (X i) :=
  LinearIsometryEquiv.lpInftyCongr_apply_apply e _ X i

/-- The inverse uses the same component and the same chosen local inverse. -/
@[simp] theorem jordanEquiv_symm_apply (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (Y : OperatorBoundedProduct K) (i : ι) :
    (jordanEquiv e U).symm Y i =
      (LinearIsometryEquiv.operatorJordan (U i)).symm (Y (e i)) := rfl

/-- The bounded-product Jordan map preserves the actual identity family. -/
theorem jordanEquiv_identity (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i))) :
    jordanEquiv e U (identity H) = identity K := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [jordanEquiv_apply_apply, identity_apply, identity_apply]
  exact LinearIsometryEquiv.operatorJordan_one (U i)

/-- Star is preserved on the whole actual bounded product. -/
theorem jordanEquiv_star (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (X : OperatorBoundedProduct H) :
    jordanEquiv e U (star X) = star (jordanEquiv e U X) := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [jordanEquiv_apply_apply, lp.star_apply]
  exact LinearIsometryEquiv.operatorJordan_star (U i) (X i)

/-- Jordan products are preserved, with no global choice of multiplicative
versus antimultiplicative type required. -/
theorem jordanEquiv_mul_add_mul (e : ι ≃ κ)
    (U : ∀ i, (H i ≃ₗᵢ[ℂ] K (e i)) ⊕ (H i ≃ₗᵢ⋆[ℂ] K (e i)))
    (X Y : OperatorBoundedProduct H) :
    jordanEquiv e U (X * Y + Y * X) =
      jordanEquiv e U X * jordanEquiv e U Y + jordanEquiv e U Y * jordanEquiv e U X := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [jordanEquiv_apply_apply, lp.coeFn_add, lp.infty_coeFn_mul,
    Pi.add_apply, Pi.mul_apply]
  exact LinearIsometryEquiv.operatorJordan_mul_add_mul (U i) (X i) (Y i)

section Representation

variable {A : Type uA} [NonUnitalCStarAlgebra A]

/-- The actual coordinate map of a family of nonunital representations.
Contractivity supplies boundedness without an extra assumption on the family. -/
def ofRepresentations (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) :
    A →⋆ₙₐ[ℂ] OperatorBoundedProduct H where
  toFun a := ⟨fun i => pi i a, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨i, rfl⟩
    exact NonUnitalStarAlgHom.norm_apply_le (pi i) a⟩⟩
  map_zero' := lp.ext (funext fun i => map_zero (pi i))
  map_add' a b := lp.ext (funext fun i => map_add (pi i) a b)
  map_mul' a b := lp.ext (funext fun i => map_mul (pi i) a b)
  map_smul' c a := lp.ext (funext fun i => map_smul (pi i) c a)
  map_star' a := lp.ext (funext fun i => map_star (pi i) a)

/-- The canonical coordinate map has literal representation values. -/
@[simp] theorem ofRepresentations_apply
    (pi : ∀ i, NonUnitalCStarRepresentation A (H i)) (a : A) (i : ι) :
    ofRepresentations pi a i = pi i a := rfl

/-- Separation by the actual coordinate representations implies injectivity. -/
theorem ofRepresentations_injective
    (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (hpi : ∀ a : A, (∀ i, pi i a = 0) → a = 0) :
    Function.Injective (ofRepresentations pi) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply hpi
  intro i
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun X : OperatorBoundedProduct H => X i) hab

/-- A separating coordinate family gives an isometric embedding into the
actual supremum-norm product.  This is separate from any bidual identification. -/
theorem norm_ofRepresentations
    (pi : ∀ i, NonUnitalCStarRepresentation A (H i))
    (hpi : ∀ a : A, (∀ i, pi i a = 0) → a = 0) (a : A) :
    ‖ofRepresentations pi a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (ofRepresentations pi) (ofRepresentations_injective pi hpi) a

end Representation

end OperatorBoundedProduct

end MathlibAnnex.Analysis.CStarAlgebra
