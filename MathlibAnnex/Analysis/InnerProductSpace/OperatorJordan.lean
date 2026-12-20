/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.OperatorCongr
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry
import Mathlib.Analysis.Complex.Basic

/-!
# Adjoint, products and Jordan maps in isometric operator coordinates

The unitary diagonal map is the existing `LinearIsometryEquiv.conjStarAlgEquiv`.
For an antiunitary, composing the conjugate-linear change of coordinates with
adjoint gives a complex-linear isometric equivalence which reverses products.
Both constructions use the given isometry and its actual inverse.  Arbitrary
complete Hilbert spaces, including the zero space, are allowed.
-/

set_option autoImplicit false
noncomputable section

namespace LinearIsometryEquiv

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Taking adjoints exchanges the two unitary coordinate maps. -/
theorem star_operatorCongr (U V : H ≃ₗᵢ[ℂ] K) (X : H →L[ℂ] H) :
    star (U.operatorCongr V X) = V.operatorCongr U (star X) := by
  ext y
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y, rfl⟩ := V.surjective y
  obtain ⟨z, rfl⟩ := U.surjective z
  simp only [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, operatorCongr_apply,
    U.symm_apply_apply, V.symm_apply_apply, U.inner_map_map, V.inner_map_map]

/-- The same adjoint formula holds for antiunitaries.  The conjugation of
both inner products is retained in the proof. -/
theorem star_operatorCongrConj (U V : H ≃ₗᵢ⋆[ℂ] K) (X : H →L[ℂ] H) :
    star (U.operatorCongrConj V X) = V.operatorCongrConj U (star X) := by
  ext y
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y, rfl⟩ := V.surjective y
  obtain ⟨z, rfl⟩ := U.surjective z
  simp only [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, operatorCongrConj_apply,
    U.symm_apply_apply, V.symm_apply_apply,
    U.inner_map_map_conj, V.inner_map_map_conj]

/-- Composition cancels the shared middle unitary, on all bounded operators. -/
theorem operatorCongr_mul (U V W : H ≃ₗᵢ[ℂ] K) (X Y : H →L[ℂ] H) :
    V.operatorCongr W X * U.operatorCongr V Y = U.operatorCongr W (X * Y) := by
  ext z
  change W (X (V.symm (V (Y (U.symm z))))) = W (X (Y (U.symm z)))
  rw [V.symm_apply_apply]

/-- Composition cancels the shared middle antiunitary as well. -/
theorem operatorCongrConj_mul (U V W : H ≃ₗᵢ⋆[ℂ] K) (X Y : H →L[ℂ] H) :
    V.operatorCongrConj W X * U.operatorCongrConj V Y =
      U.operatorCongrConj W (X * Y) := by
  ext z
  change W (X (V.symm (V (Y (U.symm z))))) = W (X (Y (U.symm z)))
  rw [V.symm_apply_apply]

/-- The inverse two-sided coordinate map uses the same two inverse unitaries. -/
theorem operatorCongr_symm (U V : H ≃ₗᵢ[ℂ] K) :
    (U.operatorCongr V).symm = U.symm.operatorCongr V.symm := by
  ext X z
  rfl

/-- The inverse two-sided coordinate map uses the same two inverse antiunitaries. -/
theorem operatorCongrConj_symm (U V : H ≃ₗᵢ⋆[ℂ] K) :
    (U.operatorCongrConj V).symm = U.symm.operatorCongrConj V.symm := by
  ext X z
  rfl

/-- The diagonal unitary construction is the existing star-algebra equivalence. -/
theorem operatorCongr_self_eq_conjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] K)
    (X : H →L[ℂ] H) :
    U.operatorCongr U X = U.conjStarAlgEquiv X := by
  ext z
  rfl

/-- Identity operators are preserved by diagonal antiunitary conjugation. -/
@[simp] theorem operatorCongrConj_self_one (U : H ≃ₗᵢ⋆[ℂ] K) :
    U.operatorCongrConj U (1 : H →L[ℂ] H) = 1 := by
  ext z
  change U (U.symm z) = z
  exact U.apply_symm_apply z

/-- Adjoint followed by antiunitary conjugation.  The two scalar conjugations
cancel, making this map complex-linear. -/
def operatorJordanConj (U : H ≃ₗᵢ⋆[ℂ] K) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] K) where
  toLinearEquiv :=
    { toFun := fun X => U.operatorCongrConj U (star X)
      invFun := fun Y => star ((U.operatorCongrConj U).symm Y)
      left_inv := by
        intro X
        simp only [(U.operatorCongrConj U).symm_apply_apply, star_star]
      right_inv := by
        intro Y
        simp only [star_star, (U.operatorCongrConj U).apply_symm_apply]
      map_add' := by
        intro X Y
        rw [star_add, map_add]
      map_smul' := by
        intro c X
        rw [star_smul, map_smulₛₗ]
        simp only [starRingEnd_apply, star_star, RingHom.id_apply] }
  norm_map' X := by
    change ‖(U.operatorCongrConj U) (star X)‖ = ‖X‖
    rw [(U.operatorCongrConj U).norm_map]
    exact norm_star X

/-- Literal operator values of the antiunitary Jordan map. -/
@[simp] theorem operatorJordanConj_apply (U : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) (y : K) :
    U.operatorJordanConj X y = U ((star X) (U.symm y)) := rfl

/-- The actual inverse is obtained from the same inverse antiunitary. -/
theorem operatorJordanConj_symm (U : H ≃ₗᵢ⋆[ℂ] K) :
    U.operatorJordanConj.symm = U.symm.operatorJordanConj := by
  ext Y : 1
  change star ((U.operatorCongrConj U).symm Y) =
    U.symm.operatorCongrConj U.symm (star Y)
  rw [operatorCongrConj_symm, star_operatorCongrConj]

/-- Actual inverse values, rather than a separately selected implementation. -/
@[simp] theorem operatorJordanConj_symm_apply (U : H ≃ₗᵢ⋆[ℂ] K)
    (Y : K →L[ℂ] K) (x : H) :
    U.operatorJordanConj.symm Y x = U.symm ((star Y) (U x)) := by
  rw [operatorJordanConj_symm]
  rfl

/-- The antiunitary Jordan map is unital, also on a zero Hilbert space. -/
@[simp] theorem operatorJordanConj_one (U : H ≃ₗᵢ⋆[ℂ] K) :
    U.operatorJordanConj (1 : H →L[ℂ] H) = 1 := by
  change U.operatorCongrConj U (star (1 : H →L[ℂ] H)) = 1
  rw [star_one, operatorCongrConj_self_one]

/-- Star is preserved by the complex-linear antiunitary Jordan map. -/
theorem operatorJordanConj_star (U : H ≃ₗᵢ⋆[ℂ] K) (X : H →L[ℂ] H) :
    U.operatorJordanConj (star X) = star (U.operatorJordanConj X) := by
  change U.operatorCongrConj U (star (star X)) =
    star (U.operatorCongrConj U (star X))
  rw [star_operatorCongrConj]

/-- The antiunitary Jordan map reverses products. -/
theorem operatorJordanConj_mul (U : H ≃ₗᵢ⋆[ℂ] K) (X Y : H →L[ℂ] H) :
    U.operatorJordanConj (X * Y) = U.operatorJordanConj Y * U.operatorJordanConj X := by
  change U.operatorCongrConj U (star (X * Y)) =
    U.operatorCongrConj U (star Y) * U.operatorCongrConj U (star X)
  rw [star_mul, operatorCongrConj_mul]

/-- Squares are preserved without a self-adjointness restriction. -/
theorem operatorJordanConj_mul_self (U : H ≃ₗᵢ⋆[ℂ] K) (X : H →L[ℂ] H) :
    U.operatorJordanConj (X * X) = U.operatorJordanConj X * U.operatorJordanConj X :=
  operatorJordanConj_mul U X X

/-- The symmetrized product is preserved; no multiplicativity is claimed. -/
theorem operatorJordanConj_mul_add_mul (U : H ≃ₗᵢ⋆[ℂ] K) (X Y : H →L[ℂ] H) :
    U.operatorJordanConj (X * Y + Y * X) =
      U.operatorJordanConj X * U.operatorJordanConj Y +
        U.operatorJordanConj Y * U.operatorJordanConj X := by
  rw [map_add, operatorJordanConj_mul, operatorJordanConj_mul, add_comm]

/-- On self-adjoint operators the Jordan map is the original antiunitary
conjugation, so the same witness acts on vector states and operator values. -/
theorem operatorJordanConj_eq_operatorCongrConj_of_isSelfAdjoint
    (U : H ≃ₗᵢ⋆[ℂ] K) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    U.operatorJordanConj X = U.operatorCongrConj U X := by
  change U.operatorCongrConj U (star X) = U.operatorCongrConj U X
  rw [hX.star_eq]

/-- The right Gram product in unitary coordinates. -/
theorem star_operatorCongr_mul_operatorCongr (U V : H ≃ₗᵢ[ℂ] K)
    (X : H →L[ℂ] H) :
    star (U.operatorCongr V X) * U.operatorCongr V X =
      U.operatorCongr U (star X * X) := by
  rw [star_operatorCongr, operatorCongr_mul]

/-- The left Gram product in unitary coordinates. -/
theorem operatorCongr_mul_star_operatorCongr (U V : H ≃ₗᵢ[ℂ] K)
    (X : H →L[ℂ] H) :
    U.operatorCongr V X * star (U.operatorCongr V X) =
      V.operatorCongr V (X * star X) := by
  rw [star_operatorCongr, operatorCongr_mul]

/-- The right Gram product in antiunitary coordinates. -/
theorem star_operatorCongrConj_mul_operatorCongrConj (U V : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) :
    star (U.operatorCongrConj V X) * U.operatorCongrConj V X =
      U.operatorCongrConj U (star X * X) := by
  rw [star_operatorCongrConj, operatorCongrConj_mul]

/-- The left Gram product in antiunitary coordinates. -/
theorem operatorCongrConj_mul_star_operatorCongrConj (U V : H ≃ₗᵢ⋆[ℂ] K)
    (X : H →L[ℂ] H) :
    U.operatorCongrConj V X * star (U.operatorCongrConj V X) =
      V.operatorCongrConj V (X * star X) := by
  rw [star_operatorCongrConj, operatorCongrConj_mul]

/-- Both Gram products of a scalar multiple in unitary coordinates. -/
theorem operatorCongr_smul_gram (U V : H ≃ₗᵢ[ℂ] K)
    (c : ℂ) (X : H →L[ℂ] H) :
    star (c • U.operatorCongr V X) * (c • U.operatorCongr V X) =
        (‖c‖ ^ 2 : ℂ) • U.operatorCongr U (star X * X) ∧
      (c • U.operatorCongr V X) * star (c • U.operatorCongr V X) =
        (‖c‖ ^ 2 : ℂ) • V.operatorCongr V (X * star X) := by
  constructor
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      star_operatorCongr_mul_operatorCongr]
    congr 1
    simpa only [Complex.star_def] using Complex.conj_mul' c
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      operatorCongr_mul_star_operatorCongr]
    congr 1
    simpa only [Complex.star_def] using Complex.mul_conj' c

/-- Both Gram products of a scalar multiple in antiunitary coordinates. -/
theorem operatorCongrConj_smul_gram (U V : H ≃ₗᵢ⋆[ℂ] K)
    (c : ℂ) (X : H →L[ℂ] H) :
    star (c • U.operatorCongrConj V X) * (c • U.operatorCongrConj V X) =
        (‖c‖ ^ 2 : ℂ) • U.operatorCongrConj U (star X * X) ∧
      (c • U.operatorCongrConj V X) * star (c • U.operatorCongrConj V X) =
        (‖c‖ ^ 2 : ℂ) • V.operatorCongrConj V (X * star X) := by
  constructor
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      star_operatorCongrConj_mul_operatorCongrConj]
    congr 1
    simpa only [Complex.star_def] using Complex.conj_mul' c
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      operatorCongrConj_mul_star_operatorCongrConj]
    congr 1
    simpa only [Complex.star_def] using Complex.mul_conj' c

end LinearIsometryEquiv
