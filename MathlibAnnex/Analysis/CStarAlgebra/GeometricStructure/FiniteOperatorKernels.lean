/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2FilterClosures
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjectiveSpan

/-!
# Actual operator coefficient kernels and weighted left multiplication

The kernel formulas allow arbitrary nonzero representatives. A self-adjoint
invertible operator supplies a literal kernel lifting; the existing all-subset
kernel-lifting theorem therefore preserves the raw first closure, including
the empty intersection.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

theorem birkhoffJamesKernel_coefficientFilter_mk (n : ℕ) [NeZero n]
    (x y : Hilbert n) (hx : x ≠ 0) (hy : y ≠ 0) :
    NormedSpace.birkhoffJamesKernel ℂ
      (coefficientFilter n (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy) :
        Set (Algebra n)) = {a | inner ℂ y (a x) = 0} := by
  change NormedSpace.birkhoffJamesKernel ℂ
    ((coefficientFilterProjectivizationEquiv (identityRepresentation n)
      (identity_isIrreducible n)
      (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy)).val : Set (Algebra n)) = _
  rw [coefficientFilterProjectivizationEquiv_mk,
    birkhoffJamesKernel_coefficientFilterPoint]
  rfl

theorem mem_birkhoffJamesKernel_coefficientFilter (n : ℕ) [NeZero n]
    (p : RayPair n) (a : Algebra n) :
    a ∈ NormedSpace.birkhoffJamesKernel ℂ (coefficientFilter n p : Set (Algebra n)) ↔
      inner ℂ p.2.unitRepresentative (a p.1.unitRepresentative) = 0 := by
  change a ∈ NormedSpace.birkhoffJamesKernel ℂ
    (coefficientMaximalBirkhoffJamesFilter (identityRepresentation n)
      (identity_isIrreducible n) p.1.unitRepresentative p.2.unitRepresentative
      p.1.norm_unitRepresentative p.2.norm_unitRepresentative : Set (Algebra n)) ↔ _
  rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  rfl

/-- An existing projective map, bundled with the actual inverse linear map. -/
def linearRayEquiv (n : ℕ) (D : Hilbert n ≃ₗ[ℂ] Hilbert n) :
    ℙ ℂ (Hilbert n) ≃ ℙ ℂ (Hilbert n) where
  toFun := Projectivization.map D.toLinearMap D.injective
  invFun := Projectivization.map D.symm.toLinearMap D.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, D.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, D.apply_symm_apply]

@[simp]
theorem linearRayEquiv_mk (n : ℕ) (D : Hilbert n ≃ₗ[ℂ] Hilbert n)
    (x : Hilbert n) (hx : x ≠ 0) :
    linearRayEquiv n D (Projectivization.mk ℂ x hx) =
      Projectivization.mk ℂ (D x) (by simpa only [map_zero] using D.injective.ne hx) := rfl

def weightedRayPair (n : ℕ) (D : Hilbert n ≃L[ℂ] Hilbert n) : RayPair n ≃ RayPair n :=
  Equiv.prodCongr (Equiv.refl _) (linearRayEquiv n D.symm.toLinearEquiv)

@[simp]
theorem weightedRayPair_apply (n : ℕ) (D : Hilbert n ≃L[ℂ] Hilbert n) (p : RayPair n) :
    weightedRayPair n D p = (p.1, linearRayEquiv n D.symm.toLinearEquiv p.2) := rfl

/-- Left multiplication on the actual bounded-operator algebra. -/
def leftOperatorEquiv (n : ℕ) (D : Hilbert n ≃L[ℂ] Hilbert n) :
    Algebra n ≃ₗ[ℂ] Algebra n where
  toFun a := D.toContinuousLinearMap.comp a
  invFun a := D.symm.toContinuousLinearMap.comp a
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp
  left_inv a := by ext x; simp
  right_inv a := by ext x; simp

@[simp]
theorem leftOperatorEquiv_apply (n : ℕ) (D : Hilbert n ≃L[ℂ] Hilbert n)
    (a : Algebra n) (x : Hilbert n) : leftOperatorEquiv n D a x = D (a x) := rfl

theorem weighted_kernel_membership_iff (n : ℕ) [NeZero n]
    (D : Hilbert n ≃L[ℂ] Hilbert n)
    (hD : D.toContinuousLinearMap.adjoint = D.toContinuousLinearMap)
    (p : RayPair n) (a : Algebra n) :
    leftOperatorEquiv n D a ∈ NormedSpace.birkhoffJamesKernel ℂ
      (coefficientFilter n (weightedRayPair n D p) : Set (Algebra n)) ↔
      a ∈ NormedSpace.birkhoffJamesKernel ℂ (coefficientFilter n p : Set (Algebra n)) := by
  obtain ⟨px, py⟩ := p
  induction px using Projectivization.ind with
  | h x hx =>
    induction py using Projectivization.ind with
    | h y hy =>
      rw [weightedRayPair_apply, linearRayEquiv_mk,
        birkhoffJamesKernel_coefficientFilter_mk, birkhoffJamesKernel_coefficientFilter_mk]
      change inner ℂ (D.symm y) (D.toContinuousLinearMap (a x)) = 0 ↔ inner ℂ y (a x) = 0
      rw [← D.toContinuousLinearMap.adjoint_inner_left, hD]
      simp

theorem weighted_isKernelLifting (n : ℕ) [NeZero n]
    (D : Hilbert n ≃L[ℂ] Hilbert n)
    (hD : D.toContinuousLinearMap.adjoint = D.toContinuousLinearMap) :
    NormedSpace.MaximalBirkhoffJamesFilter.IsKernelLifting
      (coordinateFilterMap n (weightedRayPair n D)) (leftOperatorEquiv n D).toEquiv := by
  intro U
  obtain ⟨p, rfl⟩ := (coordinateEquiv n).surjective U
  rw [coordinateFilterMap_apply]
  ext b
  obtain ⟨a, rfl⟩ := (leftOperatorEquiv n D).surjective b
  constructor
  · rintro ⟨c, hc, hca⟩
    have he : c = a := (leftOperatorEquiv n D).injective hca
    apply (weighted_kernel_membership_iff n D hD p a).mpr
    rw [he] at hc
    exact hc
  · intro ha
    exact ⟨a, (weighted_kernel_membership_iff n D hD p a).mp ha, rfl⟩

/-- Full first-closure preservation follows from literal kernel images. -/
theorem weighted_preserves_joinClosure (n : ℕ) [NeZero n]
    (D : Hilbert n ≃L[ℂ] Hilbert n)
    (hD : D.toContinuousLinearMap.adjoint = D.toContinuousLinearMap) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra n))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra n))
      (coordinateFilterMap n (weightedRayPair n D)) :=
  (weighted_isKernelLifting n D hD).isClosureEquiv_joinClosure

def weightedDiagonalLinearEquiv : Hilbert 2 ≃ₗ[ℂ] Hilbert 2 :=
  { (diagonalOperator ![(2 : ℂ), 1]).toLinearMap with
    invFun := diagonalOperator ![(1 / 2 : ℂ), 1]
    left_inv := by
      intro x
      ext i
      fin_cases i <;> simp [diagonalOperator_apply]
    right_inv := by
      intro x
      ext i
      fin_cases i <;> simp [diagonalOperator_apply] }

/-- The specified positive diagonal weight `diag(2,1)`. -/
def weightedDiagonal : Hilbert 2 ≃L[ℂ] Hilbert 2 :=
  weightedDiagonalLinearEquiv.toContinuousLinearEquiv

theorem weightedDiagonal_selfAdjoint :
    weightedDiagonal.toContinuousLinearMap.adjoint = weightedDiagonal.toContinuousLinearMap := by
  have hD : weightedDiagonal.toContinuousLinearMap = diagonalOperator ![(2 : ℂ), 1] := by
    ext x
    rfl
  rw [hD, adjoint_diagonalOperator]
  congr 1
  funext i
  fin_cases i <;> norm_num

def weightedFilterMap :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃
      NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  coordinateFilterMap 2 (weightedRayPair 2 weightedDiagonal)

theorem weightedFilterMap_preserves_joinClosure :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2)) weightedFilterMap :=
  weighted_preserves_joinClosure 2 weightedDiagonal weightedDiagonal_selfAdjoint

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
