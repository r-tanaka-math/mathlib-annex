/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterProjectivization
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Actual finite operator algebras and their coefficient filters

`Algebra n` is the full bounded-operator C⋆-algebra on Euclidean space. The
matrix bridge is a star-algebra equivalence from Mathlib's `CStarMatrix`,
and is isometric by uniqueness of the C⋆-norm. No default matrix norm is used.

The projective map in this file has the actual maximal-filter carrier as
codomain. Its range is exactly the already constructed coefficient family.
No assertion that this range is the whole maximal-filter space is made here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators LinearAlgebra.Projectivization ComplexOrder Matrix

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open NonUnitalCStarRepresentation

abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (Fin n)

abbrev Algebra (n : ℕ) := Hilbert n →L[ℂ] Hilbert n

abbrev RayPair (n : ℕ) := (ℙ ℂ (Hilbert n)) × (ℙ ℂ (Hilbert n))

/-- The genuine matrix/operator identification. The intermediate matrix is
used only algebraically, and no matrix norm instance is selected. -/
def matrixBridge (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Algebra n :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))

@[simp]
theorem norm_matrixBridge (n : ℕ) (a : CStarMatrix (Fin n) (Fin n) ℂ) :
    ‖matrixBridge n a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (matrixBridge n) a

theorem matrixBridge_isometry (n : ℕ) : Isometry (matrixBridge n) :=
  StarAlgEquiv.isometry (matrixBridge n)

@[simp]
theorem matrixBridge_apply (n : ℕ) (a : CStarMatrix (Fin n) (Fin n) ℂ)
    (x : Hilbert n) (i : Fin n) :
    matrixBridge n a x i = ∑ j, a i j * x j := rfl

/-- The natural identity representation on the actual finite Hilbert space. -/
def identityRepresentation (n : ℕ) : NonUnitalCStarRepresentation (Algebra n) (Hilbert n) :=
  NonUnitalStarAlgHom.id ℂ (Algebra n)

@[simp]
theorem identityRepresentation_apply (n : ℕ) (a : Algebra n) :
    identityRepresentation n a = a := rfl

/-- Rank-one operators make the full-operator representation irreducible. -/
theorem identity_isIrreducible (n : ℕ) [NeZero n] :
    (identityRepresentation n).IsIrreducible := by
  classical
  refine ⟨⟨1, one_ne_zero⟩, ?_⟩
  intro L hL
  by_cases hzero : L = ⊥
  · exact Or.inl hzero
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
    apply top_unique
    intro y _
    let T : Algebra n := (inner ℂ x x)⁻¹ • InnerProductSpace.rankOne ℂ y x
    have hTx := (hL.2 T x hx).1
    have hxx : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx0
    change ((inner ℂ x x)⁻¹ • InnerProductSpace.rankOne ℂ y x) x ∈ L at hTx
    simpa only [InnerProductSpace.rankOne_apply, ContinuousLinearMap.smul_apply,
      smul_smul, inv_mul_cancel₀ hxx, one_smul] using hTx

/-- Diagonal operators act on the Hilbert norm, not on a matrix sup norm. -/
def diagonalOperator {n : ℕ} (d : Fin n → ℂ) : Algebra n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal d)

@[simp]
theorem diagonalOperator_apply {n : ℕ} (d : Fin n → ℂ) (x : Hilbert n) (i : Fin n) :
    diagonalOperator d x i = d i * x i := by
  change (Matrix.diagonal d *ᵥ WithLp.ofLp x) i = d i * x i
  simp [Matrix.mulVec_diagonal]

open scoped Matrix.Norms.L2Operator in
theorem norm_diagonalOperator {n : ℕ} (d : Fin n → ℂ) :
    ‖diagonalOperator d‖ = ‖d‖ := by
  rw [diagonalOperator, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

theorem adjoint_diagonalOperator {n : ℕ} (d : Fin n → ℂ) :
    (diagonalOperator d).adjoint = diagonalOperator (fun i => star (d i)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal d)) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal (fun i => star (d i)))
  rw [← map_star]
  congr 1
  exact Matrix.diagonal_conjTranspose d

/-- The scalar finite sup-norm space embeds linearly and isometrically as
diagonal bounded operators. -/
def diagonalLinearIsometry (n : ℕ) : (Fin n → ℂ) →ₗᵢ[ℂ] Algebra n where
  toFun := diagonalOperator
  map_add' d e := by
    ext x i
    simp [add_mul]
  map_smul' c d := by
    ext x i
    simp [mul_assoc]
  norm_map' := norm_diagonalOperator

@[simp]
theorem diagonalLinearIsometry_apply (n : ℕ) (d : Fin n → ℂ) :
    diagonalLinearIsometry n d = diagonalOperator d := rfl

/-- The two distinguished coordinates, padded by zero in any larger block. -/
def twoCornerFunction (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) (i : Fin n) : ℂ :=
  if hi : i.val < 2 then d ⟨i.val, hi⟩ else 0

@[simp]
theorem twoCornerFunction_apply_inside (n : ℕ) (hn : 2 ≤ n)
    (d : Fin 2 → ℂ) (i : Fin 2) :
    twoCornerFunction n hn d ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = d i := by
  simp [twoCornerFunction, i.isLt]

theorem norm_twoCornerFunction (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) :
    ‖twoCornerFunction n hn d‖ = ‖d‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg d)).2
    intro i
    by_cases hi : i.val < 2
    · simpa [twoCornerFunction, hi] using norm_le_pi_norm d ⟨i.val, hi⟩
    · simp [twoCornerFunction, hi]
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (twoCornerFunction n hn d))).2
    intro i
    simpa using norm_le_pi_norm (twoCornerFunction n hn d)
      ⟨i.val, lt_of_lt_of_le i.isLt hn⟩

def twoCornerFunctionLinearIsometry (n : ℕ) (hn : 2 ≤ n) :
    (Fin 2 → ℂ) →ₗᵢ[ℂ] (Fin n → ℂ) where
  toFun := twoCornerFunction n hn
  map_add' d e := by
    funext i
    by_cases hi : i.val < 2 <;> simp [twoCornerFunction, hi]
  map_smul' c d := by
    funext i
    by_cases hi : i.val < 2 <;> simp [twoCornerFunction, hi]
  norm_map' := norm_twoCornerFunction n hn

/-- The actual two-coordinate diagonal corner works in blocks of unequal sizes. -/
def twoCornerDiagonal (n : ℕ) (hn : 2 ≤ n) :
    (Fin 2 → ℂ) →ₗᵢ[ℂ] Algebra n :=
  (diagonalLinearIsometry n).comp (twoCornerFunctionLinearIsometry n hn)

@[simp]
theorem twoCornerDiagonal_apply (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) :
    twoCornerDiagonal n hn d = diagonalOperator (twoCornerFunction n hn d) := rfl

@[simp]
theorem norm_twoCornerDiagonal (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) :
    ‖twoCornerDiagonal n hn d‖ = ‖d‖ :=
  (twoCornerDiagonal n hn).norm_map d

theorem adjoint_twoCornerDiagonal (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) :
    (twoCornerDiagonal n hn d).adjoint =
      twoCornerDiagonal n hn (fun i => star (d i)) := by
  rw [twoCornerDiagonal_apply, adjoint_diagonalOperator, twoCornerDiagonal_apply]
  congr 1
  funext i
  by_cases hi : i.val < 2 <;> simp [twoCornerFunction, hi]

@[simp]
theorem twoCornerDiagonal_eq_zero_iff (n : ℕ) (hn : 2 ≤ n) (d : Fin 2 → ℂ) :
    twoCornerDiagonal n hn d = 0 ↔ d = 0 := by
  constructor
  · intro h
    apply (twoCornerDiagonal n hn).injective
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

/-- Projective pairs are actual maximal filters of the full operator algebra. -/
def coefficientFilter (n : ℕ) [NeZero n] (p : RayPair n) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra n) :=
  (coefficientFilterProjectivizationEquiv (identityRepresentation n)
    (identity_isIrreducible n) p).val

theorem coefficientFilter_injective (n : ℕ) [NeZero n] :
    Function.Injective (coefficientFilter n) := by
  intro p q h
  apply (coefficientFilterProjectivizationEquiv (identityRepresentation n)
    (identity_isIrreducible n)).injective
  exact Subtype.ext h

@[simp]
theorem mem_coefficientFilter (n : ℕ) [NeZero n] (p : RayPair n) (a : Algebra n) :
    a ∈ (coefficientFilter n p : Set (Algebra n)) ↔
      ‖inner ℂ p.2.unitRepresentative (a p.1.unitRepresentative)‖ = ‖a‖ :=
  Iff.rfl

theorem range_coefficientFilter (n : ℕ) [NeZero n] :
    Set.range (coefficientFilter n) =
      coefficientMaximalBirkhoffJamesFilterFamily (identityRepresentation n)
        (identity_isIrreducible n) := by
  ext U
  constructor
  · rintro ⟨p, rfl⟩
    exact (coefficientFilterProjectivizationEquiv (identityRepresentation n)
      (identity_isIrreducible n) p).property
  · intro hU
    obtain ⟨p, hp⟩ := (coefficientFilterProjectivizationEquiv (identityRepresentation n)
      (identity_isIrreducible n)).surjective ⟨U, hU⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- Norming profiles are pulled back from literal membership in actual filters. -/
def normingProfile (n : ℕ) [NeZero n] (a : Algebra n) : Set (RayPair n) :=
  {p | a ∈ (coefficientFilter n p : Set (Algebra n))}

@[simp]
theorem mem_normingProfile (n : ℕ) [NeZero n] (a : Algebra n) (p : RayPair n) :
    p ∈ normingProfile n a ↔
      ‖inner ℂ p.2.unitRepresentative (a p.1.unitRepresentative)‖ = ‖a‖ := Iff.rfl

@[simp]
theorem normingProfile_zero (n : ℕ) [NeZero n] :
    normingProfile n (0 : Algebra n) = Set.univ := by
  ext p
  simp

theorem normingProfile_smul (n : ℕ) [NeZero n] (a : Algebra n) (c : ℂ) (hc : c ≠ 0) :
    normingProfile n (c • a) = normingProfile n a := by
  ext p
  simp only [mem_normingProfile, ContinuousLinearMap.smul_apply, inner_smul_right,
    norm_mul, norm_smul]
  constructor
  · exact fun h => mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) h
  · exact congrArg (fun t : ℝ => ‖c‖ * t)

/-- An actual norm-one rank-one operator privately norms one coordinate point. -/
def rankOneWitness (n : ℕ) [NeZero n] (p : RayPair n) : Algebra n :=
  InnerProductSpace.rankOne ℂ p.2.unitRepresentative p.1.unitRepresentative

@[simp]
theorem norm_rankOneWitness (n : ℕ) [NeZero n] (p : RayPair n) :
    ‖rankOneWitness n p‖ = 1 := by
  simp [rankOneWitness, InnerProductSpace.norm_rankOne]

theorem normingProfile_rankOneWitness (n : ℕ) [NeZero n] (p : RayPair n) :
    normingProfile n (rankOneWitness n p) = {p} := by
  ext q
  rw [mem_normingProfile, norm_rankOneWitness, Set.mem_singleton_iff]
  have heval :
      ‖inner ℂ q.2.unitRepresentative (rankOneWitness n p q.1.unitRepresentative)‖ =
        ‖inner ℂ p.1.unitRepresentative q.1.unitRepresentative‖ *
          ‖inner ℂ q.2.unitRepresentative p.2.unitRepresentative‖ := by
    simp [rankOneWitness, InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul]
  rw [heval]
  constructor
  · intro h
    have h₁ : ‖inner ℂ p.1.unitRepresentative q.1.unitRepresentative‖ ≤ 1 := by
      simpa using norm_inner_le_norm p.1.unitRepresentative q.1.unitRepresentative
    have h₂ : ‖inner ℂ q.2.unitRepresentative p.2.unitRepresentative‖ ≤ 1 := by
      simpa using norm_inner_le_norm q.2.unitRepresentative p.2.unitRepresentative
    have h₁0 := norm_nonneg (inner ℂ p.1.unitRepresentative q.1.unitRepresentative)
    have h₂0 := norm_nonneg (inner ℂ q.2.unitRepresentative p.2.unitRepresentative)
    have he₁ : ‖inner ℂ p.1.unitRepresentative q.1.unitRepresentative‖ = 1 := by
      have := mul_le_mul_of_nonneg_left h₂ h₁0
      nlinarith
    have he₂ : ‖inner ℂ q.2.unitRepresentative p.2.unitRepresentative‖ = 1 := by
      have := mul_le_mul_of_nonneg_right h₁ h₂0
      nlinarith
    apply Prod.ext
    · apply Eq.symm
      apply (Projectivization.transitionProbability_eq_one_iff p.1 q.1).mp
      simp [Projectivization.transitionProbability_unitRepresentative, he₁]
    · apply (Projectivization.transitionProbability_eq_one_iff q.2 p.2).mp
      simp [Projectivization.transitionProbability_unitRepresentative, he₂]
  · rintro rfl
    simp [inner_self_eq_norm_sq_to_K]

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
