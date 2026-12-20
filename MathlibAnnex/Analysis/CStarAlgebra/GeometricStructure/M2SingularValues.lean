/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FiniteOperatorNormingLocus
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2NormingFibers
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# The two actual singular values and the M₂ norming alternatives

This file connects the earlier geometric proof to Mathlib's actual
`LinearMap.singularValues`. Equal singular values make the positive adjoint
product scalar by its orthonormal eigenbasis. Distinct singular values rule
out the scalar-unitary alternative. No decomposition is assumed as input.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

theorem adjoint_comp_self_eq_of_singularValues_eq (a : Algebra 2)
    (hs : a.toLinearMap.singularValues 0 = a.toLinearMap.singularValues 1) :
    a.adjoint.comp a = (a.toLinearMap.singularValues 0 : ℂ) ^ 2 •
      ContinuousLinearMap.id ℂ (Hilbert 2) := by
  let hn : Module.finrank ℂ (Hilbert 2) = 2 := by simp [Hilbert]
  let hsym := a.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hsym.eigenvectorBasis hn
  have hsall (i : Fin 2) :
      a.toLinearMap.singularValues (i : ℕ) = a.toLinearMap.singularValues 0 := by
    fin_cases i
    · rfl
    · exact hs.symm
  have heigen (i : Fin 2) :
      hsym.eigenvalues hn i = a.toLinearMap.singularValues 0 ^ 2 := by
    rw [← a.toLinearMap.sq_singularValues_fin hn i, hsall]
  have hlin : (a.adjoint.comp a).toLinearMap =
      (a.toLinearMap.singularValues 0 : ℂ) ^ 2 • LinearMap.id := by
    apply b.toBasis.ext
    intro i
    have hi := hsym.apply_eigenvectorBasis hn i
    change a.adjoint (a (b i)) = (hsym.eigenvalues hn i : ℂ) • b i at hi
    change a.adjoint (a (b i)) = (a.toLinearMap.singularValues 0 : ℂ) ^ 2 • b i
    simpa only [heigen, Complex.ofReal_pow] using hi
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f : Hilbert 2 →ₗ[ℂ] Hilbert 2 => f x) hlin

theorem norm_apply_of_adjoint_comp_self (a : Algebra 2) (r : ℝ) (hr : 0 ≤ r)
    (h : a.adjoint.comp a = (r : ℂ) ^ 2 • ContinuousLinearMap.id ℂ (Hilbert 2))
    (x : Hilbert 2) : ‖a x‖ = r * ‖x‖ := by
  have hx := congrArg (fun f : Algebra 2 => f x) h
  change a.adjoint (a x) = (r : ℂ) ^ 2 • x at hx
  have hi := congrArg (inner ℂ x) hx
  rw [a.adjoint_inner_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  change (‖a x‖ : ℂ) ^ 2 = (r : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 at hi
  have hre := congrArg Complex.re hi
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  nlinarith [norm_nonneg (a x), mul_nonneg hr (norm_nonneg x)]

theorem singularValues_fin_smul_unitary (c : ℂ)
    (U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2) (i : Fin 2) :
    (c • U.toContinuousLinearMap).toLinearMap.singularValues (i : ℕ) = ‖c‖ := by
  let a : Algebra 2 := c • U.toContinuousLinearMap
  let hn : Module.finrank ℂ (Hilbert 2) = 2 := by simp [Hilbert]
  let hsym := a.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hsym.eigenvectorBasis hn
  have hbn : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hi := hsym.apply_eigenvectorBasis hn i
  change a.adjoint (a (b i)) = (hsym.eigenvalues hn i : ℂ) • b i at hi
  have hi' := congrArg (inner ℂ (b i)) hi
  rw [a.adjoint_inner_right, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hbn, mul_one, inner_self_eq_norm_sq_to_K] at hi'
  change (‖a (b i)‖ : ℂ) ^ 2 = (hsym.eigenvalues hn i : ℂ) at hi'
  have hre := congrArg Complex.re hi'
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have han : ‖a (b i)‖ = ‖c‖ := by
    simp [a, ContinuousLinearMap.smul_apply, norm_smul, hbn]
  rw [han, ← a.toLinearMap.sq_singularValues_fin hn i] at hre
  change a.toLinearMap.singularValues (i : ℕ) = ‖c‖
  nlinarith [a.toLinearMap.singularValues_nonneg (i : ℕ), norm_nonneg c]

theorem exists_positive_smul_unitary_of_singularValues_eq (a : Algebra 2) (ha : a ≠ 0)
    (hs : a.toLinearMap.singularValues 0 = a.toLinearMap.singularValues 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Hilbert 2 ≃ₗᵢ[ℂ] Hilbert 2,
      a = (r : ℂ) • U.toContinuousLinearMap ∧ normingProfile 2 a = unitaryGraph U := by
  let r := a.toLinearMap.singularValues 0
  have hr : 0 ≤ r := a.toLinearMap.singularValues_nonneg 0
  have hnorm (x : Hilbert 2) : ‖a x‖ = r * ‖x‖ :=
    norm_apply_of_adjoint_comp_self a r hr
      (adjoint_comp_self_eq_of_singularValues_eq a hs) x
  obtain ⟨x, hx, hax⟩ := exists_unit_norming_vector 2 a
  have hnr : ‖a‖ = r := by simpa only [hax, hx, mul_one] using hnorm x
  have hrpos : 0 < r := hnr ▸ norm_pos_iff.mpr ha
  have hrne : r ≠ 0 := ne_of_gt hrpos
  let R : Algebra 2 := ((r⁻¹ : ℝ) : ℂ) • a
  let V : Hilbert 2 →ₗᵢ[ℂ] Hilbert 2 :=
    { R.toLinearMap with
      norm_map' := by
        intro y
        change ‖((r⁻¹ : ℝ) : ℂ) • a y‖ = ‖y‖
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hr), hnorm]
        rw [← mul_assoc, inv_mul_cancel₀ hrne, one_mul] }
  let U := V.toLinearIsometryEquiv rfl
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hrne
  have haU : a = (r : ℂ) • U.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    change a y = (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • a y)
    simp [smul_smul, hrC]
  refine ⟨r, hrpos, U, haU, ?_⟩
  rw [haU, normingProfile_smul 2 _ _ hrC, normingProfile_unitary]

theorem normingProfile_singleton_of_singularValues_ne (a : Algebra 2) (ha : a ≠ 0)
    (hs : a.toLinearMap.singularValues 0 ≠ a.toLinearMap.singularValues 1) :
    ∃ p : RayPair 2, normingProfile 2 a = {p} := by
  rcases normingProfile_trichotomy a with hwhole | hsingle | ⟨U, hgraph⟩
  · exact (ha ((normingProfile_eq_univ_iff a).mp hwhole)).elim
  · exact hsingle
  · obtain ⟨c, hc, rfl⟩ := (normingProfile_eq_unitaryGraph_iff U a).mp hgraph
    exact (hs ((singularValues_fin_smul_unitary c U 0).trans
      (singularValues_fin_smul_unitary c U 1).symm)).elim

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
