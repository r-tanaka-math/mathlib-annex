/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.WignerLowDimension

/-!
# Wigner's theorem for arbitrary complex Hilbert spaces

A bijection of the existing ray spaces preserving numeric transition
probabilities is induced by a unitary or an antiunitary equivalence. The source
and target have independent universes. No separability, ambient finite
dimensionality, nontriviality or rank lower bound is an input assumption.

The proof separates algebraic rank at least three from ranks zero, one and two.
The rank-two proof is a direct affine-pencil calculation; the rank-three
semilinear provider is not used for it. Every realization equality is an equality
of maps on the entire ray space, not only on basis rays.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- General Wigner realization, including the zero-, one- and two-dimensional
cases. In particular no countability of an orthonormal basis is assumed. -/
theorem exists_linearIsometryEquiv_or_conjLinearIsometryEquiv
    [CompleteSpace H] [CompleteSpace K]
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q) :
    (∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) := by
  classical
  by_cases hdim : 3 ≤ Module.rank ℂ H
  · exact Wigner.unitary_or_antiunitary_of_three_le_rank e he hdim
  have hlt : Module.rank ℂ H < 3 := lt_of_not_ge hdim
  letI : FiniteDimensional ℂ H := Module.rank_lt_aleph0_iff.mp
    (hlt.trans (by simp))
  have hn : Module.finrank ℂ H < 3 := FiniteDimensional.finrank_lt_iff_rank_lt.mpr hlt
  have hcases : Module.finrank ℂ H = 0 ∨ Module.finrank ℂ H = 1 ∨
      Module.finrank ℂ H = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    let b : OrthonormalBasis (Fin 0) ℂ H :=
      (stdOrthonormalBasis ℂ H).reindex (finCongr h0)
    exact Wigner.unitary_of_zero_basis e he b.toBasis
  · left
    let b : OrthonormalBasis (Fin 1) ℂ H :=
      (stdOrthonormalBasis ℂ H).reindex (finCongr h1)
    exact Wigner.unitary_of_one_basis e he b
  · let b : OrthonormalBasis (Fin 2) ℂ H :=
      (stdOrthonormalBasis ℂ H).reindex (finCongr h2)
    exact Wigner.unitary_or_antiunitary_of_two_basis e he b

/-- A ray space with at most one point always admits a complex-linear
realization. The dimension bound is derived from equality of actual rays;
no rank or nontriviality premise is added. This also covers the empty ray space. -/
theorem exists_linearIsometryEquiv_of_subsingleton_projectivization
    [Subsingleton (ℙ ℂ H)]
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q) :
    ∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : H, ∀ y : H, ∃ c : ℂ, c • x = y := by
    by_cases hH : ∃ x : H, x ≠ 0
    · obtain ⟨x, hx⟩ := hH
      refine ⟨x, fun y => ?_⟩
      by_cases hy : y = 0
      · exact ⟨0, by simp only [zero_smul, hy]⟩
      exact (mk_eq_mk_iff' ℂ y x hy hx).mp (Subsingleton.elim _ _)
    · refine ⟨0, fun y => ⟨0, ?_⟩⟩
      have hy : y = 0 := by
        by_contra hy
        exact hH ⟨y, hy⟩
      simp only [smul_zero, hy]
  have hdim : Module.rank ℂ H ≤ 1 := rank_le_one x hx
  letI : FiniteDimensional ℂ H := Module.rank_lt_aleph0_iff.mp
    (hdim.trans_lt Cardinal.one_lt_aleph0)
  have hn : Module.finrank ℂ H ≤ 1 := finrank_le_one x hx
  have hcases : Module.finrank ℂ H = 0 ∨ Module.finrank ℂ H = 1 := by omega
  rcases hcases with h0 | h1
  · let b : OrthonormalBasis (Fin 0) ℂ H :=
      (stdOrthonormalBasis ℂ H).reindex (finCongr h0)
    exact Wigner.unitary_of_zero_basis e he b.toBasis
  · let b : OrthonormalBasis (Fin 1) ℂ H :=
      (stdOrthonormalBasis ℂ H).reindex (finCongr h1)
    exact Wigner.unitary_of_one_basis e he b

/-- Evaluation of the same unitary or antiunitary on every nonzero vector. -/
theorem exists_linearIsometryEquiv_or_conjLinearIsometryEquiv_mk
    [CompleteSpace H] [CompleteSpace K]
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ (x : H) (hx : x ≠ 0),
      e (mk ℂ x hx) = mk ℂ (U x) (by simpa only [map_zero] using U.injective.ne hx)) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ (x : H) (hx : x ≠ 0),
        e (mk ℂ x hx) = mk ℂ (U x) (by simpa only [map_zero] using U.injective.ne hx)) := by
  rcases exists_linearIsometryEquiv_or_conjLinearIsometryEquiv e he with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact Or.inl ⟨U, fun x hx => (congrFun hU (mk ℂ x hx)).symm⟩
  · exact Or.inr ⟨U, fun x hx => (congrFun hU (mk ℂ x hx)).symm⟩

/-- The inverse ray action belongs to the inverse of the very same realizing
equivalence. No second choice of a Wigner realization is made. -/
theorem symm_mk_eq_of_linearIsometryEquiv_map_eq
    {σ τ : ℂ →+* ℂ} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : ℙ ℂ H ≃ ℙ ℂ K) (U : H ≃ₛₗᵢ[σ] K)
    (hU : Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e)
    (y : K) (hy : y ≠ 0) :
    e.symm (mk ℂ y hy) =
      mk ℂ (U.symm y) (by simpa only [map_zero] using U.symm.injective.ne hy) := by
  apply e.injective
  rw [e.apply_symm_apply]
  have h := congrFun hU
    (mk ℂ (U.symm y) (by simpa only [map_zero] using U.symm.injective.ne hy))
  simp only [Projectivization.map_mk] at h
  change mk ℂ (U (U.symm y)) _ = _ at h
  simpa only [U.apply_symm_apply] using h

end Projectivization
