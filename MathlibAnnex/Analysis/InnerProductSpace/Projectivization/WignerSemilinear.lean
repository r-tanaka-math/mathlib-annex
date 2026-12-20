/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.WignerGeometry
import MathlibAnnex.Analysis.InnerProductSpace.ConjLinearIsometry
import MathlibAnnex.LinearAlgebra.Projectivization.Semilinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Norm normalization of semilinear Wigner realizations -/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization.Wigner

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

local instance semilinearRingHomInvPair (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance semilinearRingHomInvPairSymm (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

theorem realizes_mk (e : ℙ ℂ H ≃ ℙ ℂ K) (σ : ℂ ≃+* ℂ)
    (U : H ≃ₛₗ[σ.toRingHom] K)
    (hU : Projectivization.map U.toLinearMap U.injective = e) (x : H) (hx : x ≠ 0) :
    e (mk ℂ x hx) = mk ℂ (U x) (by simpa only [map_zero] using U.injective.ne hx) :=
  (congrFun hU (mk ℂ x hx)).symm

theorem semilinear_inner_eq_zero
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (σ : ℂ ≃+* ℂ) (U : H ≃ₛₗ[σ.toRingHom] K)
    (hU : Projectivization.map U.toLinearMap U.injective = e)
    (x y : H) (hxy : inner ℂ x y = 0) : inner ℂ (U x) (U y) = 0 := by
  by_cases hx : x = 0
  · rw [hx, show U 0 = 0 from map_zero U, inner_zero_left]
  by_cases hy : y = 0
  · rw [hy, show U 0 = 0 from map_zero U, inner_zero_right]
  apply (transitionProbability_mk_eq_zero_iff (U x) (U y) _ _).mp
  rw [← realizes_mk e σ U hU x hx, ← realizes_mk e σ U hU y hy, he]
  exact (transitionProbability_mk_eq_zero_iff x y hx hy).mpr hxy

/-- Equal-norm orthogonal vectors remain equal in norm. Orthogonality of
`x+y` and `x-y` proves this before the scalar automorphism is classified. -/
theorem semilinear_norm_eq_of_orthogonal
    (σ : ℂ ≃+* ℂ) (U : H ≃ₛₗ[σ.toRingHom] K)
    (ho : ∀ x y, inner ℂ x y = 0 → inner ℂ (U x) (U y) = 0)
    (x y : H) (hxy : inner ℂ x y = 0) (hn : ‖x‖ = ‖y‖) : ‖U x‖ = ‖U y‖ := by
  have hyx := inner_eq_zero_symm.mpr hxy
  have hsum : inner ℂ (x + y) (x - y) = 0 := by
    simp only [inner_add_left, inner_sub_right, hxy, hyx,
      inner_self_eq_norm_sq_to_K, hn]
    ring
  have hi := ho (x + y) (x - y) hsum
  rw [map_add, map_sub] at hi
  have hUxUy := ho x y hxy
  have hUyUx := ho y x hyx
  have hs := congrArg (RCLike.re (K := ℂ)) hi
  simp only [inner_add_left, inner_sub_right, hUxUy, hUyUx,
    inner_self_eq_norm_sq_to_K, map_add, map_sub, map_zero, RCLike.re_ofReal_pow] at hs
  nlinarith [norm_nonneg (U x), norm_nonneg (U y)]

/-- Transition values on one orthogonal pencil force modulus preservation of
the scalar automorphism. No scalar continuity is used. -/
theorem semilinear_scalar_norm
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (σ : ℂ ≃+* ℂ) (U : H ≃ₛₗ[σ.toRingHom] K)
    (hU : Projectivization.map U.toLinearMap U.injective = e)
    (x y : H) (hx : x ≠ 0) (hxy : inner ℂ x y = 0) (hn : ‖x‖ = ‖y‖) :
    ∀ z : ℂ, ‖σ z‖ = ‖z‖ := by
  have ho := semilinear_inner_eq_zero e he σ U hU
  have hxy' := ho x y hxy
  have hn' := semilinear_norm_eq_of_orthogonal σ U ho x y hxy hn
  have hx' : U x ≠ 0 := by simpa only [map_zero] using U.injective.ne hx
  intro z
  have ht := he (mk ℂ x hx)
    (mk ℂ (x + z • y) (orthogonal_pencil_ne_zero x y hx hxy z))
  rw [realizes_mk e σ U hU, realizes_mk e σ U hU] at ht
  simp only [map_add, map_smulₛₗ] at ht
  rw [transition_orthogonal_pencil_of_norm_eq (U x) (U y) hx' hxy' hn',
    transition_orthogonal_pencil_of_norm_eq x y hx hxy hn] at ht
  have hs : 1 + ‖σ z‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    simpa only [one_div, inv_inj] using! ht
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

/-- Once the scalar automorphism preserves modulus, orthogonality determines
a common positive norm ratio on every vector, not merely on the basis. -/
theorem semilinear_norm_scale
    (σ : ℂ ≃+* ℂ) (U : H ≃ₛₗ[σ.toRingHom] K)
    (hσ : ∀ z : ℂ, ‖σ z‖ = ‖z‖)
    (ho : ∀ x y, inner ℂ x y = 0 → inner ℂ (U x) (U y) = 0)
    (u : H) (hu : ‖u‖ = 1) : ∀ x : H, ‖U x‖ = ‖U u‖ * ‖x‖ := by
  have hσ' : ∀ z : ℂ, ‖σ.toRingHom z‖ = ‖z‖ := hσ
  have hperp (y : H) (hy : inner ℂ u y = 0) : ‖U y‖ = ‖U u‖ * ‖y‖ := by
    by_cases hy0 : y = 0
    · rw [hy0, show U 0 = 0 from map_zero U, norm_zero, norm_zero, mul_zero]
    let z : H := (‖y‖⁻¹ : ℂ) • y
    have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hy0
    have huz : inner ℂ u z = 0 := by simp only [z, inner_smul_right, hy, mul_zero]
    have heq := semilinear_norm_eq_of_orthogonal σ U ho u z huz (hu.trans hz.symm)
    have hnorm : ‖U z‖ = ‖y‖⁻¹ * ‖U y‖ := by
      simp only [z, map_smulₛₗ, norm_smul, hσ', norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg y)]
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    rw [hnorm] at heq
    calc
      ‖U y‖ = ‖y‖ * (‖y‖⁻¹ * ‖U y‖) := by rw [← mul_assoc, mul_inv_cancel₀ hyn, one_mul]
      _ = ‖y‖ * ‖U u‖ := by rw [← heq]
      _ = ‖U u‖ * ‖y‖ := mul_comm _ _
  intro x
  let a : ℂ := inner ℂ u x
  let y : H := x - a • u
  have hy : inner ℂ u y = 0 := by
    simp only [y, a, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hu, RCLike.ofReal_one, one_pow, mul_one, sub_self]
  have hx : x = a • u + y := by
    dsimp [y]
    abel
  have hxy : inner ℂ (a • u) y = 0 := by simp only [inner_smul_left, hy, mul_zero]
  have hUxy : inner ℂ (U (a • u)) (U y) = 0 := ho _ _ hxy
  have hsource : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hx, norm_add_sq (𝕜 := ℂ), hxy, RCLike.zero_re, mul_zero, add_zero,
      norm_smul, hu, mul_one]
  have htarget : ‖U x‖ ^ 2 = ‖a‖ ^ 2 * ‖U u‖ ^ 2 + (‖U u‖ * ‖y‖) ^ 2 := by
    rw [hx, map_add, norm_add_sq (𝕜 := ℂ), hUxy, RCLike.zero_re, mul_zero, add_zero,
      map_smulₛₗ, norm_smul, hσ', mul_pow, hperp y hy]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [htarget, mul_pow ‖U u‖ ‖x‖, hsource]
  ring

/-- A semilinear ray realization with a modulus-preserving scalar map has a
unitary or antiunitary normalization realizing the same prescribed ray map. -/
theorem unitary_or_antiunitary_of_semilinear
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (σ : ℂ ≃+* ℂ) (U : H ≃ₛₗ[σ.toRingHom] K)
    (hU : Projectivization.map U.toLinearMap U.injective = e)
    (hσ : ∀ z : ℂ, ‖σ z‖ = ‖z‖) (u : H) (hu : ‖u‖ = 1) :
    (∃ V : H ≃ₗᵢ[ℂ] K, Projectivization.map V.toLinearEquiv.toLinearMap V.injective = e) ∨
      (∃ V : H ≃ₗᵢ⋆[ℂ] K, Projectivization.map V.toLinearEquiv.toLinearMap V.injective = e) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hUu : U u ≠ 0 := by simpa only [map_zero] using U.injective.ne hu0
  have hc : ‖U u‖ ≠ 0 := norm_ne_zero_iff.mpr hUu
  have hcC : (‖U u‖⁻¹ : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hc
  let L := U.trans (LinearEquiv.smulOfNeZero ℂ K (‖U u‖⁻¹ : ℂ) hcC)
  have hscale := semilinear_norm_scale σ U hσ (semilinear_inner_eq_zero e he σ U hU) u hu
  let V : H ≃ₛₗᵢ[σ.toRingHom] K :=
    { L with
      norm_map' := by
        intro x
        change ‖(‖U u‖⁻¹ : ℂ) • U x‖ = ‖x‖
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), hscale x]
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] }
  have hV : Projectivization.map V.toLinearEquiv.toLinearMap V.injective = e := by
    funext p
    induction p using Projectivization.ind with
    | h x hx =>
      rw [Projectivization.map_mk]
      apply Eq.trans _ (realizes_mk e σ U hU x hx).symm
      exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(‖U u‖⁻¹ : ℂ), rfl⟩
  rcases scalar_ringEquiv_eq_id_or_conj σ hσ with hid | hconj
  · let W : H ≃ₗᵢ[ℂ] K :=
      { toLinearEquiv :=
          { V.toEquiv with
            map_add' := V.map_add
            map_smul' := by
              intro a x
              simpa only [hid, RingHom.id_apply] using! V.map_smulₛₗ a x }
        norm_map' := V.norm_map }
    left
    refine ⟨W, ?_⟩
    funext p
    induction p using Projectivization.ind with
    | h x hx => exact congrFun hV (mk ℂ x hx)
  · let W : H ≃ₗᵢ⋆[ℂ] K :=
      { toLinearEquiv :=
          { V.toEquiv with
            map_add' := V.map_add
            map_smul' := by
              intro a x
              simpa only [hconj] using! V.map_smulₛₗ a x }
        norm_map' := V.norm_map }
    right
    refine ⟨W, ?_⟩
    funext p
    induction p using Projectivization.ind with
    | h x hx => exact congrFun hV (mk ℂ x hx)

/-- Two actual unit orthogonal vectors inside an arbitrary rank-at-least-three
space. Only two algebraic basis vectors are used in this Gram--Schmidt step. -/
theorem exists_orthonormal_pair_of_three_le_rank (hdim : 3 ≤ Module.rank ℂ H) :
    ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℂ x y = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ H
  have hcard : (3 : Cardinal) ≤ Cardinal.mk (Module.Free.ChooseBasisIndex ℂ H) := by
    simpa only [Module.Free.rank_eq_card_chooseBasisIndex] using hdim
  obtain ⟨k⟩ : Nonempty (Fin 3 ↪ Module.Free.ChooseBasisIndex ℂ H) :=
    Cardinal.lift_mk_le'.mp (by simpa using hcard)
  have h01 : k 0 ≠ k 1 := k.injective.ne (by decide)
  let x : H := (‖b (k 0)‖⁻¹ : ℂ) • b (k 0)
  have hx : ‖x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (b.ne_zero (k 0))
  let w : H := b (k 1) - inner ℂ x (b (k 1)) • x
  have hw : w ≠ 0 := by
    intro hw
    have h := congrArg (fun z : H => b.repr z (k 1)) hw
    simp [w, x, h01, h01.symm] at h
  have hxw : inner ℂ x w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hx, RCLike.ofReal_one, one_pow, mul_one, sub_self]
  refine ⟨x, (‖w‖⁻¹ : ℂ) • w, hx, norm_smul_inv_norm (𝕜 := ℂ) hw, ?_⟩
  simp only [inner_smul_right, hxw, mul_zero]

/-- The rank-at-least-three branch uses the actual fixed semilinear provider,
then proves the scalar and norm conclusions which that provider does not assert. -/
theorem unitary_or_antiunitary_of_three_le_rank
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (hdim : 3 ≤ Module.rank ℂ H) :
    (∃ U : H ≃ₗᵢ[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, Projectivization.map U.toLinearEquiv.toLinearMap U.injective = e) := by
  obtain ⟨σ, U, hUvec⟩ := Projectivization.exists_semilinearEquiv_of_finite_span e
    (finite_span_iff e he) hdim
  have hU : Projectivization.map U.toLinearMap U.injective = e := by
    funext p
    induction p using Projectivization.ind with
    | h x hx => simpa only [Projectivization.map_mk] using! (hUvec x hx).symm
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_orthonormal_pair_of_three_le_rank hdim
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  exact unitary_or_antiunitary_of_semilinear e he σ U hU
    (semilinear_scalar_norm e he σ U hU x y hx0 hxy (hx.trans hy.symm)) x hx

end Projectivization.Wigner
