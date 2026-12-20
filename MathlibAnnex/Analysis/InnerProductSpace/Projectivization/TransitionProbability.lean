/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitRepresentative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Transition probabilities of complex projective rays

The definition is on the existing projective quotient. The evaluation theorem
uses arbitrary nonzero representatives, and has no completeness or dimension
hypothesis. In particular the chosen unit representatives are only an evaluation
device. The realization theorem uses an actual orthonormal pair in the ambient
space, so it also applies to a two-dimensional subspace of an arbitrary Hilbert
space.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem transitionRatio_smul_left (x y : H) {c : ℂ} (hc : c ≠ 0) :
    ‖inner ℂ (c • x) y‖ ^ 2 / (‖c • x‖ ^ 2 * ‖y‖ ^ 2) =
      ‖inner ℂ x y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  simp only [inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, mul_pow]
  rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

private theorem transitionRatio_smul_right (x y : H) {c : ℂ} (hc : c ≠ 0) :
    ‖inner ℂ x (c • y)‖ ^ 2 / (‖x‖ ^ 2 * ‖c • y‖ ^ 2) =
      ‖inner ℂ x y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  simp only [inner_smul_right, norm_mul, norm_smul, mul_pow]
  rw [mul_left_comm (‖x‖ ^ 2) (‖c‖ ^ 2),
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- The squared absolute normalized inner product of two complex rays. -/
def transitionProbability (p q : ℙ ℂ H) : ℝ :=
  ‖inner ℂ p.rep q.rep‖ ^ 2 / (‖p.rep‖ ^ 2 * ‖q.rep‖ ^ 2)

/-- Evaluation on arbitrary nonzero representatives, including all phases and
all nonzero changes of scale. -/
theorem transitionProbability_mk (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    transitionProbability (mk ℂ x hx) (mk ℂ y hy) =
      ‖inner ℂ x y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ x hx
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep ℂ y hy
  unfold transitionProbability
  rw [← ha, ← hb]
  change ‖inner ℂ ((a : ℂ) • x) ((b : ℂ) • y)‖ ^ 2 /
      (‖(a : ℂ) • x‖ ^ 2 * ‖(b : ℂ) • y‖ ^ 2) = _
  rw [transitionRatio_smul_left _ _ (Units.ne_zero a),
    transitionRatio_smul_right _ _ (Units.ne_zero b)]

theorem transitionProbability_mk_of_norm_eq_one (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    transitionProbability
      (mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)))
      (mk ℂ y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) =
      ‖inner ℂ x y‖ ^ 2 := by
  simp only [transitionProbability_mk, hx, hy, one_pow, one_mul, div_one]

theorem transitionProbability_unitRepresentative (p q : ℙ ℂ H) :
    transitionProbability p q =
      ‖inner ℂ p.unitRepresentative q.unitRepresentative‖ ^ 2 := by
  simpa only [mk_unitRepresentative] using
    transitionProbability_mk_of_norm_eq_one p.unitRepresentative q.unitRepresentative
      p.norm_unitRepresentative q.norm_unitRepresentative

theorem transitionProbability_comm (p q : ℙ ℂ H) :
    transitionProbability p q = transitionProbability q p := by
  rw [transitionProbability, transitionProbability, norm_inner_symm, mul_comm]

@[simp]
theorem transitionProbability_self (p : ℙ ℂ H) : transitionProbability p p = 1 := by
  rw [transitionProbability, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
  rw [show (‖p.rep‖ ^ 2) ^ 2 = ‖p.rep‖ ^ 2 * ‖p.rep‖ ^ 2 from pow_two _]
  exact div_self (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr p.rep_nonzero))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr p.rep_nonzero)))

theorem transitionProbability_nonneg (p q : ℙ ℂ H) : 0 ≤ transitionProbability p q :=
  div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem transitionProbability_le_one (p q : ℙ ℂ H) : transitionProbability p q ≤ 1 := by
  have hx : 0 < ‖p.rep‖ := norm_pos_iff.mpr p.rep_nonzero
  have hy : 0 < ‖q.rep‖ := norm_pos_iff.mpr q.rep_nonzero
  apply (div_le_one (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy))).2
  simpa only [mul_pow] using
    (sq_le_sq₀ (norm_nonneg (inner ℂ p.rep q.rep))
      (mul_nonneg (norm_nonneg p.rep) (norm_nonneg q.rep))).2
      (norm_inner_le_norm p.rep q.rep)

theorem transitionProbability_mem_Icc (p q : ℙ ℂ H) :
    transitionProbability p q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨transitionProbability_nonneg p q, transitionProbability_le_one p q⟩

theorem transitionProbability_eq_one_iff (p q : ℙ ℂ H) :
    transitionProbability p q = 1 ↔ p = q := by
  constructor
  · intro h
    have hd : ‖p.rep‖ ^ 2 * ‖q.rep‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr p.rep_nonzero))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr q.rep_nonzero))
    have hs := (div_eq_one_iff_eq hd).mp h
    have heq : ‖inner ℂ p.rep q.rep‖ = ‖p.rep‖ * ‖q.rep‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
        (by simpa only [mul_pow] using hs)
    obtain ⟨c, hc, hq⟩ := (norm_inner_eq_norm_iff p.rep_nonzero q.rep_nonzero).mp heq
    have hm := (mk_eq_mk_iff' ℂ q.rep p.rep q.rep_nonzero p.rep_nonzero).mpr
      ⟨c, hq.symm⟩
    simpa only [mk_rep] using hm.symm
  · rintro rfl
    exact transitionProbability_self p

theorem transitionProbability_mk_eq_zero_iff (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    transitionProbability (mk ℂ x hx) (mk ℂ y hy) = 0 ↔ inner ℂ x y = 0 := by
  rw [transitionProbability_mk, div_eq_zero_iff]
  have hd : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  simp only [hd, or_false, sq_eq_zero_iff, norm_eq_zero]

/-- The actual closed unit interval, with no regularity structure placed on a
reparametrization of transition probabilities. -/
abbrev TransitionValue := Set.Icc (0 : ℝ) 1

def transitionProbabilityValue (p q : ℙ ℂ H) : TransitionValue :=
  ⟨transitionProbability p q, transitionProbability_mem_Icc p q⟩

@[simp]
theorem coe_transitionProbabilityValue (p q : ℙ ℂ H) :
    (transitionProbabilityValue p q : ℝ) = transitionProbability p q := rfl

/-- Every value is attained on the line through an actual orthonormal pair.
The endpoints are included in the same construction. -/
theorem exists_transitionProbability_eq (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) (t : TransitionValue) :
    ∃ q : ℙ ℂ H,
      transitionProbability (mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))) q = t := by
  let z : H := (Real.sqrt t : ℂ) • x + (Real.sqrt (1 - t) : ℂ) • y
  have hs : (Real.sqrt t) ^ 2 = (t : ℝ) := Real.sq_sqrt t.property.1
  have ht : (Real.sqrt (1 - t)) ^ 2 = 1 - (t : ℝ) :=
    Real.sq_sqrt (sub_nonneg.mpr t.property.2)
  have horth : inner ℂ ((Real.sqrt t : ℂ) • x)
      ((Real.sqrt (1 - t) : ℂ) • y) = 0 := by
    simp only [inner_smul_left, inner_smul_right, hxy, mul_zero]
  have hzsq : ‖z‖ ^ 2 = 1 := by
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← pow_two, ← pow_two]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hx, hy, mul_one]
    linarith
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hinner : inner ℂ x z = (Real.sqrt t : ℂ) := by
    simp only [z, inner_add_right, inner_smul_right, hxy,
      inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, Complex.ofReal_one, one_pow,
      mul_one, mul_zero, add_zero]
  refine ⟨mk ℂ z (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)), ?_⟩
  rw [transitionProbability_mk_of_norm_eq_one x z hx hz, hinner]
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using hs

theorem surjective_transitionProbabilityValue (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℂ x y = 0) :
    Function.Surjective (fun pq : ℙ ℂ H × ℙ ℂ H => transitionProbabilityValue pq.1 pq.2) := by
  intro t
  obtain ⟨q, hq⟩ := exists_transitionProbability_eq x y hx hy hxy t
  exact ⟨⟨mk ℂ x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)), q⟩, Subtype.ext hq⟩

/-- A linear isometry acts on transition probabilities without any dimension
or surjectivity assumption. -/
theorem transitionProbability_map (U : H →ₗᵢ[ℂ] K) (p q : ℙ ℂ H) :
    transitionProbability (map U.toLinearMap U.injective p)
      (map U.toLinearMap U.injective q) = transitionProbability p q := by
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  simp only [map_mk, transitionProbability_mk, LinearIsometry.coe_toLinearMap, U.inner_map_map, U.norm_map]

/-- The actual ray equivalence of a complex linear isometric equivalence. -/
def ofLinearIsometryEquiv (U : H ≃ₗᵢ[ℂ] K) : ℙ ℂ H ≃ ℙ ℂ K where
  toFun := map U.toLinearEquiv.toLinearMap U.injective
  invFun := map U.symm.toLinearEquiv.toLinearMap U.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h x hx =>
    simp only [map_mk]
    change mk ℂ (U.symm (U x)) _ = mk ℂ x hx
    simp only [U.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with | h x hx =>
    simp only [map_mk]
    change mk ℂ (U (U.symm x)) _ = mk ℂ x hx
    simp only [U.apply_symm_apply]

@[simp]
theorem transitionProbability_ofLinearIsometryEquiv (U : H ≃ₗᵢ[ℂ] K)
    (p q : ℙ ℂ H) :
    transitionProbability (ofLinearIsometryEquiv U p) (ofLinearIsometryEquiv U q) =
      transitionProbability p q :=
  transitionProbability_map U.toLinearIsometry p q

end Projectivization
