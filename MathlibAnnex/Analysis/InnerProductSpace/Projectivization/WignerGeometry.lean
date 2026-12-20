/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability
import MathlibAnnex.LinearAlgebra.Projectivization.FiniteSpan
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Orthogonal and affine-pencil calculations for Wigner's theorem

Finite projective spans are characterized using their orthogonal annihilators.
Only the span of the given finite set is made finite dimensional. The ambient
Hilbert space and the universe of a second Hilbert space remain arbitrary.

The scalar lemma at the end uses the actual values of transition probabilities
on one projective line. It requires no continuity, measurability or algebraic
law for the scalar pencil map.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization.Wigner

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem transition_eq_zero_iff (p q : ℙ ℂ H) :
    transitionProbability p q = 0 ↔ inner ℂ p.rep q.rep = 0 := by
  simpa only [mk_rep] using
    transitionProbability_mk_eq_zero_iff p.rep q.rep p.rep_nonzero q.rep_nonzero

theorem preserves_orthogonality
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (p q : ℙ ℂ H) :
    inner ℂ (e p).rep (e q).rep = 0 ↔ inner ℂ p.rep q.rep = 0 := by
  rw [← transition_eq_zero_iff, ← transition_eq_zero_iff, he]

theorem preserves_transition_symm
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (p q : ℙ ℂ K) :
    transitionProbability (e.symm p) (e.symm q) = transitionProbability p q := by
  simpa only [e.apply_symm_apply] using (he (e.symm p) (e.symm q)).symm

/-- Finite spans are their double orthogonal annihilators. This includes the
empty span and does not assume the ambient space is finite dimensional. -/
theorem mem_finite_span_iff_orthogonal (S : Set (ℙ ℂ H)) (hS : S.Finite)
    (p : ℙ ℂ H) :
    p ∈ Projectivization.Subspace.span S ↔
      ∀ q : ℙ ℂ H, (∀ r ∈ S, transitionProbability r q = 0) →
        transitionProbability p q = 0 := by
  let M : Submodule ℂ H := Submodule.span ℂ (Projectivization.rep '' S)
  letI : FiniteDimensional ℂ M :=
    FiniteDimensional.span_of_finite ℂ (hS.image Projectivization.rep)
  have hmem : p ∈ Projectivization.Subspace.span S ↔ p.rep ∈ M := by
    simpa only [M, Projectivization.Subspace.submodule_span_eq_span_rep_image,
      mk_rep] using
      (Projectivization.Subspace.mem_submodule_iff
        (Projectivization.Subspace.span S) p.rep_nonzero).symm
  rw [hmem]
  constructor
  · intro hp q hq
    apply (transition_eq_zero_iff p q).2
    have hle : M ≤ (ℂ ∙ q.rep)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((transition_eq_zero_iff r q).mp (hq r hr))
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hp)
  · intro hp
    rw [← M.orthogonal_orthogonal]
    apply (Mᗮ.mem_orthogonal p.rep).mpr
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    let q : ℙ ℂ H := mk ℂ y hy0
    have hq : ∀ r ∈ S, transitionProbability r q = 0 := by
      intro r hr
      rw [← r.mk_rep]
      apply (transitionProbability_mk_eq_zero_iff _ _ _ _).2
      exact (M.mem_orthogonal y).mp hy r.rep
        (Submodule.subset_span ⟨r, hr, rfl⟩)
    have hz := hp q hq
    rw [← p.mk_rep] at hz
    exact inner_eq_zero_symm.mp
      ((transitionProbability_mk_eq_zero_iff _ _ _ _).mp hz)

/-- Numeric transition preservation supplies both directions of finite-span
incidence, including in nonseparable Hilbert spaces. -/
theorem finite_span_iff
    (e : ℙ ℂ H ≃ ℙ ℂ K)
    (he : ∀ p q, transitionProbability (e p) (e q) = transitionProbability p q)
    (S : Set (ℙ ℂ H)) (hS : S.Finite) (p : ℙ ℂ H) :
    p ∈ Projectivization.Subspace.span S ↔
      e p ∈ Projectivization.Subspace.span (e '' S) := by
  rw [mem_finite_span_iff_orthogonal S hS,
    mem_finite_span_iff_orthogonal (e '' S) (hS.image e)]
  constructor
  · intro hp q hq
    obtain ⟨q, rfl⟩ := e.surjective q
    rw [he]
    apply hp q
    intro r hr
    simpa only [he] using hq (e r) ⟨r, hr, rfl⟩
  · intro hp q hq
    rw [← he]
    apply hp (e q)
    rintro _ ⟨r, hr, rfl⟩
    simpa only [he] using hq r hr

theorem orthogonal_pencil_ne_zero (x y : H) (hx : x ≠ 0)
    (hxy : inner ℂ x y = 0) (z : ℂ) : x + z • y ≠ 0 := by
  intro h
  have ht := congrArg (fun v : H => inner ℂ x v) h
  have : inner ℂ x x = 0 := by
    simpa only [inner_add_right, inner_smul_right, hxy, mul_zero, add_zero,
      inner_zero_right] using ht
  exact hx (inner_self_eq_zero.mp this)

theorem norm_orthogonal_pencil_sq (x y : H) (hxy : inner ℂ x y = 0) (z : ℂ) :
    ‖x + z • y‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hxy, mul_zero,
    show RCLike.re (0 : ℂ) = 0 from rfl, mul_zero, add_zero, norm_smul, mul_pow]

theorem transition_orthogonal_pencil (x y : H) (hx : x ≠ 0)
    (hxy : inner ℂ x y = 0) (z : ℂ) :
    transitionProbability (mk ℂ x hx)
      (mk ℂ (x + z • y) (orthogonal_pencil_ne_zero x y hx hxy z)) =
      ‖x‖ ^ 2 / (‖x‖ ^ 2 + ‖z‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [transitionProbability_mk, inner_add_right, inner_smul_right, hxy,
    mul_zero, add_zero, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
    norm_orthogonal_pencil_sq x y hxy]
  have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring,
    mul_div_mul_left _ _ hx']

theorem transition_orthogonal_pencil_of_norm_eq (x y : H) (hx : x ≠ 0)
    (hxy : inner ℂ x y = 0) (hn : ‖x‖ = ‖y‖) (z : ℂ) :
    transitionProbability (mk ℂ x hx)
      (mk ℂ (x + z • y) (orthogonal_pencil_ne_zero x y hx hxy z)) =
      1 / (1 + ‖z‖ ^ 2) := by
  rw [transition_orthogonal_pencil x y hx hxy z, ← hn]
  have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hz : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd : ‖x‖ ^ 2 + ‖z‖ ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp [hx', hz, hd]
  <;> ring

theorem transition_orthogonal_pencils (x y : H) (hx : x ≠ 0)
    (hxy : inner ℂ x y = 0) (hn : ‖x‖ = ‖y‖) (z w : ℂ) :
    transitionProbability
      (mk ℂ (x + z • y) (orthogonal_pencil_ne_zero x y hx hxy z))
      (mk ℂ (x + w • y) (orthogonal_pencil_ne_zero x y hx hxy w)) =
      ‖1 + star z * w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have hyx : inner ℂ y x = 0 := inner_eq_zero_symm.mpr hxy
  have hi : inner ℂ (x + z • y) (x + w • y) =
      (‖x‖ : ℂ) ^ 2 * (1 + star z * w) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hxy, hyx, mul_zero, zero_add, add_zero, inner_self_eq_norm_sq_to_K, starRingEnd_apply,
      show ∀ r : ℝ, (RCLike.ofReal r : ℂ) = Complex.ofReal r from fun _ => rfl, ← hn]
    ring
  rw [transitionProbability_mk, hi, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), mul_pow,
    norm_orthogonal_pencil_sq x y hxy z, norm_orthogonal_pencil_sq x y hxy w, ← hn]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hw : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hdz : ‖x‖ ^ 2 + ‖z‖ ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  have hdw : ‖x‖ ^ 2 + ‖w‖ ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp [hx', hz, hw, hdz, hdw]
  <;> ring

/-- The scalar coordinate on a complex projective line is determined by its
transition values with the rays of `e₀`, `e₀+e₁` and `e₀+i e₁`. -/
theorem scalar_pencil_rigidity (s : ℂ → ℂ) (h1 : s 1 = 1)
    (hn : ∀ z, ‖s z‖ = ‖z‖)
    (hp : ∀ z w, ‖1 + star (s z) * s w‖ = ‖1 + star z * w‖) :
    (∀ z, s z = z) ∨ (∀ z, s z = star z) := by
  have hnorm (z : ℂ) : (s z).re ^ 2 + (s z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (hn z)
    simp only [Complex.sq_norm, Complex.normSq_apply] at h
    simpa only [pow_two] using h
  have hre (z : ℂ) : (s z).re = z.re := by
    have h := congrArg (fun r : ℝ => r ^ 2) (hp 1 z)
    rw [h1] at h
    simp only [star_one, one_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h
    nlinarith [hnorm z]
  have hIre : (s Complex.I).re = 0 := by simpa using hre Complex.I
  have hIim : (s Complex.I).im = 1 ∨ (s Complex.I).im = -1 := by
    have h := hnorm Complex.I
    simp only [Complex.I_re, Complex.I_im, hIre, zero_pow, one_pow, zero_add] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg).mp (show (s Complex.I).im ^ 2 = (1 : ℝ) ^ 2 by
      simpa using h)
  rcases hIim with hI | hI
  · left
    intro z
    apply Complex.ext (hre z)
    have h := congrArg (fun r : ℝ => r ^ 2) (hp Complex.I z)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, hIre, hI] at h
    nlinarith [hnorm z, hre z]
  · right
    intro z
    apply Complex.ext
    · simpa only [Complex.star_def, Complex.conj_re] using hre z
    · have h := congrArg (fun r : ℝ => r ^ 2) (hp Complex.I z)
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, hIre, hI] at h
      simp only [Complex.star_def, Complex.conj_im]
      nlinarith [hnorm z, hre z]

/-- Continuity is a consequence of the modulus identity, not a hypothesis. -/
theorem scalar_ringEquiv_continuous (σ : ℂ ≃+* ℂ) (hσ : ∀ z, ‖σ z‖ = ‖z‖) :
    Continuous (σ : ℂ → ℂ) := by
  have hi : Isometry (σ : ℂ → ℂ) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simpa only [dist_eq_norm, ← map_sub] using hσ (x - y)
  exact hi.continuous

/-- The real scalars are fixed. The reused `map_real_smul` theorem proves this
by rational density for a continuous additive map. -/
theorem scalar_ringEquiv_map_real (σ : ℂ ≃+* ℂ) (hσ : ∀ z, ‖σ z‖ = ‖z‖)
    (r : ℝ) : σ (r : ℂ) = (r : ℂ) := by
  have h := map_real_smul σ (scalar_ringEquiv_continuous σ hσ) r (1 : ℂ)
  simpa only [map_one, Complex.real_smul, mul_one] using h

/-- Modulus-preserving complex automorphisms are continuous, so the existing
real-algebra/`i` classification applies. No regularity is assumed in the input. -/
theorem scalar_ringEquiv_eq_id_or_conj (σ : ℂ ≃+* ℂ) (hσ : ∀ z, ‖σ z‖ = ‖z‖) :
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ := by
  simpa only [Complex.star_def] using
    (Complex.ringHom_eq_id_or_conj_of_continuous (scalar_ringEquiv_continuous σ hσ))

end Projectivization.Wigner
