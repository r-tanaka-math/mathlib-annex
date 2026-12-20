/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Normed.GeometricStructure.FiniteSupOrthogonality
import Mathlib.Tactic

/-!
# Four-witness phase obstruction in a finite sup-norm corner

All six scalar multipliers may depend on the tested point. The contradiction
uses only four forward BJ relations; no global scalar multiplier, continuity,
additivity, or norm preservation of a proposed lifting is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate

namespace Complex

/-- Two nonzero complex numbers have a segment through zero exactly when
one is a strictly positive real multiple of the negative of the other. -/
theorem zero_mem_segment_neg_iff (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (0 : ℂ) ∈ segment ℝ p (-q) ↔
      ∃ t : ℝ, 0 < t ∧ p = (t : ℂ) * q := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hz⟩
    have ha0 : a ≠ 0 := by
      intro h
      have hb1 : b = 1 := by linarith
      have hq0 : q = 0 := by simpa [h, hb1] using hz
      exact hq hq0
    have hb0 : b ≠ 0 := by
      intro h
      have ha1 : a = 1 := by linarith
      exact hp (by simpa [h, ha1] using hz)
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
    have heq : (a : ℂ) * p = (b : ℂ) * q := by
      have hz' : (a : ℂ) * p - (b : ℂ) * q = 0 := by
        simpa [Complex.real_smul, mul_neg, sub_eq_add_neg] using hz
      exact sub_eq_zero.mp hz'
    refine ⟨b / a, div_pos hb' ha', ?_⟩
    apply (mul_left_cancel₀ haC)
    calc
      (a : ℂ) * p = (b : ℂ) * q := heq
      _ = (a : ℂ) * ((b / a : ℝ) : ℂ) * q := by
        push_cast
        field_simp [haC]
      _ = (a : ℂ) * (((b / a : ℝ) : ℂ) * q) := by ring
  · rintro ⟨t, ht, rfl⟩
    have hden : 1 + t ≠ 0 := ne_of_gt (by linarith)
    have hdenC : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast hden
    refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, ?_, ?_⟩
    · field_simp [hden]
    · simp only [Complex.real_smul, mul_neg]
      push_cast
      field_simp [hdenC]
      ring

/-- The usual negative-real ratio version of the two-active-coordinate test. -/
theorem zero_mem_segment_iff_ratio_negative (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (0 : ℂ) ∈ segment ℝ p q ↔
      ∃ t : ℝ, t < 0 ∧ p / q = (t : ℂ) := by
  have hseg : ((0 : ℂ) ∈ segment ℝ p q) ↔
      ∃ t : ℝ, 0 < t ∧ p = (t : ℂ) * (-q) := by
    simpa only [neg_neg] using zero_mem_segment_neg_iff p (-q) hp (neg_ne_zero.mpr hq)
  rw [hseg]
  constructor
  · rintro ⟨t, ht, hpq⟩
    refine ⟨-t, neg_neg_of_pos ht, ?_⟩
    rw [hpq, mul_neg, neg_div, mul_div_cancel_right₀ _ hq, Complex.ofReal_neg]
  · rintro ⟨t, ht, hpq⟩
    refine ⟨-t, neg_pos.mpr ht, ?_⟩
    have heq := (div_eq_iff hq).1 hpq
    simpa using heq

/-- A unit complex phase is uniquely determined by one positive-real pairing.
This is the precise normalization used to compare two witness images. -/
theorem eq_div_norm_of_unit_phase (k z : ℂ) (hk : ‖k‖ = 1)
    (h : ∃ t : ℝ, 0 < t ∧ star k * z = (t : ℂ)) :
    k = z / (‖z‖ : ℂ) := by
  obtain ⟨t, ht, hkt⟩ := h
  have hkk : k * star k = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hk]
    norm_num
  have hz : z = (t : ℂ) * k := by
    calc
      z = (k * star k) * z := by rw [hkk, one_mul]
      _ = k * (star k * z) := by ring
      _ = k * (t : ℂ) := by rw [hkt]
      _ = (t : ℂ) * k := by ring
  have hnorm : ‖z‖ = t := by
    rw [hz, norm_mul, hk]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [hnorm, hz]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  field_simp

end Complex

namespace NormedSpace.FiniteSupPhase

abbrev Coordinate := Fin 2 × Fin 2

/-- Two rank-one diagonal positions in different blocks. -/
def corner (j : Fin 2) (a b : ℂ) : Coordinate → ℂ :=
  fun p => if p.2 = j then if p.1 = 0 then a else b else 0

/-- The two-block real witness, with independently scaled images. -/
def realWitness (a b : ℂ) : Coordinate → ℂ :=
  fun p => if p.1 = 0 then a else -b

/-- The untransformed imaginary witness. -/
def imaginaryWitness : Coordinate → ℂ :=
  fun p => if p.1 = 0 then (![1, Complex.I] : Fin 2 → ℂ) p.2
    else -((![1, Complex.I] : Fin 2 → ℂ) p.2)

/-- Images under first-block adjoint, with independent pointwise scalars. -/
def mixedImaginaryWitness (c d : ℂ) : Coordinate → ℂ :=
  fun p => if p.1 = 0 then (![c, -Complex.I * c] : Fin 2 → ℂ) p.2
    else (![-d, -Complex.I * d] : Fin 2 → ℂ) p.2

@[simp] theorem corner_apply_left (j : Fin 2) (a b : ℂ) :
    corner j a b (0, j) = a := by simp [corner]

@[simp] theorem corner_apply_right (j : Fin 2) (a b : ℂ) :
    corner j a b (1, j) = b := by simp [corner]

theorem corner_eq_zero_off (j : Fin 2) (a b : ℂ) (p : Coordinate)
    (h₀ : p ≠ (0, j)) (h₁ : p ≠ (1, j)) : corner j a b p = 0 := by
  rcases p with ⟨i, k⟩
  fin_cases i <;> by_cases hk : k = j <;> simp_all [corner]

theorem norm_corner (j : Fin 2) (a b : ℂ) :
    ‖corner j a b‖ = max ‖a‖ ‖b‖ := by
  simpa using NormedSpace.pi_norm_eq_max_of_eq_zero_off
    (corner j a b) (0, j) (1, j) (corner_eq_zero_off j a b)

/-- Both real-witness forward relations in the original corner. -/
theorem corner_birkhoffJames_realWitness (j : Fin 2) :
    BirkhoffJamesOrthogonal ℂ (corner j 1 1) (realWitness 1 1) := by
  apply NormedSpace.birkhoffJamesOrthogonal_of_opposite_active_coefficients
    (corner j 1 1) (realWitness 1 1) (0, j) (1, j)
  · simp [norm_corner]
  · simp [norm_corner]
  · simp [realWitness]

/-- Both imaginary-witness forward relations in the original corner. -/
theorem corner_birkhoffJames_imaginaryWitness (j : Fin 2) :
    BirkhoffJamesOrthogonal ℂ (corner j 1 1) imaginaryWitness := by
  apply NormedSpace.birkhoffJamesOrthogonal_of_opposite_active_coefficients
    (corner j 1 1) imaginaryWitness (0, j) (1, j)
  · simp [norm_corner]
  · simp [norm_corner]
  · simp [imaginaryWitness]

/-- A forward relation forces the two image components to have equal norm,
and gives a positive real proportionality of their two tested coefficients.
The rest of `y` is arbitrary. -/
theorem phase_lock (j : Fin 2) (α β a b : ℂ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (y : Coordinate → ℂ) (hy₀ : y (0, j) = a) (hy₁ : y (1, j) = -b)
    (hBJ : BirkhoffJamesOrthogonal ℂ (corner j α β) y) :
    ‖α‖ = ‖β‖ ∧ ∃ t : ℝ, 0 < t ∧
      star α * a = (t : ℂ) * (star β * b) := by
  obtain ⟨hnorm, hseg⟩ := NormedSpace.birkhoffJamesOrthogonal_two_support_forces
    (corner j α β) y (0, j) (1, j) (by simp)
    (by simpa using hα) (by simpa using hβ)
    (by simpa only [hy₀] using ha) (by simpa only [hy₁] using neg_ne_zero.mpr hb)
    (corner_eq_zero_off j α β) hBJ
  refine ⟨by simpa using hnorm, ?_⟩
  apply (Complex.zero_mem_segment_neg_iff (star α * a) (star β * b)
    (mul_ne_zero (star_ne_zero.mpr hα) ha)
    (mul_ne_zero (star_ne_zero.mpr hβ) hb)).1
  simpa only [corner_apply_left, corner_apply_right, hy₀, hy₁, mul_neg] using hseg

/-- The normalized phase is independent of the chosen rank-one witness.
This is stronger than the positive-ray relation needed for contradiction. -/
theorem phase_lock_ratio (j : Fin 2) (α β a b : ℂ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hBJ : BirkhoffJamesOrthogonal ℂ (corner j α β) (realWitness a b)) :
    ‖α‖ = ‖β‖ ∧ α / β = (a / b) / (‖a / b‖ : ℂ) := by
  obtain ⟨hnorm, t, ht, hphase⟩ := phase_lock j α β a b hα hβ ha hb
    (realWitness a b) (by simp [realWitness]) (by simp [realWitness]) hBJ
  refine ⟨hnorm, Complex.eq_div_norm_of_unit_phase (α / β) (a / b) ?_ ?_⟩
  · rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hβ)]
  · refine ⟨t, ht, ?_⟩
    rw [star_div₀, div_mul_div_comm]
    have hβs : star β ≠ 0 := star_ne_zero.mpr hβ
    exact (div_eq_iff (mul_ne_zero hβs hb)).2 hphase

/-- The scalar obstruction behind partial adjoint. The four BJ premises are
exactly the four tested forward relations, and all image multipliers remain
independent. -/
theorem four_witness_contradiction
    (α β : Fin 2 → ℂ) (a b c d : ℂ)
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hreal : ∀ j, BirkhoffJamesOrthogonal ℂ
      (corner j (α j) (β j)) (realWitness a b))
    (himag : ∀ j, BirkhoffJamesOrthogonal ℂ
      (corner j (α j) (β j)) (mixedImaginaryWitness c d)) : False := by
  obtain ⟨-, t₀, ht₀, he₀⟩ := phase_lock 0 (α 0) (β 0) a b
    (hα 0) (hβ 0) ha hb (realWitness a b)
    (by simp [realWitness]) (by simp [realWitness]) (hreal 0)
  obtain ⟨-, t₁, ht₁, he₁⟩ := phase_lock 1 (α 1) (β 1) a b
    (hα 1) (hβ 1) ha hb (realWitness a b)
    (by simp [realWitness]) (by simp [realWitness]) (hreal 1)
  obtain ⟨-, s₀, hs₀, hf₀⟩ := phase_lock 0 (α 0) (β 0) c d
    (hα 0) (hβ 0) hc hd (mixedImaginaryWitness c d)
    (by simp [mixedImaginaryWitness]) (by simp [mixedImaginaryWitness]) (himag 0)
  obtain ⟨-, s₁, hs₁, hf₁⟩ := phase_lock 1 (α 1) (β 1)
    (-Complex.I * c) (Complex.I * d) (hα 1) (hβ 1)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc)
    (mul_ne_zero Complex.I_ne_zero hd) (mixedImaginaryWitness c d)
    (by simp [mixedImaginaryWitness]) (by simp [mixedImaginaryWitness]) (himag 1)
  have hf₁' : star (α 1) * c = -((s₁ : ℂ) * (star (β 1) * d)) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    calc
      -Complex.I * (star (α 1) * c) = star (α 1) * (-Complex.I * c) := by ring
      _ = (s₁ : ℂ) * (star (β 1) * (Complex.I * d)) := hf₁
      _ = -Complex.I * (-((s₁ : ℂ) * (star (β 1) * d))) := by ring
  let q : ℂ := star (β 0) * star (β 1) * b * d
  have hq : q ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (star_ne_zero.mpr (hβ 0)) (star_ne_zero.mpr (hβ 1))) hb) hd
  have hcross : ((t₀ * s₁ + t₁ * s₀ : ℝ) : ℂ) * q = 0 := by
    dsimp only [q]
    push_cast
    linear_combination
      -((s₁ : ℂ) * star (β 1) * d) * he₀ -
      ((t₁ : ℂ) * star (β 1) * b) * hf₀ -
      (star (α 0) * c) * he₁ + (star (α 0) * a) * hf₁'
  have hrealzero : t₀ * s₁ + t₁ * s₀ = 0 := by
    exact_mod_cast ((mul_eq_zero.mp hcross).resolve_right hq)
  have hpos : 0 < t₀ * s₁ + t₁ * s₀ := add_pos (mul_pos ht₀ hs₁) (mul_pos ht₁ hs₀)
  linarith

end NormedSpace.FiniteSupPhase
