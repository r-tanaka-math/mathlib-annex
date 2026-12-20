/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.UnitaryTwo
import MathlibAnnex.Analysis.Quaternion.ConjugationRotation
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.ProjectiveUnitaryRotation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quaternion representatives of every actual projective unitary on ℂ²

The phase is extracted from the determinant of the two actual columns. Its
square root exists in ℂ; no continuous square root or global section is used.
This is an existence statement for every specified unitary, not an additional
field in a parametrization structure.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace Quaternion

open Projectivization

theorem star_mul_eq_one_of_complex_norm_one {c : ℂ} (hc : ‖c‖ = 1) :
    star c * c = 1 := by
  apply Complex.ext
  · have h := Complex.sq_norm c
    rw [hc, one_pow] at h
    simpa [Complex.normSq_apply, Complex.mul_re] using h.symm
  · simp [Complex.mul_im]
    ring

/-- Every actual complex unitary in dimension two is a scalar phase times
the explicitly specified quaternion matrix. -/
theorem exists_phase_unitaryTwo
    (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    ∃ (q : ℍ) (hq : ‖q‖ = 1) (s : ℂ), ‖s‖ = 1 ∧
      ∀ v : ComplexPlane2, U v = s • unitaryTwoOfNormOne q hq v := by
  let e : Fin 2 → ComplexPlane2 := EuclideanSpace.basisFun (Fin 2) ℂ
  let a : ℂ := U (e 0) 0
  let b : ℂ := U (e 1) 0
  let c : ℂ := U (e 0) 1
  let d : ℂ := U (e 1) 1
  have h00 : star a * a + star c * c = 1 := by
    have h := U.inner_map_map (e 0) (e 0)
    rw [PiLp.inner_apply] at h
    simp only [RCLike.inner_apply] at h
    simpa [e, a, c, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply, mul_comm] using h
  have h01 : star a * b + star c * d = 0 := by
    have h := U.inner_map_map (e 0) (e 1)
    rw [PiLp.inner_apply] at h
    simpa [e, a, b, c, d, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply, mul_comm] using h
  have h11 : star b * b + star d * d = 1 := by
    have h := U.inner_map_map (e 1) (e 1)
    rw [PiLp.inner_apply] at h
    simp only [RCLike.inner_apply] at h
    simpa [e, b, d, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply, mul_comm] using h
  let δ : ℂ := a * d - b * c
  have hδa : δ * star a = d := by
    dsimp only [δ]
    linear_combination d * h00 - c * h01
  have hδc : δ * star c = -b := by
    dsimp only [δ]
    linear_combination a * h01 - b * h00
  have hδstar : star δ * δ = 1 := by
    calc
      star δ * δ = star δ * δ * (star a * a + star c * c) := by
        rw [h00, mul_one]
      _ = star (δ * star c) * (δ * star c) +
          star (δ * star a) * (δ * star a) := by
        simp only [star_mul, star_star]
        ring
      _ = star b * b + star d * d := by rw [hδa, hδc]; simp
      _ = 1 := h11
  have hδnorm : ‖δ‖ = 1 := by
    have h := congrArg norm hδstar
    simp only [norm_mul, _root_.norm_star, norm_one] at h
    nlinarith [norm_nonneg δ]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq δ (by norm_num : 0 < (2 : ℕ))
  have hsn : ‖s‖ = 1 := by
    have h := congrArg norm hs
    rw [norm_pow, hδnorm] at h
    nlinarith [norm_nonneg s]
  have hsc : star s * s = 1 := star_mul_eq_one_of_complex_norm_one hsn
  have hcs : s * star s = 1 := by simpa only [mul_comm] using hsc
  let z : ℂ := star s * a
  let w : ℂ := -(s * star c)
  let q : ℍ := ⟨z.re, z.im, w.re, w.im⟩
  have hqz : complexLeft q = z := by apply Complex.ext <;> rfl
  have hqw : complexRight q = w := by apply Complex.ext <;> rfl
  have hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have h := congrArg Complex.re h00
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simpa [Complex.mul_re, sq] using h
  have hqnormSq : Quaternion.normSq q = 1 := by
    calc
      Quaternion.normSq q = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
        simp [q, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
        ring
      _ = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
        simp only [z, w, norm_neg, norm_mul, _root_.norm_star, hsn, one_mul]
      _ = 1 := hac
  have hqn : ‖q‖ = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hqnormSq
    nlinarith [norm_nonneg q]
  have hcoord (v : ComplexPlane2) :
      U v = !₂[a * v 0 + b * v 1, c * v 0 + d * v 1] := by
    have hv : v = v 0 • e 0 + v 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    calc
      U v = v 0 • U (e 0) + v 1 • U (e 1) := by
        calc
          U v = U (v 0 • e 0 + v 1 • e 1) := congrArg U hv
          _ = _ := by rw [map_add, map_smul, map_smul]
      _ = _ := by
        ext i
        fin_cases i <;> simp [a, b, c, d, smul_eq_mul, mul_comm]
  refine ⟨q, hqn, s, hsn, fun v => ?_⟩
  rw [hcoord]
  change _ = s • twoMatrixMap q v
  rw [twoMatrixMap, hqz, hqw]
  ext i
  fin_cases i
  · change a * v 0 + b * v 1 = s * (z * v 0 + w * v 1)
    dsimp only [z, w]
    have hb : s * s * star c = -b := by rw [← sq, hs, hδc]
    linear_combination -(v 0 * a) * hcs + v 1 * hb
  · change c * v 0 + d * v 1 = s * (-(star w) * v 0 + star z * v 1)
    dsimp only [z, w]
    simp only [star_neg, star_mul, star_star, neg_neg]
    have hd : s * s * star a = d := by rw [← sq, hs, hδa]
    linear_combination -(v 0 * c) * hcs - v 1 * hd

/-- The actual unit-quaternion sphere maps onto the existing PU(2) quotient. -/
theorem projectiveUnitaryTwo_surjective : Function.Surjective projectiveUnitaryTwo := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H U =>
    obtain ⟨q, hq, s, hs, hU⟩ := exists_phase_unitaryTwo U
    refine ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq⟩, ?_⟩
    symm
    apply (unitaryClass_eq_iff_exists_norm_one_smul _ _ (by
      rw [← Module.finrank_eq_rank]
      norm_num [ComplexPlane2])).mpr
    exact ⟨s, hs, hU⟩

/-- The fixed Pauli-coordinate change for the Bloch convention used here.
The swap of I and K also accounts for the order `star q * x * q`. -/
def blochQuaternion (q : ℍ) : ℍ := ⟨q.re, q.imK, q.imJ, q.imI⟩

@[simp] theorem blochQuaternion_blochQuaternion (q : ℍ) :
    blochQuaternion (blochQuaternion q) = q := by ext <;> rfl

@[simp] theorem norm_blochQuaternion (q : ℍ) : ‖blochQuaternion q‖ = ‖q‖ := by
  have h : Quaternion.normSq (blochQuaternion q) = Quaternion.normSq q := by
    simp [blochQuaternion, Quaternion.normSq_def']
    ring
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (blochQuaternion q), norm_nonneg q]

/-- The explicit quaternion matrix and actual quaternion conjugation give
the same Bloch action after the fixed, proved coordinate change. -/
theorem bloch_unitaryTwoOfNormOne (q : ℍ) (hq : ‖q‖ = 1)
    (p : ℙ ℂ ComplexPlane2) :
    bloch (ofLinearIsometryEquiv (unitaryTwoOfNormOne q hq) p) =
      (conjugationImaginaryEquiv (blochQuaternion q) (by simpa using hq)
        (ImaginaryUnit.ofBlochSphere (bloch p))).toBlochSphere := by
  let v : ComplexPlane2 := p.unitRepresentative
  have hv : v ≠ 0 := p.unitRepresentative_ne_zero
  have hvn : ‖v‖ = 1 := p.norm_unitRepresentative
  have hp : mk ℂ v hv = p := p.mk_unitRepresentative
  let U := unitaryTwoOfNormOne q hq
  have hUv : U v ≠ 0 := by simpa only [map_zero] using U.injective.ne hv
  have hUvn : ‖U v‖ = 1 := by rw [U.norm_map, hvn]
  obtain ⟨hx, hy, hz⟩ := bloch_mk_coordinates v hv
  obtain ⟨hUx, hUy, hUz⟩ := bloch_mk_coordinates (U v) hUv
  simp only [hvn, one_pow, div_one] at hx hy hz
  simp only [hUvn, one_pow, div_one] at hUx hUy hUz
  rw [← hp]
  change bloch (mk ℂ (U v) hUv) = _
  ext
  · change (bloch (mk ℂ (U v) hUv)).x =
      (star (blochQuaternion q) *
        (ImaginaryUnit.ofBlochSphere (bloch (mk ℂ v hv)) : ℍ) * blochQuaternion q).imI
    rw [hUx]
    simp only [ImaginaryUnit.ofBlochSphere_val, Quaternion.imI_mul,
      Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      blochQuaternion, hx, hy, hz]
    simp [U, unitaryTwoOfNormOne_apply, twoMatrixMap, complexLeft, complexRight,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · change (bloch (mk ℂ (U v) hUv)).y =
      (star (blochQuaternion q) *
        (ImaginaryUnit.ofBlochSphere (bloch (mk ℂ v hv)) : ℍ) * blochQuaternion q).imJ
    rw [hUy]
    simp only [ImaginaryUnit.ofBlochSphere_val, Quaternion.imI_mul,
      Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      blochQuaternion, hx, hy, hz]
    simp [U, unitaryTwoOfNormOne_apply, twoMatrixMap, complexLeft, complexRight,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · change (bloch (mk ℂ (U v) hUv)).z =
      (star (blochQuaternion q) *
        (ImaginaryUnit.ofBlochSphere (bloch (mk ℂ v hv)) : ℍ) * blochQuaternion q).imK
    rw [hUz]
    simp only [ImaginaryUnit.ofBlochSphere_val, Quaternion.imI_mul,
      Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      blochQuaternion, hx, hy, hz]
    simp [U, unitaryTwoOfNormOne_apply, twoMatrixMap, complexLeft, complexRight,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

theorem unitaryRotation_unitaryTwoOfNormOne (q : ℍ) (hq : ‖q‖ = 1) :
    BlochSphere.unitaryRotation (unitaryTwoOfNormOne q hq) =
      conjugationRotation (blochQuaternion q) (by simpa using hq) := by
  apply BlochSphere.orthogonalEquiv_injective
  ext p : 1
  obtain ⟨r, rfl⟩ := blochEquiv.surjective p
  change BlochSphere.orthogonalEquiv (BlochSphere.unitaryRotation (unitaryTwoOfNormOne q hq)) (bloch r) =
    BlochSphere.orthogonalEquiv (conjugationRotation (blochQuaternion q) (by simpa using hq)) (bloch r)
  rw [BlochSphere.orthogonalEquiv_unitaryRotation, BlochSphere.unitaryAction_bloch,
    orthogonalEquiv_conjugationRotation]
  exact bloch_unitaryTwoOfNormOne q hq r

/-- Every specified determinant-one real orthogonal map is conjugation by
an actual unit quaternion. Surjectivity is proved, not supplied as data. -/
theorem exists_unitQuaternion_conjugationRotation
    (R : BlochSphere.AmbientSpace ≃ₗᵢ[ℝ] BlochSphere.AmbientSpace)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) :
    ∃ (q : ℍ) (hq : ‖q‖ = 1), conjugationRotation q hq = R := by
  obtain ⟨U, hU⟩ := BlochSphere.exists_unitary_rotation R hR
  obtain ⟨q, hq, s, hs, hphase⟩ := exists_phase_unitaryTwo U
  have hclass : unitaryClass ComplexPlane2 U =
      unitaryClass ComplexPlane2 (unitaryTwoOfNormOne q hq) :=
    (unitaryClass_eq_iff_exists_norm_one_smul _ _ (by
      rw [← Module.finrank_eq_rank]
      norm_num [ComplexPlane2])).mpr ⟨s, hs, hphase⟩
  have hrot : BlochSphere.unitaryRotation U =
      BlochSphere.unitaryRotation (unitaryTwoOfNormOne q hq) :=
    congrArg (fun g : ProjectiveUnitaryGroup ComplexPlane2 =>
      (BlochSphere.projectiveUnitaryRotationEquiv g).val) hclass
  exact ⟨blochQuaternion q, by simpa using hq,
    (unitaryRotation_unitaryTwoOfNormOne q hq).symm.trans (hrot.symm.trans hU)⟩

/-- Equality of the actual conjugation rotations forces real proportionality.
It is enough to centralize the two independent imaginary axes; no choice of
a projective inverse or cardinality argument is used. -/
theorem exists_real_smul_of_conjugationRotation_eq
    (q r : ℍ) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : conjugationRotation q hq = conjugationRotation r hr) :
    ∃ c : ℝ, r = c • q := by
  have hc (x : ImaginaryUnit) : star q * (x : ℍ) * q = star r * (x : ℍ) * r := by
    have hx := congrArg (fun R : BlochSphere.AmbientSpace ≃ₗᵢ[ℝ] BlochSphere.AmbientSpace =>
      R x.toBlochSphere.toEuclidean) h
    rw [conjugationRotation_toBlochSphere, conjugationRotation_toBlochSphere] at hx
    have hs := BlochSphere.toEuclidean_injective hx
    have hi := ImaginaryUnit.blochSphereEquiv.injective hs
    exact congrArg Subtype.val hi
  let z : ℍ := r * star q
  have hcomm (x : ImaginaryUnit) : z * (x : ℍ) = (x : ℍ) * z := by
    calc
      z * (x : ℍ) = r * (star q * (x : ℍ) * q) * star q := by
        simp only [z, mul_assoc, mul_star_eq_one_of_norm_eq_one hq, mul_one]
      _ = r * (star r * (x : ℍ) * r) * star q := by rw [hc x]
      _ = (r * star r) * (x : ℍ) * (r * star q) := by simp only [mul_assoc]
      _ = (x : ℍ) * z := by rw [mul_star_eq_one_of_norm_eq_one hr, one_mul]
  have hi := hcomm (ImaginaryUnit.ofBlochSphere (BlochSphere.axis 0))
  have hj := hcomm (ImaginaryUnit.ofBlochSphere (BlochSphere.axis 1))
  have hzI : z.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imK hj
    norm_num [ImaginaryUnit.ofBlochSphere_val, BlochSphere.axis,
      Quaternion.imK_mul] at h
    linarith
  have hzJ : z.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imK hi
    norm_num [ImaginaryUnit.ofBlochSphere_val, BlochSphere.axis,
      Quaternion.imK_mul] at h
    linarith
  have hzK : z.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hi
    norm_num [ImaginaryUnit.ofBlochSphere_val, BlochSphere.axis,
      Quaternion.imJ_mul] at h
    linarith
  have hz : z = z.re • (1 : ℍ) := by ext <;> simp [hzI, hzJ, hzK]
  refine ⟨z.re, ?_⟩
  calc
    r = z * q := by simp only [z, mul_assoc, star_mul_eq_one_of_norm_eq_one hq, mul_one]
    _ = z.re • q := by
      conv_lhs => rw [hz, smul_mul_assoc, one_mul]

end Quaternion
