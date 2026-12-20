/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
module

public import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.TransitionProbability

/-!
# An explicit Bloch equivalence

The three coordinates are evaluations of transition probability against three
fixed actual rays. Representative independence therefore follows from the
quotient definition, before any coordinate calculation. The inverse uses the
spinor `(1 + z, x + I*y)` away from the south pole and `(0,1)` at the south pole.
It consequently needs no choices of phase and no division by a square root.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-- The real unit two-sphere, with explicit coordinates. -/
@[ext]
structure BlochSphere where
  x : ℝ
  y : ℝ
  z : ℝ
  sq_norm : x ^ 2 + y ^ 2 + z ^ 2 = 1

namespace BlochSphere

def dot (p q : BlochSphere) : ℝ := p.x * q.x + p.y * q.y + p.z * q.z

theorem dot_comm (p q : BlochSphere) : dot p q = dot q p := by unfold dot; ring

@[simp]
theorem dot_self (p : BlochSphere) : dot p p = 1 := by
  simpa only [dot, ← pow_two] using p.sq_norm

def antipode (p : BlochSphere) : BlochSphere :=
  ⟨-p.x, -p.y, -p.z, by simpa only [neg_sq] using p.sq_norm⟩

@[simp]
theorem antipode_antipode (p : BlochSphere) : p.antipode.antipode = p := by ext <;> simp [antipode]

@[simp]
theorem dot_antipode_right (p q : BlochSphere) : dot p q.antipode = -dot p q := by
  unfold dot antipode
  ring

@[simp]
theorem dot_antipode_left (p q : BlochSphere) : dot p.antipode q = -dot p q := by
  rw [dot_comm, dot_antipode_right, dot_comm q p]

theorem dot_mem_Icc (p q : BlochSphere) : dot p q ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> dsimp [dot]
  · nlinarith [p.sq_norm, q.sq_norm, sq_nonneg (p.x + q.x),
      sq_nonneg (p.y + q.y), sq_nonneg (p.z + q.z)]
  · nlinarith [p.sq_norm, q.sq_norm, sq_nonneg (p.x - q.x),
      sq_nonneg (p.y - q.y), sq_nonneg (p.z - q.z)]

theorem dot_eq_one_iff (p q : BlochSphere) : dot p q = 1 ↔ p = q := by
  constructor
  · intro h
    have hs : (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2 = 0 := by
      dsimp [dot] at h
      nlinarith [p.sq_norm, q.sq_norm]
    ext
    · nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y),
        sq_nonneg (p.z - q.z)]
    · nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y),
        sq_nonneg (p.z - q.z)]
    · nlinarith [sq_nonneg (p.x - q.x), sq_nonneg (p.y - q.y),
        sq_nonneg (p.z - q.z)]
  · rintro rfl
    exact dot_self p

theorem dot_eq_neg_one_iff (p q : BlochSphere) : dot p q = -1 ↔ q = p.antipode := by
  constructor
  · intro h
    have hh : dot p.antipode q = 1 := by rw [dot_antipode_left, h]; norm_num
    exact ((dot_eq_one_iff p.antipode q).mp hh).symm
  · intro h
    rw [h, dot_antipode_right, dot_self]

def axis (i : Fin 3) : BlochSphere :=
  ![⟨1, 0, 0, by norm_num⟩, ⟨0, 1, 0, by norm_num⟩,
    ⟨0, 0, 1, by norm_num⟩] i

def toEuclidean (p : BlochSphere) : EuclideanSpace ℝ (Fin 3) := !₂[p.x, p.y, p.z]

@[simp]
theorem inner_toEuclidean (p q : BlochSphere) :
    inner ℝ p.toEuclidean q.toEuclidean = dot p q := by
  simp [toEuclidean, dot, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply,
    mul_comm, add_assoc]

@[simp]
theorem norm_toEuclidean_sq (p : BlochSphere) : ‖p.toEuclidean‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclidean, dot_self]

/-- A latitude witness. Every value in `[-1,1]` is a genuine dot product. -/
def latitude (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : BlochSphere :=
  ⟨Real.sqrt (1 - t ^ 2), 0, t, by
    have hs : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [Real.sq_sqrt hs]
    ring⟩

@[simp]
theorem dot_axis_latitude (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dot (axis 2) (latitude t ht) = t := by simp [dot, axis, latitude]

/-- A perpendicular unit vector is constructed in coordinates, including the
polar case. -/
theorem exists_perpendicular (p : BlochSphere) : ∃ q : BlochSphere, dot p q = 0 := by
  by_cases hx : p.x = 0
  · exact ⟨axis 0, by simp [dot, axis, hx]⟩
  · let r : ℝ := Real.sqrt (p.x ^ 2 + p.y ^ 2)
    have hs : 0 < p.x ^ 2 + p.y ^ 2 := by positivity
    have hr : 0 < r := Real.sqrt_pos.mpr hs
    have hrsq : r ^ 2 = p.x ^ 2 + p.y ^ 2 := Real.sq_sqrt hs.le
    refine ⟨⟨-p.y / r, p.x / r, 0, ?_⟩, ?_⟩
    · field_simp [ne_of_gt hr]
      nlinarith
    · dsimp [dot]
      ring

/-- Every proper latitude has two distinct actual points, at every center.
No topological classification of its level set is used. -/
theorem exists_two_of_dot_level (p : BlochSphere) {t : ℝ} (ht₀ : -1 < t) (ht₁ : t < 1) :
    ∃ q r : BlochSphere, q ≠ r ∧ dot p q = t ∧ dot p r = t := by
  obtain ⟨v, hv⟩ := exists_perpendicular p
  let c : ℝ := Real.sqrt (1 - t ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hcsq : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  let q : BlochSphere := ⟨t * p.x + c * v.x, t * p.y + c * v.y,
    t * p.z + c * v.z, by
      dsimp [dot] at hv
      nlinarith [p.sq_norm, v.sq_norm,
        congrArg (fun a : ℝ => t ^ 2 * a) p.sq_norm,
        congrArg (fun a : ℝ => c ^ 2 * a) v.sq_norm,
        congrArg (fun a : ℝ => 2 * t * c * a) hv]⟩
  let r : BlochSphere := ⟨t * p.x - c * v.x, t * p.y - c * v.y,
    t * p.z - c * v.z, by
      dsimp [dot] at hv
      nlinarith [p.sq_norm, v.sq_norm,
        congrArg (fun a : ℝ => t ^ 2 * a) p.sq_norm,
        congrArg (fun a : ℝ => c ^ 2 * a) v.sq_norm,
        congrArg (fun a : ℝ => 2 * t * c * a) hv]⟩
  refine ⟨q, r, ?_, ?_, ?_⟩
  · intro hqr
    have hx := congrArg BlochSphere.x hqr
    have hy := congrArg BlochSphere.y hqr
    have hz := congrArg BlochSphere.z hqr
    have hvx : v.x = 0 := by dsimp [q, r] at hx; nlinarith
    have hvy : v.y = 0 := by dsimp [q, r] at hy; nlinarith
    have hvz : v.z = 0 := by dsimp [q, r] at hz; nlinarith
    have := v.sq_norm
    simp only [hvx, hvy, hvz, zero_pow (by decide : 2 ≠ 0), add_zero] at this
    norm_num at this
  · dsimp [dot, q]
    dsimp [dot] at hv
    nlinarith [congrArg (fun a : ℝ => t * a) p.sq_norm,
      congrArg (fun a : ℝ => c * a) hv]
  · dsimp [dot, r]
    dsimp [dot] at hv
    nlinarith [congrArg (fun a : ℝ => t * a) p.sq_norm,
      congrArg (fun a : ℝ => c * a) hv]

end BlochSphere

abbrev ComplexPlane2 := EuclideanSpace ℂ (Fin 2)

private theorem first_ne_zero {a b : ℂ} (ha : a ≠ 0) : (!₂[a, b] : ComplexPlane2) ≠ 0 := by
  intro h
  apply ha
  simpa using congrArg (fun v : ComplexPlane2 => v 0) h

private def northRay : ℙ ℂ ComplexPlane2 := mk ℂ !₂[1, 0] (first_ne_zero one_ne_zero)
private def realDiagonalRay : ℙ ℂ ComplexPlane2 := mk ℂ !₂[1, 1] (first_ne_zero one_ne_zero)
private def imaginaryDiagonalRay : ℙ ℂ ComplexPlane2 :=
  mk ℂ !₂[1, Complex.I] (first_ne_zero one_ne_zero)
private def southRay : ℙ ℂ ComplexPlane2 := mk ℂ !₂[0, 1] (by
  intro h
  have hh := congrArg (fun v : ComplexPlane2 => v 1) h
  norm_num at hh)

private def spinorNormSq (v : ComplexPlane2) : ℝ :=
  (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2

private theorem norm_sq_eq_spinorNormSq (v : ComplexPlane2) : ‖v‖ ^ 2 = spinorNormSq v := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.sq_norm,
    Complex.normSq_apply, spinorNormSq]
  ring

private theorem spinorNormSq_ne_zero (v : ComplexPlane2) (hv : v ≠ 0) : spinorNormSq v ≠ 0 := by
  rw [← norm_sq_eq_spinorNormSq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)

private def blochX (p : ℙ ℂ ComplexPlane2) : ℝ :=
  2 * transitionProbability p realDiagonalRay - 1
private def blochY (p : ℙ ℂ ComplexPlane2) : ℝ :=
  2 * transitionProbability p imaginaryDiagonalRay - 1
private def blochZ (p : ℙ ℂ ComplexPlane2) : ℝ :=
  2 * transitionProbability p northRay - 1

private theorem bloch_coordinates_mk (v : ComplexPlane2) (hv : v ≠ 0) :
    blochX (mk ℂ v hv) =
        2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) / spinorNormSq v ∧
    blochY (mk ℂ v hv) =
        2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / spinorNormSq v ∧
    blochZ (mk ℂ v hv) =
        ((v 0).re ^ 2 + (v 0).im ^ 2 - (v 1).re ^ 2 - (v 1).im ^ 2) /
          spinorNormSq v := by
  have hn := spinorNormSq_ne_zero v hv
  dsimp [spinorNormSq] at hn
  constructor
  · simp only [blochX, realDiagonalRay, transitionProbability_mk,
      norm_sq_eq_spinorNormSq, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, Complex.sq_norm]
    simp [spinorNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [hn]
    ring
  constructor
  · simp only [blochY, imaginaryDiagonalRay, transitionProbability_mk,
      norm_sq_eq_spinorNormSq, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, Complex.sq_norm]
    simp [spinorNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [hn]
    ring
  · simp only [blochZ, northRay, transitionProbability_mk,
      norm_sq_eq_spinorNormSq, PiLp.inner_apply, Fin.sum_univ_succ,
      RCLike.inner_apply, Complex.sq_norm]
    simp [spinorNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [hn]
    ring

/-- The Bloch point of an actual complex projective ray. -/
@[no_expose] def bloch (p : ℙ ℂ ComplexPlane2) : BlochSphere where
  x := blochX p
  y := blochY p
  z := blochZ p
  sq_norm := by
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨hx, hy, hz⟩ := bloch_coordinates_mk v hv
    rw [hx, hy, hz]
    field_simp [spinorNormSq_ne_zero v hv]
    unfold spinorNormSq
    ring

/-- Coordinate evaluation of the already defined Bloch map on any nonzero
spinor. This theorem does not choose a normalized representative. -/
theorem bloch_mk_coordinates (v : ComplexPlane2) (hv : v ≠ 0) :
    (bloch (mk ℂ v hv)).x =
        2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) / ‖v‖ ^ 2 ∧
    (bloch (mk ℂ v hv)).y =
        2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) / ‖v‖ ^ 2 ∧
    (bloch (mk ℂ v hv)).z =
        ((v 0).re ^ 2 + (v 0).im ^ 2 - (v 1).re ^ 2 - (v 1).im ^ 2) / ‖v‖ ^ 2 := by
  simpa only [bloch, norm_sq_eq_spinorNormSq] using bloch_coordinates_mk v hv

/-- The transition formula includes equal rays, orthogonal rays and both
poles; none of those cases is divided away. -/
theorem transitionProbability_eq_bloch_dot (p q : ℙ ℂ ComplexPlane2) :
    transitionProbability p q = (1 + BlochSphere.dot (bloch p) (bloch q)) / 2 := by
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  obtain ⟨hvx, hvy, hvz⟩ := bloch_coordinates_mk v hv
  obtain ⟨hwx, hwy, hwz⟩ := bloch_coordinates_mk w hw
  simp only [BlochSphere.dot, bloch, hvx, hvy, hvz, hwx, hwy, hwz,
    transitionProbability_mk, norm_sq_eq_spinorNormSq,
    PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  field_simp [spinorNormSq_ne_zero v hv, spinorNormSq_ne_zero w hw]
  unfold spinorNormSq
  ring

theorem bloch_injective : Function.Injective bloch := by
  intro p q hpq
  apply (transitionProbability_eq_one_iff p q).mp
  rw [transitionProbability_eq_bloch_dot, hpq, BlochSphere.dot_self]
  norm_num

/-- An explicit inverse with a separate south-pole branch. -/
@[no_expose] def rayOfBloch (p : BlochSphere) : ℙ ℂ ComplexPlane2 :=
  if hz : p.z = -1 then southRay
  else mk ℂ !₂[((1 + p.z : ℝ) : ℂ), (⟨p.x, p.y⟩ : ℂ)]
    (first_ne_zero (by
      intro h
      have hr := congrArg Complex.re h
      apply hz
      simp only [Complex.ofReal_re, Complex.zero_re] at hr
      linarith))

/-- The south-pole branch of the specified inverse, as an actual projective
ray. The concrete spinor is nonzero without an additional hypothesis. -/
theorem rayOfBloch_eq_mk_of_z_eq_neg_one (p : BlochSphere) (hz : p.z = -1) :
    rayOfBloch p = mk ℂ (!₂[0, 1] : ComplexPlane2) (by
      intro h
      have hh := congrArg (fun v : ComplexPlane2 => v 1) h
      norm_num at hh) := by
  simp only [rayOfBloch, dif_pos hz, southRay]

/-- Away from the south pole, the specified inverse is represented by the
same explicit spinor used in its definition. -/
theorem rayOfBloch_eq_mk_of_z_ne_neg_one (p : BlochSphere) (hz : p.z ≠ -1) :
    rayOfBloch p = mk ℂ
      (!₂[((1 + p.z : ℝ) : ℂ), (⟨p.x, p.y⟩ : ℂ)] : ComplexPlane2) (by
        intro h
        have hr : 1 + p.z = 0 := by
          simpa using congrArg (fun v : ComplexPlane2 => (v 0).re) h
        apply hz
        linarith) := by
  simp only [rayOfBloch, dif_neg hz]

@[simp]
theorem bloch_rayOfBloch (p : BlochSphere) : bloch (rayOfBloch p) = p := by
  by_cases hz : p.z = -1
  · have hx : p.x = 0 := by nlinarith [p.sq_norm, sq_nonneg p.y]
    have hy : p.y = 0 := by nlinarith [p.sq_norm, sq_nonneg p.x]
    simp only [rayOfBloch, dif_pos hz]
    have hh := bloch_coordinates_mk (!₂[0, 1] : ComplexPlane2) (by
      intro h
      have := congrArg (fun v : ComplexPlane2 => v 1) h
      norm_num at this)
    ext <;> simp [bloch, southRay, hh.1, hh.2.1, hh.2.2, spinorNormSq, hx, hy, hz]
  · have hn : 1 + p.z ≠ 0 := by intro h; apply hz; linarith
    let v : ComplexPlane2 := !₂[((1 + p.z : ℝ) : ℂ), (⟨p.x, p.y⟩ : ℂ)]
    have hv : v ≠ 0 := first_ne_zero (by exact_mod_cast hn)
    have hnorm : spinorNormSq v = 2 * (1 + p.z) := by
      dsimp [spinorNormSq, v]
      nlinarith [p.sq_norm]
    have hh := bloch_coordinates_mk v hv
    simp only [rayOfBloch, dif_neg hz]
    change bloch (mk ℂ v hv) = p
    ext
    · change blochX (mk ℂ v hv) = p.x
      rw [hh.1, hnorm]
      dsimp [v]
      field_simp [hn]
      ring
    · change blochY (mk ℂ v hv) = p.y
      rw [hh.2.1, hnorm]
      dsimp [v]
      field_simp [hn]
      ring
    · change blochZ (mk ℂ v hv) = p.z
      rw [hh.2.2, hnorm]
      dsimp [v]
      field_simp [hn]
      nlinarith [p.sq_norm]

@[simp]
theorem rayOfBloch_bloch (p : ℙ ℂ ComplexPlane2) : rayOfBloch (bloch p) = p :=
  bloch_injective (bloch_rayOfBloch (bloch p))

/-- The two maps above, with both actual inverse identities. -/
def blochEquiv : ℙ ℂ ComplexPlane2 ≃ BlochSphere where
  toFun := bloch
  invFun := rayOfBloch
  left_inv := rayOfBloch_bloch
  right_inv := bloch_rayOfBloch

/-- A proper transition level contains two different actual rays. -/
theorem exists_two_transitionProbability_level_complexPlane2
    (p : ℙ ℂ ComplexPlane2) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ q r : ℙ ℂ ComplexPlane2,
      q ≠ r ∧ transitionProbability p q = t ∧ transitionProbability p r = t := by
  obtain ⟨q, r, hqr, hq, hr⟩ :=
    BlochSphere.exists_two_of_dot_level (bloch p)
      (t := 2 * t - 1) (by linarith) (by linarith)
  refine ⟨rayOfBloch q, rayOfBloch r, ?_, ?_, ?_⟩
  · intro h
    apply hqr
    simpa only [bloch_rayOfBloch] using congrArg bloch h
  · rw [transitionProbability_eq_bloch_dot, bloch_rayOfBloch, hq]
    ring
  · rw [transitionProbability_eq_bloch_dot, bloch_rayOfBloch, hr]
    ring

/-- On CP1 the orthogonal ray is unique, including at either pole. -/
theorem existsUnique_transitionProbability_zero_complexPlane2
    (p : ℙ ℂ ComplexPlane2) : ∃! q, transitionProbability p q = 0 := by
  refine ⟨rayOfBloch (bloch p).antipode, ?_, ?_⟩
  · change transitionProbability p (rayOfBloch (bloch p).antipode) = 0
    rw [transitionProbability_eq_bloch_dot, bloch_rayOfBloch,
      BlochSphere.dot_antipode_right, BlochSphere.dot_self]
    norm_num
  · intro q hq
    apply bloch_injective
    rw [bloch_rayOfBloch]
    apply (BlochSphere.dot_eq_neg_one_iff _ _).mp
    rw [transitionProbability_eq_bloch_dot] at hq
    linarith

end Projectivization
