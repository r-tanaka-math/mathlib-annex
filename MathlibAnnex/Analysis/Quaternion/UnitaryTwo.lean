/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.ImaginarySphere
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryTopology
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# The actual unit-quaternion sphere in U(2)

For q=(z,w), use the matrix [[z,w],[-conj w,conj z]]. Multiplication and norm
identities are proved by real/imaginary coordinates; the inverse is star q.
The unit sphere is the actual metric sphere in ℍ and is homeomorphic, through
Mathlib's quaternion linear isometry, to the native S³ in real Euclidean four-
space. The U(2) topology is the actual operator-norm topology.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace Quaternion

def complexLeft (q : ℍ) : ℂ := ⟨q.re, q.imI⟩
def complexRight (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩

def twoMatrixMap (q : ℍ) (v : Projectivization.ComplexPlane2) : Projectivization.ComplexPlane2 :=
  !₂[complexLeft q * v 0 + complexRight q * v 1,
    -(star (complexRight q)) * v 0 + star (complexLeft q) * v 1]

def twoMatrixLinearMap (q : ℍ) :
    Projectivization.ComplexPlane2 →ₗ[ℂ] Projectivization.ComplexPlane2 where
  toFun := twoMatrixMap q
  map_add' u v := by
    ext i
    fin_cases i <;> simp [twoMatrixMap] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [twoMatrixMap, smul_eq_mul] <;> ring

/-- The inverse matrix product before normalizing the quaternion. -/
theorem twoMatrixMap_star_mul (q : ℍ) (v : Projectivization.ComplexPlane2) :
    twoMatrixMap (star q) (twoMatrixMap q v) = ((Quaternion.normSq q : ℝ) : ℂ) • v := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [twoMatrixMap, complexLeft, complexRight, Quaternion.normSq_def', pow_two,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      smul_eq_mul] <;> ring

theorem twoMatrixMap_mul_star (q : ℍ) (v : Projectivization.ComplexPlane2) :
    twoMatrixMap q (twoMatrixMap (star q) v) = ((Quaternion.normSq q : ℝ) : ℂ) • v := by
  simpa only [star_star, Quaternion.normSq_star] using twoMatrixMap_star_mul (star q) v

theorem norm_sq_twoMatrixMap (q : ℍ) (v : Projectivization.ComplexPlane2) :
    ‖twoMatrixMap q v‖ ^ 2 = Quaternion.normSq q * ‖v‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, twoMatrixMap,
    complexLeft, complexRight, Quaternion.normSq_def', Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

theorem twoMatrixMap_neg (q : ℍ) (v : Projectivization.ComplexPlane2) :
    twoMatrixMap (-q) v = -twoMatrixMap q v := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [twoMatrixMap, complexLeft, complexRight, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

@[simp] theorem twoMatrixMap_one (v : Projectivization.ComplexPlane2) :
    twoMatrixMap 1 v = v := by
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [twoMatrixMap, complexLeft, complexRight]

/-- Quaternion multiplication is the actual composition of these complex
matrices, with the indicated order. -/
theorem twoMatrixMap_mul (q r : ℍ) (v : Projectivization.ComplexPlane2) :
    twoMatrixMap (q * r) v = twoMatrixMap q (twoMatrixMap r v) := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [twoMatrixMap, complexLeft, complexRight, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] <;> ring

theorem det_twoMatrixLinearMap (q : ℍ) :
    (twoMatrixLinearMap q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hm : LinearMap.toMatrix b b (twoMatrixLinearMap q) =
      !![complexLeft q, complexRight q; -(star (complexRight q)), star (complexLeft q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        twoMatrixLinearMap, twoMatrixMap]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [complexLeft, complexRight, Quaternion.normSq_def', pow_two, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- The specified quaternion matrix, with the specified inverse star q. -/
def unitaryTwoOfNormOne (q : ℍ) (hq : ‖q‖ = 1) :
    Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2 where
  toLinearEquiv :=
    { toLinearMap := twoMatrixLinearMap q
      invFun := twoMatrixMap (star q)
      left_inv v := by
        change twoMatrixMap (star q) (twoMatrixMap q v) = v
        rw [twoMatrixMap_star_mul, normSq_eq_one_of_norm_eq_one hq,
          Complex.ofReal_one, one_smul]
      right_inv v := by
        change twoMatrixMap q (twoMatrixMap (star q) v) = v
        rw [twoMatrixMap_mul_star, normSq_eq_one_of_norm_eq_one hq,
          Complex.ofReal_one, one_smul] }
  norm_map' v := by
    have h := norm_sq_twoMatrixMap q v
    rw [normSq_eq_one_of_norm_eq_one hq, one_mul] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

@[simp] theorem unitaryTwoOfNormOne_apply (q : ℍ) (hq : ‖q‖ = 1)
    (v : Projectivization.ComplexPlane2) : unitaryTwoOfNormOne q hq v = twoMatrixMap q v := rfl

@[simp] theorem unitaryTwoOfNormOne_symm_apply (q : ℍ) (hq : ‖q‖ = 1)
    (v : Projectivization.ComplexPlane2) :
    (unitaryTwoOfNormOne q hq).symm v = twoMatrixMap (star q) v := rfl

@[simp] theorem det_unitaryTwoOfNormOne (q : ℍ) (hq : ‖q‖ = 1) :
    (unitaryTwoOfNormOne q hq).toLinearEquiv.toLinearMap.det = 1 := by
  change (twoMatrixLinearMap q).det = 1
  rw [det_twoMatrixLinearMap, normSq_eq_one_of_norm_eq_one hq, Complex.ofReal_one]

abbrev UnitSphere := Metric.sphere (0 : ℍ) 1
abbrev EuclideanThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem norm_unitSphere (q : UnitSphere) : ‖(q : ℍ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp q.property

/-- The actual native quaternion sphere and actual native Euclidean S³. -/
def unitSphereHomeomorph : UnitSphere ≃ₜ EuclideanThreeSphere where
  toFun q := ⟨Quaternion.linearIsometryEquivTuple q, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_unitSphere]⟩
  invFun x := ⟨Quaternion.linearIsometryEquivTuple.symm x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property⟩
  left_inv q := Subtype.ext (Quaternion.linearIsometryEquivTuple.symm_apply_apply q)
  right_inv x := Subtype.ext (Quaternion.linearIsometryEquivTuple.apply_symm_apply x)
  continuous_toFun :=
    (Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val).subtype_mk
      (fun q : UnitSphere => mem_sphere_zero_iff_norm.mpr
        ((Quaternion.linearIsometryEquivTuple.norm_map q.val).trans (norm_unitSphere q)))
  continuous_invFun :=
    (Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun x : EuclideanThreeSphere => mem_sphere_zero_iff_norm.mpr
        ((Quaternion.linearIsometryEquivTuple.symm.norm_map x.val).trans
          (mem_sphere_zero_iff_norm.mp x.property)))

@[simp] theorem unitSphereHomeomorph_neg (q : UnitSphere) :
    unitSphereHomeomorph (-q) = -unitSphereHomeomorph q := by
  apply Subtype.ext
  exact map_neg Quaternion.linearIsometryEquivTuple q.val

@[simp] theorem unitSphereHomeomorph_symm_neg (x : EuclideanThreeSphere) :
    unitSphereHomeomorph.symm (-x) = -unitSphereHomeomorph.symm x := by
  apply Subtype.ext
  exact map_neg Quaternion.linearIsometryEquivTuple.symm x.val

def unitaryTwo (q : UnitSphere) :
    Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2 :=
  unitaryTwoOfNormOne q.val (norm_unitSphere q)

@[simp] theorem unitaryTwo_apply (q : UnitSphere) (v : Projectivization.ComplexPlane2) :
    unitaryTwo q v = twoMatrixMap q.val v := rfl

theorem unitaryTwo_neg_apply (q : UnitSphere) (v : Projectivization.ComplexPlane2) :
    unitaryTwo (-q) v = -unitaryTwo q v := twoMatrixMap_neg q.val v

@[simp] theorem unitaryTwo_one : unitaryTwo 1 = 1 := by
  ext v : 1
  exact twoMatrixMap_one v

@[simp] theorem unitaryTwo_mul (q r : UnitSphere) : unitaryTwo (q * r) = unitaryTwo q * unitaryTwo r := by
  ext v : 1
  exact twoMatrixMap_mul q.val r.val v

def unitaryTwoHom : UnitSphere →*
    (Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2) where
  toFun := unitaryTwo
  map_one' := unitaryTwo_one
  map_mul' := unitaryTwo_mul

theorem unitaryTwo_injective : Function.Injective unitaryTwo := by
  intro q r h
  have hz : complexLeft q.val = complexLeft r.val := by
    have hh := congrArg (fun U : Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ]
      Projectivization.ComplexPlane2 => U (!₂[1, 0]) 0) h
    simpa [unitaryTwo_apply, twoMatrixMap] using hh
  have hw : complexRight q.val = complexRight r.val := by
    have hh := congrArg (fun U : Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ]
      Projectivization.ComplexPlane2 => U (!₂[0, 1]) 0) h
    simpa [unitaryTwo_apply, twoMatrixMap] using hh
  apply Subtype.ext
  apply Quaternion.ext
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

theorem continuous_complexLeft : Continuous complexLeft := by
  have h := (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imI).mul
      (continuous_const : Continuous (fun _ : ℍ => Complex.I)))
  convert h using 1
  funext q
  apply Complex.ext <;> simp [complexLeft]

theorem continuous_complexRight : Continuous complexRight := by
  have h := (Complex.continuous_ofReal.comp Quaternion.continuous_imJ).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imK).mul
      (continuous_const : Continuous (fun _ : ℍ => Complex.I)))
  convert h using 1
  funext q
  apply Complex.ext <;> simp [complexRight]

/-- Continuity for the actual operator-norm topology, not a set-only matrix
parametrization. -/
theorem continuous_unitaryTwo : Continuous unitaryTwo := by
  rw [LinearIsometryEquiv.continuous_iff_coeContinuousLinearMap, continuous_clm_apply]
  intro v
  have hz := continuous_complexLeft.comp (continuous_subtype_val : Continuous (fun q : UnitSphere => q.val))
  have hw := continuous_complexRight.comp (continuous_subtype_val : Continuous (fun q : UnitSphere => q.val))
  change Continuous (fun q : UnitSphere => twoMatrixMap q.val v)
  unfold twoMatrixMap
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (hz.mul continuous_const).add (hw.mul continuous_const)
  · exact ((hw.star.neg).mul continuous_const).add (hz.star.mul continuous_const)

def projectiveUnitaryTwo (q : UnitSphere) :
    Projectivization.ProjectiveUnitaryGroup Projectivization.ComplexPlane2 :=
  Projectivization.unitaryClass Projectivization.ComplexPlane2 (unitaryTwo q)

theorem continuous_projectiveUnitaryTwo : Continuous projectiveUnitaryTwo :=
  (Projectivization.continuous_unitaryClass Projectivization.ComplexPlane2).comp continuous_unitaryTwo

/-- Antipodal quaternions give the same element of the actual PU(2) quotient. -/
@[simp] theorem projectiveUnitaryTwo_neg (q : UnitSphere) :
    projectiveUnitaryTwo (-q) = projectiveUnitaryTwo q := by
  have hdim : 1 < Module.rank ℂ Projectivization.ComplexPlane2 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Projectivization.ComplexPlane2]
  apply (Projectivization.unitaryClass_eq_iff_exists_norm_one_smul _ _ hdim).mpr
  refine ⟨-1, by simp, ?_⟩
  intro v
  rw [unitaryTwo_neg_apply, neg_one_smul]

end Quaternion
