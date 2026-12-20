/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.PlaneOrientation
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostGraphs

/-!
# Unit quaternion conjugation gives actual SO(3) graphs

Conjugation is first a real linear isometry of the actual quaternion algebra.
Its restriction preserves the imaginary unit sphere. The determinant of the
resulting three-dimensional map is calculated from the oriented axis triple;
the coordinate polynomial is `(normSq q)^3`. Thus the graph supplier comes
from actual quaternion multiplication and does not assume surjectivity of a
quaternion-to-rotation parametrization.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

def conjugationLinearIsometryEquiv (q : ℍ) (hq : ‖q‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toLinearEquiv :=
    { toFun v := star q * v * q
      invFun v := q * v * star q
      map_add' u v := by simp only [mul_add, add_mul]
      map_smul' c v := by simp only [Algebra.mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      left_inv v := by
        calc
          q * (star q * v * q) * star q = (q * star q) * v * (q * star q) := by
            simp only [mul_assoc]
          _ = v := by rw [mul_star_eq_one_of_norm_eq_one hq]; simp
      right_inv v := by
        calc
          star q * (q * v * star q) * q = (star q * q) * v * (star q * q) := by
            simp only [mul_assoc]
          _ = v := by rw [star_mul_eq_one_of_norm_eq_one hq]; simp }
  norm_map' v := by
    change ‖star q * v * q‖ = ‖v‖
    rw [norm_mul, norm_mul, norm_star, hq, one_mul, mul_one]

@[simp] theorem conjugationLinearIsometryEquiv_apply (q : ℍ) (hq : ‖q‖ = 1) (v : ℍ) :
    conjugationLinearIsometryEquiv q hq v = star q * v * q := rfl

@[simp] theorem conjugationLinearIsometryEquiv_symm_apply (q : ℍ) (hq : ‖q‖ = 1) (v : ℍ) :
    (conjugationLinearIsometryEquiv q hq).symm v = q * v * star q := rfl

theorem re_conjugationLinearIsometryEquiv (q : ℍ) (hq : ‖q‖ = 1) (v : ℍ) :
    (conjugationLinearIsometryEquiv q hq v).re = v.re := by
  change (star q * v * q).re = v.re
  rw [re_mul_comm (star q * v) q, ← mul_assoc,
    mul_star_eq_one_of_norm_eq_one hq, one_mul]

theorem re_conjugationLinearIsometryEquiv_symm (q : ℍ) (hq : ‖q‖ = 1) (v : ℍ) :
    ((conjugationLinearIsometryEquiv q hq).symm v).re = v.re := by
  change (q * v * star q).re = v.re
  rw [re_mul_comm (q * v) (star q), ← mul_assoc,
    star_mul_eq_one_of_norm_eq_one hq, one_mul]

def conjugationImaginaryEquiv (q : ℍ) (hq : ‖q‖ = 1) : ImaginaryUnit ≃ ImaginaryUnit where
  toFun x := ⟨conjugationLinearIsometryEquiv q hq x,
    by rw [re_conjugationLinearIsometryEquiv, x.re_eq_zero],
    by rw [LinearIsometryEquiv.norm_map, x.norm_eq_one]⟩
  invFun x := ⟨(conjugationLinearIsometryEquiv q hq).symm x,
    by rw [re_conjugationLinearIsometryEquiv_symm, x.re_eq_zero],
    by rw [LinearIsometryEquiv.norm_map, x.norm_eq_one]⟩
  left_inv x := Subtype.ext ((conjugationLinearIsometryEquiv q hq).symm_apply_apply x)
  right_inv x := Subtype.ext ((conjugationLinearIsometryEquiv q hq).apply_symm_apply x)

@[simp] theorem conjugationImaginaryEquiv_val (q : ℍ) (hq : ‖q‖ = 1) (x : ImaginaryUnit) :
    (conjugationImaginaryEquiv q hq x : ℍ) = star q * x * q := rfl

theorem inner_imaginaryUnit (x y : ImaginaryUnit) :
    inner ℝ (x : ℍ) (y : ℍ) =
      Projectivization.BlochSphere.dot x.toBlochSphere y.toBlochSphere := by
  simp [Quaternion.inner_def, Quaternion.re_mul, x.re_eq_zero, y.re_eq_zero,
    ImaginaryUnit.toBlochSphere, Projectivization.BlochSphere.dot] <;> ring

def blochConjugationEquiv (q : ℍ) (hq : ‖q‖ = 1) :
    Projectivization.BlochSphere ≃ Projectivization.BlochSphere :=
  (ImaginaryUnit.blochSphereEquiv.symm.trans (conjugationImaginaryEquiv q hq)).trans
    ImaginaryUnit.blochSphereEquiv

theorem blochConjugationEquiv_toBlochSphere (q : ℍ) (hq : ‖q‖ = 1) (x : ImaginaryUnit) :
    blochConjugationEquiv q hq x.toBlochSphere =
      (conjugationImaginaryEquiv q hq x).toBlochSphere := by
  change (conjugationImaginaryEquiv q hq (ImaginaryUnit.ofBlochSphere x.toBlochSphere)).toBlochSphere = _
  rw [ImaginaryUnit.ofBlochSphere_toBlochSphere]

theorem dot_blochConjugationEquiv (q : ℍ) (hq : ‖q‖ = 1)
    (p r : Projectivization.BlochSphere) :
    Projectivization.BlochSphere.dot (blochConjugationEquiv q hq p)
        (blochConjugationEquiv q hq r) = Projectivization.BlochSphere.dot p r := by
  obtain ⟨x, rfl⟩ := ImaginaryUnit.blochSphereEquiv.surjective p
  obtain ⟨y, rfl⟩ := ImaginaryUnit.blochSphereEquiv.surjective r
  change Projectivization.BlochSphere.dot (blochConjugationEquiv q hq x.toBlochSphere)
    (blochConjugationEquiv q hq y.toBlochSphere) = Projectivization.BlochSphere.dot x.toBlochSphere y.toBlochSphere
  rw [blochConjugationEquiv_toBlochSphere, blochConjugationEquiv_toBlochSphere,
    ← inner_imaginaryUnit, ← inner_imaginaryUnit]
  exact (conjugationLinearIsometryEquiv q hq).inner_map_map x y

def conjugationRotation (q : ℍ) (hq : ‖q‖ = 1) :
    Projectivization.BlochSphere.AmbientSpace ≃ₗᵢ[ℝ] Projectivization.BlochSphere.AmbientSpace :=
  Projectivization.BlochSphere.orthogonalExtension (blochConjugationEquiv q hq)
    (dot_blochConjugationEquiv q hq)

theorem orthogonalEquiv_conjugationRotation (q : ℍ) (hq : ‖q‖ = 1) :
    Projectivization.BlochSphere.orthogonalEquiv (conjugationRotation q hq) =
      blochConjugationEquiv q hq :=
  Projectivization.BlochSphere.orthogonalEquiv_orthogonalExtension _ _

theorem conjugationRotation_toBlochSphere (q : ℍ) (hq : ‖q‖ = 1) (x : ImaginaryUnit) :
    conjugationRotation q hq x.toBlochSphere.toEuclidean =
      (conjugationImaginaryEquiv q hq x).toBlochSphere.toEuclidean := by
  rw [conjugationRotation,
    Projectivization.BlochSphere.orthogonalExtension_toEuclidean,
    blochConjugationEquiv_toBlochSphere]

/-- The determinant polynomial of quaternion conjugation has positive sign.
The normalization enters only after this coordinate identity. -/
theorem orientedVolume_blochConjugation_axes (q : ℍ) (hq : ‖q‖ = 1) :
    Projectivization.BlochSphere.orientedVolume
      (blochConjugationEquiv q hq (Projectivization.BlochSphere.axis 0))
      (blochConjugationEquiv q hq (Projectivization.BlochSphere.axis 1))
      (blochConjugationEquiv q hq (Projectivization.BlochSphere.axis 2)) =
        (Quaternion.normSq q) ^ 3 := by
  rw [Projectivization.BlochSphere.orientedVolume_coordinates]
  norm_num [blochConjugationEquiv, ImaginaryUnit.blochSphereEquiv,
    conjugationImaginaryEquiv, conjugationLinearIsometryEquiv,
    ImaginaryUnit.toBlochSphere, ImaginaryUnit.ofBlochSphere,
    Projectivization.BlochSphere.axis, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.normSq_def'] <;> ring

@[simp] theorem det_conjugationRotation (q : ℍ) (hq : ‖q‖ = 1) :
    (conjugationRotation q hq).toLinearEquiv.toLinearMap.det = 1 := by
  have h := orientedVolume_blochConjugation_axes q hq
  rw [← orthogonalEquiv_conjugationRotation,
    Projectivization.BlochSphere.orientedVolume_orthogonalEquiv,
    Projectivization.BlochSphere.orientedVolume_axes,
    normSq_eq_one_of_norm_eq_one hq, one_pow, mul_one] at h
  exact h

/-- The same actual unitary graph supplier applies to each quaternion
conjugation rotation, with its actual inverse retained. -/
theorem exists_unitary_conjugationRotation (q : ℍ) (hq : ‖q‖ = 1) :
    ∃ U : Projectivization.ComplexPlane2 ≃ₗᵢ[ℂ] Projectivization.ComplexPlane2,
      Projectivization.BlochSphere.unitaryRotation U = conjugationRotation q hq ∧
      Projectivization.BlochSphere.unitaryRotation U.symm = (conjugationRotation q hq).symm :=
  Projectivization.BlochSphere.exists_unitary_rotation_and_inverse _ (det_conjugationRotation q hq)

/-- Point membership in the quaternion plane equals membership in the
entire graph of the corresponding actual real rotation. -/
theorem mem_intertwiningPlane_iff_sphereGraph (q : ℍ) (hq : ‖q‖ = 1)
    (x y : ImaginaryUnit) :
    q ∈ intertwiningPlane x y ↔
      (x.toBlochSphere, y.toBlochSphere) ∈
        Projectivization.BlochSphere.sphereGraph (conjugationRotation q hq) := by
  have he : conjugationImaginaryEquiv q hq x = y ↔ q ∈ intertwiningPlane x y := by
    rw [Subtype.ext_iff]
    change star q * (x : ℍ) * q = (y : ℍ) ↔ (x : ℍ) * q = q * y
    constructor
    · intro h
      have hh := congrArg (fun z : ℍ => q * z) h
      simpa only [← mul_assoc, mul_star_eq_one_of_norm_eq_one hq, one_mul] using hh
    · intro h
      have hh := congrArg (fun z : ℍ => star q * z) h
      simpa only [← mul_assoc, star_mul_eq_one_of_norm_eq_one hq, one_mul] using hh
  change q ∈ intertwiningPlane x y ↔
    conjugationRotation q hq x.toBlochSphere.toEuclidean = y.toBlochSphere.toEuclidean
  rw [conjugationRotation_toBlochSphere, Projectivization.BlochSphere.toEuclidean_injective.eq_iff]
  exact he.symm.trans ImaginaryUnit.blochSphereEquiv.injective.eq_iff.symm

end Quaternion
