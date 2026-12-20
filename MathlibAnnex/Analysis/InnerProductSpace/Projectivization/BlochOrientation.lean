/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochSphere
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.AntiunitaryRigidity
import Mathlib.LinearAlgebra.Determinant

/-!
# The oriented Bloch triple and the Bargmann invariant

The orientation of a Bloch triple is the imaginary part of its cyclic
three-vector inner-product invariant. This supplies the sign of the real
orthogonal action of a unitary or an antiunitary, without a connectedness
assumption or a choice of phase. All three arbitrary nonzero representatives
are retained in the evaluation theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization

private def spinorSq (v : ComplexPlane2) : ℝ :=
  (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2

private theorem norm_sq_spinorSq (v : ComplexPlane2) : ‖v‖ ^ 2 = spinorSq v := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.sq_norm,
    Complex.normSq_apply, spinorSq]
  ring

namespace BlochSphere

/-- Oriented volume of three Bloch vectors in the standard orientation. -/
def orientedVolume (p q r : BlochSphere) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![p.toEuclidean, q.toEuclidean, r.toEuclidean]

theorem orientedVolume_coordinates (p q r : BlochSphere) :
    orientedVolume p q r =
      p.x * (q.y * r.z - q.z * r.y) -
        p.y * (q.x * r.z - q.z * r.x) +
        p.z * (q.x * r.y - q.y * r.x) := by
  simp [orientedVolume, Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, toEuclidean]
  ring

@[simp]
theorem orientedVolume_axes : orientedVolume (axis 0) (axis 1) (axis 2) = 1 := by
  simp [orientedVolume_coordinates, axis]

end BlochSphere

/-- The cyclic Bargmann invariant recovers the orientation as well as the
transition probabilities. The sign corresponds to Lean's conjugate-first
inner product convention. -/
theorem orientedVolume_bloch_mk (v w u : ComplexPlane2)
    (hv : v ≠ 0) (hw : w ≠ 0) (hu : u ≠ 0) :
    BlochSphere.orientedVolume (bloch (mk ℂ v hv))
        (bloch (mk ℂ w hw)) (bloch (mk ℂ u hu)) =
      4 * (inner ℂ v w * inner ℂ w u * inner ℂ u v).im /
        (‖v‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2) := by
  obtain ⟨vx, vy, vz⟩ := bloch_mk_coordinates v hv
  obtain ⟨wx, wy, wz⟩ := bloch_mk_coordinates w hw
  obtain ⟨ux, uy, uz⟩ := bloch_mk_coordinates u hu
  rw [BlochSphere.orientedVolume_coordinates, vx, vy, vz, wx, wy, wz, ux, uy, uz]
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    RCLike.inner_apply, norm_sq_spinorSq]
  have hv' : spinorSq v ≠ 0 := by
    rw [← norm_sq_spinorSq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hw' : spinorSq w ≠ 0 := by
    rw [← norm_sq_spinorSq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hu' : spinorSq u ≠ 0 := by
    rw [← norm_sq_spinorSq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
    Fin.succ_zero_eq_one']
  field_simp [hv', hw', hu']
  ring

/-- Every complex unitary preserves the orientation of every actual ray
triple. No orientation is imposed as an input assumption. -/
theorem orientedVolume_bloch_unitary
    (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (p q r : ℙ ℂ ComplexPlane2) :
    BlochSphere.orientedVolume (bloch (ofLinearIsometryEquiv U p))
        (bloch (ofLinearIsometryEquiv U q)) (bloch (ofLinearIsometryEquiv U r)) =
      BlochSphere.orientedVolume (bloch p) (bloch q) (bloch r) := by
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  induction r using Projectivization.ind with | h u hu =>
  simp only [ofLinearIsometryEquiv, Equiv.coe_fn_mk, map_mk,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, orientedVolume_bloch_mk,
    U.inner_map_map, U.norm_map]

/-- Every antiunitary reverses the orientation. Dimension two is included
directly in the same triple calculation. -/
theorem orientedVolume_bloch_antiunitary
    (U : ComplexPlane2 ≃ₗᵢ⋆[ℂ] ComplexPlane2)
    (p q r : ℙ ℂ ComplexPlane2) :
    BlochSphere.orientedVolume (bloch (ofSemilinearIsometryEquiv U p))
        (bloch (ofSemilinearIsometryEquiv U q)) (bloch (ofSemilinearIsometryEquiv U r)) =
      -BlochSphere.orientedVolume (bloch p) (bloch q) (bloch r) := by
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  induction r using Projectivization.ind with | h u hu =>
  simp only [ofSemilinearIsometryEquiv, Equiv.coe_fn_mk, map_mk,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, orientedVolume_bloch_mk,
    U.inner_map_map_conj, U.norm_map, ← star_mul']
  simp only [Complex.star_def, Complex.conj_im]
  ring

end Projectivization
