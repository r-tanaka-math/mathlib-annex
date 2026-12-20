/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochUnitary
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.UnitaryTopology
import Mathlib.Topology.Separation.Hausdorff

/-!
# PU(2) and the determinant-one orthogonal group

The domain is the existing quotient by the actual unitary ray-action kernel.
The target is the determinant-one subgroup of the actual real linear isometry
group. The Bloch correspondence constructs a multiplicative equivalence and a
homeomorphism for the operator-norm quotient topology. The inverse and ray
action are those of the same equivalence. No continuous section is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization.BlochSphere

/-- SO(3), realized as the determinant-one subgroup of real isometries. -/
def rotationGroup : Subgroup (AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) where
  carrier := {R | R.toLinearEquiv.toLinearMap.det = 1}
  one_mem' := by
    change (LinearMap.id : AmbientSpace →ₗ[ℝ] AmbientSpace).det = 1
    simp
  mul_mem' := by
    intro R S hR hS
    change (R.toLinearEquiv.toLinearMap.comp S.toLinearEquiv.toLinearMap).det = 1
    rw [LinearMap.det_comp, hR, hS, mul_one]
  inv_mem' := by
    intro R hR
    change R.toLinearEquiv.symm.toLinearMap.det = 1
    rw [LinearEquiv.det_coe_symm, hR, inv_one]

theorem rotationRayEquiv_one : rotationRayEquiv (1 : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) = 1 := by
  ext p
  apply bloch_injective
  apply toEuclidean_injective
  simp only [bloch_rotationRayEquiv, toEuclidean_orthogonalEquiv]
  rfl

theorem rotationRayEquiv_mul (R S : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    rotationRayEquiv (R * S) = rotationRayEquiv R * rotationRayEquiv S := by
  ext p
  apply bloch_injective
  apply toEuclidean_injective
  change (bloch (rotationRayEquiv (R * S) p)).toEuclidean =
    (bloch (rotationRayEquiv R (rotationRayEquiv S p))).toEuclidean
  simp only [bloch_rotationRayEquiv, toEuclidean_orthogonalEquiv]
  rfl

def rotationActionHom : rotationGroup →* Equiv.Perm (ℙ ℂ ComplexPlane2) where
  toFun R := rotationRayEquiv R.val
  map_one' := rotationRayEquiv_one
  map_mul' R S := rotationRayEquiv_mul R.val S.val

theorem rotationRayEquiv_injective : Function.Injective rotationRayEquiv := by
  intro R S h
  apply orthogonalEquiv_injective
  ext p : 1
  have hp := congrArg bloch (congrArg (fun e : Equiv.Perm (ℙ ℂ ComplexPlane2) =>
    e (rayOfBloch p)) h)
  simpa only [bloch_rotationRayEquiv, bloch_rayOfBloch] using hp

theorem rotationActionHom_injective : Function.Injective rotationActionHom := by
  intro R S h
  apply Subtype.ext
  exact rotationRayEquiv_injective h

theorem rotationRayEquiv_unitaryRotation (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    rotationRayEquiv (unitaryRotation U) = unitaryActionHom ComplexPlane2 U := by
  ext p
  apply bloch_injective
  rw [bloch_rotationRayEquiv, orthogonalEquiv_unitaryRotation, unitaryAction_bloch]
  rfl

/-- The continuous rotation homomorphism before passage to scalar phases. -/
def unitaryRotationHom : (ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) →* rotationGroup where
  toFun U := ⟨unitaryRotation U, det_unitaryRotation U⟩
  map_one' := by
    apply rotationActionHom_injective
    change rotationRayEquiv (unitaryRotation 1) = rotationActionHom 1
    rw [rotationRayEquiv_unitaryRotation, map_one, map_one]
  map_mul' U V := by
    apply rotationActionHom_injective
    change rotationRayEquiv (unitaryRotation (U * V)) =
      rotationActionHom (⟨unitaryRotation U, det_unitaryRotation U⟩ *
        ⟨unitaryRotation V, det_unitaryRotation V⟩)
    rw [map_mul]
    change rotationRayEquiv (unitaryRotation (U * V)) =
      rotationRayEquiv (unitaryRotation U) * rotationRayEquiv (unitaryRotation V)
    rw [rotationRayEquiv_unitaryRotation, rotationRayEquiv_unitaryRotation,
      rotationRayEquiv_unitaryRotation, map_mul]

@[simp]
theorem rotationActionHom_unitaryRotationHom (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    rotationActionHom (unitaryRotationHom U) = unitaryActionHom ComplexPlane2 U :=
  rotationRayEquiv_unitaryRotation U

theorem unitaryRotationHom_surjective : Function.Surjective unitaryRotationHom := by
  intro R
  obtain ⟨U, hU⟩ := exists_unitary_rotation R.val R.property
  exact ⟨U, Subtype.ext hU⟩

/-- The kernel is literally the previously defined ray-action kernel. -/
theorem unitaryRotationHom_ker : unitaryRotationHom.ker = (unitaryActionHom ComplexPlane2).ker := by
  ext U
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    have hh := congrArg rotationActionHom h
    simpa only [rotationActionHom_unitaryRotationHom, map_one] using hh
  · intro h
    apply rotationActionHom_injective
    rw [rotationActionHom_unitaryRotationHom, h, map_one]

def projectiveRotationHom : ProjectiveUnitaryGroup ComplexPlane2 →* rotationGroup :=
  QuotientGroup.lift (unitaryActionHom ComplexPlane2).ker unitaryRotationHom
    (by rw [unitaryRotationHom_ker])

@[simp]
theorem projectiveRotationHom_unitaryClass (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    projectiveRotationHom (unitaryClass ComplexPlane2 U) = unitaryRotationHom U := rfl

theorem rotationActionHom_projectiveRotationHom (g : ProjectiveUnitaryGroup ComplexPlane2) :
    rotationActionHom (projectiveRotationHom g) = projectiveUnitaryAction ComplexPlane2 g := by
  induction g using QuotientGroup.induction_on with
  | H U => exact rotationActionHom_unitaryRotationHom U

theorem projectiveRotationHom_bijective : Function.Bijective projectiveRotationHom := by
  constructor
  · intro g h hgh
    apply projectiveUnitaryAction_injective ComplexPlane2
    simpa only [rotationActionHom_projectiveRotationHom] using congrArg rotationActionHom hgh
  · intro R
    obtain ⟨U, hU⟩ := unitaryRotationHom_surjective R
    exact ⟨unitaryClass ComplexPlane2 U, hU⟩

/-- The actual PU(2) quotient and SO(3), as groups. -/
def projectiveUnitaryRotationEquiv : ProjectiveUnitaryGroup ComplexPlane2 ≃* rotationGroup :=
  MulEquiv.ofBijective projectiveRotationHom projectiveRotationHom_bijective

@[simp]
theorem projectiveUnitaryRotationEquiv_unitaryClass (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    projectiveUnitaryRotationEquiv (unitaryClass ComplexPlane2 U) = unitaryRotationHom U := rfl

theorem projectiveUnitaryRotationEquiv_action (g : ProjectiveUnitaryGroup ComplexPlane2)
    (p : ℙ ℂ ComplexPlane2) :
    bloch (projectiveUnitaryAction ComplexPlane2 g p) =
      orthogonalEquiv (projectiveUnitaryRotationEquiv g).val (bloch p) := by
  rw [← rotationActionHom_projectiveRotationHom]
  exact bloch_rotationRayEquiv _ p

theorem projectiveUnitaryRotationEquiv_inv (g : ProjectiveUnitaryGroup ComplexPlane2) :
    projectiveUnitaryRotationEquiv g⁻¹ = (projectiveUnitaryRotationEquiv g)⁻¹ :=
  map_inv _ g

private theorem toEuclidean_eq_axes (p : BlochSphere) :
    p.toEuclidean = p.x • (axis 0).toEuclidean + p.y • (axis 1).toEuclidean +
      p.z • (axis 2).toEuclidean := by
  ext i
  fin_cases i <;> simp [axis, toEuclidean]

/-- Continuity of the actual Bloch action is proved on spinor coordinates;
no topology is assumed on the abstract projective quotient. -/
theorem continuous_toEuclidean_bloch_unitary (p : ℙ ℂ ComplexPlane2) :
    Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 =>
      (bloch (ofLinearIsometryEquiv U p)).toEuclidean) := by
  let v := p.unitRepresentative
  have hv : v ≠ 0 := p.unitRepresentative_ne_zero
  have hcoord (i : Fin 2) :
      Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 => U v i) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).continuous.comp
      (LinearIsometryEquiv.continuous_apply_const v)
  have hr (i : Fin 2) := Complex.continuous_re.comp (hcoord i)
  have hi (i : Fin 2) := Complex.continuous_im.comp (hcoord i)
  have hx : Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 =>
      (bloch (ofLinearIsometryEquiv U p)).x) := by
    have h := (((hr 0).mul (hr 1)).add ((hi 0).mul (hi 1))).const_mul 2
    convert h using 1
    funext U
    rw [← p.mk_unitRepresentative]
    change (bloch (Projectivization.mk ℂ (U v) (by simpa only [map_zero] using U.injective.ne hv))).x = _
    rw [(bloch_mk_coordinates (U v) (by simpa only [map_zero] using U.injective.ne hv)).1,
      U.norm_map, p.norm_unitRepresentative, one_pow, div_one]
    rfl
  have hy : Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 =>
      (bloch (ofLinearIsometryEquiv U p)).y) := by
    have h := (((hr 0).mul (hi 1)).sub ((hi 0).mul (hr 1))).const_mul 2
    convert h using 1
    funext U
    rw [← p.mk_unitRepresentative]
    change (bloch (Projectivization.mk ℂ (U v) (by simpa only [map_zero] using U.injective.ne hv))).y = _
    rw [(bloch_mk_coordinates (U v) (by simpa only [map_zero] using U.injective.ne hv)).2.1,
      U.norm_map, p.norm_unitRepresentative, one_pow, div_one]
    rfl
  have hz : Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 =>
      (bloch (ofLinearIsometryEquiv U p)).z) := by
    have h := (((hr 0).pow 2).add ((hi 0).pow 2)).sub ((hr 1).pow 2) |>.sub ((hi 1).pow 2)
    convert h using 1
    funext U
    rw [← p.mk_unitRepresentative]
    change (bloch (Projectivization.mk ℂ (U v) (by simpa only [map_zero] using U.injective.ne hv))).z = _
    rw [(bloch_mk_coordinates (U v) (by simpa only [map_zero] using U.injective.ne hv)).2.2,
      U.norm_map, p.norm_unitRepresentative, one_pow, div_one]
    rfl
  have h := ((hx.smul (continuous_const (y := (axis 0).toEuclidean))).add
    (hy.smul (continuous_const (y := (axis 1).toEuclidean)))).add
    (hz.smul (continuous_const (y := (axis 2).toEuclidean)))
  convert h using 1
  funext U
  exact toEuclidean_eq_axes _

theorem continuous_unitaryRotation : Continuous unitaryRotation := by
  rw [LinearIsometryEquiv.continuous_iff_coeContinuousLinearMap, continuous_clm_apply]
  intro x
  have haxis (i : Fin 3) : Continuous (fun U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2 =>
      unitaryRotation U (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
    have h := continuous_toEuclidean_bloch_unitary (rayOfBloch (axis i))
    convert h using 1
    funext U
    rw [← axis_toEuclidean, ← bloch_rayOfBloch (axis i), unitaryRotation_bloch, bloch_rayOfBloch]
  have hx : x = ∑ i : Fin 3, x i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    symm
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hs := continuous_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => (haxis i).const_smul (x i))
  convert hs using 1
  funext U
  calc
    unitaryRotation U x =
        unitaryRotation U (∑ i : Fin 3, x i • EuclideanSpace.basisFun (Fin 3) ℝ i) :=
      congrArg (unitaryRotation U) hx
    _ = ∑ i : Fin 3, x i • unitaryRotation U (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      simp only [map_sum, map_smul]

theorem continuous_unitaryRotationHom : Continuous unitaryRotationHom :=
  continuous_unitaryRotation.subtype_mk _

theorem continuous_projectiveUnitaryRotationEquiv : Continuous projectiveUnitaryRotationEquiv := by
  rw [continuous_projectiveUnitary_iff ComplexPlane2]
  exact continuous_unitaryRotationHom

/-- The same group equivalence, with actual quotient and operator-norm
topologies. Compactness is used only after its map has been proved continuous. -/
def projectiveUnitaryRotationHomeomorph : ProjectiveUnitaryGroup ComplexPlane2 ≃ₜ rotationGroup :=
  projectiveUnitaryRotationEquiv.toEquiv.toHomeomorphOfContinuousClosed
    continuous_projectiveUnitaryRotationEquiv continuous_projectiveUnitaryRotationEquiv.isClosedMap

@[simp]
theorem projectiveUnitaryRotationHomeomorph_apply (g : ProjectiveUnitaryGroup ComplexPlane2) :
    projectiveUnitaryRotationHomeomorph g = projectiveUnitaryRotationEquiv g := rfl

@[simp]
theorem projectiveUnitaryRotationHomeomorph_symm_apply (R : rotationGroup) :
    projectiveUnitaryRotationHomeomorph.symm R = projectiveUnitaryRotationEquiv.symm R := rfl

end Projectivization.BlochSphere
