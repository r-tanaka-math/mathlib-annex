/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochOrientation
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoost
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.Wigner

/-!
# Unitary ray actions and rotations of the actual Bloch sphere

A dot-preserving sphere equivalence extends by its three axis images. The
oriented Bargmann identity gives determinant one for a complex unitary.
Conversely, Wigner's dimension-two branch gives a unitary or an antiunitary
for a rotation; the same oriented identity excludes the antiunitary branch.
Both directions concern every sphere point, with the specified inverse.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization

namespace Projectivization.BlochSphere

theorem toEuclidean_injective : Function.Injective toEuclidean := by
  intro p q h
  ext
  · exact congrArg (fun x : AmbientSpace => x 0) h
  · exact congrArg (fun x : AmbientSpace => x 1) h
  · exact congrArg (fun x : AmbientSpace => x 2) h

@[simp]
theorem axis_toEuclidean (i : Fin 3) :
    (axis i).toEuclidean = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [axis, toEuclidean, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The specified real orthogonal map on the actual coordinate sphere. -/
def orthogonalEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) : BlochSphere ≃ BlochSphere where
  toFun p := unitSphereEquiv.symm ⟨R p.toEuclidean, by
    rw [R.norm_map]
    exact (unitSphereEquiv p).property⟩
  invFun p := unitSphereEquiv.symm ⟨R.symm p.toEuclidean, by
    rw [R.symm.norm_map]
    exact (unitSphereEquiv p).property⟩
  left_inv p := by
    apply unitSphereEquiv.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    change R.symm ((unitSphereEquiv
      (unitSphereEquiv.symm ⟨R p.toEuclidean, _⟩)).val) = p.toEuclidean
    simp only [Equiv.apply_symm_apply, R.symm_apply_apply]
  right_inv p := by
    apply unitSphereEquiv.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    change R ((unitSphereEquiv
      (unitSphereEquiv.symm ⟨R.symm p.toEuclidean, _⟩)).val) = p.toEuclidean
    simp only [Equiv.apply_symm_apply, R.apply_symm_apply]

@[simp]
theorem toEuclidean_orthogonalEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (p : BlochSphere) : (orthogonalEquiv R p).toEuclidean = R p.toEuclidean := by
  exact congrArg Subtype.val (unitSphereEquiv.apply_symm_apply _)

@[simp]
theorem orthogonalEquiv_symm (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    (orthogonalEquiv R).symm = orthogonalEquiv R.symm := by
  ext p : 1
  rfl

theorem dot_orthogonalEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (p q : BlochSphere) : dot (orthogonalEquiv R p) (orthogonalEquiv R q) = dot p q := by
  rw [← inner_toEuclidean, toEuclidean_orthogonalEquiv, toEuclidean_orthogonalEquiv,
    R.inner_map_map, inner_toEuclidean]

theorem orientedVolume_orthogonalEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (p q r : BlochSphere) :
    orientedVolume (orthogonalEquiv R p) (orthogonalEquiv R q)
        (orthogonalEquiv R r) = R.toLinearEquiv.toLinearMap.det * orientedVolume p q r := by
  simp only [orientedVolume, toEuclidean_orthogonalEquiv]
  have hvec : ![R p.toEuclidean, R q.toEuclidean, R r.toEuclidean] =
      R.toLinearEquiv.toLinearMap ∘ ![p.toEuclidean, q.toEuclidean, r.toEuclidean] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, Module.Basis.det_comp]

private def imageFrame (e : BlochSphere ≃ BlochSphere) : Fin 3 → AmbientSpace :=
  fun i => (e (axis i)).toEuclidean

private theorem imageFrame_orthonormal (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) : Orthonormal ℝ (imageFrame e) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [imageFrame, inner_toEuclidean, he]
  fin_cases i <;> fin_cases j <;> simp [axis, dot]

private def imageBasis (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) : OrthonormalBasis (Fin 3) ℝ AmbientSpace :=
  let b := basisOfOrthonormalOfCardEqFinrank (imageFrame_orthonormal e he) (by simp)
  b.toOrthonormalBasis (by
    simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using imageFrame_orthonormal e he)

private theorem imageBasis_apply (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) (i : Fin 3) :
    imageBasis e he i = (e (axis i)).toEuclidean := by
  simp only [imageBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank, imageFrame]

/-- The linear extension uses the actual orthonormal image frame. -/
def orthogonalExtension (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).equiv (imageBasis e he) (Equiv.refl (Fin 3))

theorem orthogonalExtension_axis (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) (i : Fin 3) :
    orthogonalExtension e he (axis i).toEuclidean = (e (axis i)).toEuclidean := by
  rw [axis_toEuclidean]
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply_basis
    (imageBasis e he) (Equiv.refl (Fin 3)) i).trans (imageBasis_apply e he i)

theorem orthogonalExtension_toEuclidean (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) (p : BlochSphere) :
    orthogonalExtension e he p.toEuclidean = (e p).toEuclidean := by
  apply (imageBasis e he).repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, imageBasis_apply]
  calc
    inner ℝ (e (axis i)).toEuclidean (orthogonalExtension e he p.toEuclidean) =
        inner ℝ (orthogonalExtension e he (axis i).toEuclidean)
          (orthogonalExtension e he p.toEuclidean) := by rw [orthogonalExtension_axis]
    _ = dot (axis i) p := by
      rw [LinearIsometryEquiv.inner_map_map, inner_toEuclidean]
    _ = dot (e (axis i)) (e p) := (he (axis i) p).symm
    _ = inner ℝ (e (axis i)).toEuclidean (e p).toEuclidean :=
      (inner_toEuclidean _ _).symm

theorem orthogonalEquiv_orthogonalExtension (e : BlochSphere ≃ BlochSphere)
    (he : ∀ p q, dot (e p) (e q) = dot p q) :
    orthogonalEquiv (orthogonalExtension e he) = e := by
  ext p : 1
  apply toEuclidean_injective
  rw [toEuclidean_orthogonalEquiv, orthogonalExtension_toEuclidean]

/-- A sphere equivalence determines at most one ambient real-linear map. -/
theorem orthogonalEquiv_injective : Function.Injective orthogonalEquiv := by
  intro R S h
  have hl : R.toLinearEquiv.toLinearMap = S.toLinearEquiv.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro i
    have hi := congrArg (fun e : BlochSphere ≃ BlochSphere => (e (axis i)).toEuclidean) h
    simpa only [toEuclidean_orthogonalEquiv, axis_toEuclidean] using! hi
  exact LinearIsometryEquiv.ext fun x => congrArg (fun L : AmbientSpace →ₗ[ℝ] AmbientSpace => L x) hl

/-- The projective action of a specified unitary in Bloch coordinates. -/
def unitaryAction (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) : BlochSphere ≃ BlochSphere :=
  (blochEquiv.symm.trans (ofLinearIsometryEquiv U)).trans blochEquiv

theorem unitaryAction_bloch (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (p : ℙ ℂ ComplexPlane2) : unitaryAction U (bloch p) = bloch (ofLinearIsometryEquiv U p) := by
  change bloch (ofLinearIsometryEquiv U (rayOfBloch (bloch p))) = _
  rw [rayOfBloch_bloch]

theorem dot_unitaryAction (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (p q : BlochSphere) : dot (unitaryAction U p) (unitaryAction U q) = dot p q := by
  have h := transitionProbability_ofLinearIsometryEquiv U (rayOfBloch p) (rayOfBloch q)
  rw [transitionProbability_eq_bloch_dot, transitionProbability_eq_bloch_dot,
    bloch_rayOfBloch, bloch_rayOfBloch] at h
  change (1 + dot (unitaryAction U p) (unitaryAction U q)) / 2 = (1 + dot p q) / 2 at h
  linarith

/-- The actual ambient rotation attached to the given unitary. -/
def unitaryRotation (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace := orthogonalExtension (unitaryAction U) (dot_unitaryAction U)

theorem orthogonalEquiv_unitaryRotation (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    orthogonalEquiv (unitaryRotation U) = unitaryAction U :=
  orthogonalEquiv_orthogonalExtension _ _

theorem unitaryRotation_bloch (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2)
    (p : ℙ ℂ ComplexPlane2) :
    unitaryRotation U (bloch p).toEuclidean = (bloch (ofLinearIsometryEquiv U p)).toEuclidean := by
  rw [unitaryRotation, orthogonalExtension_toEuclidean, unitaryAction_bloch]

/-- The orientation comes from complex linearity, not from a supplied sign. -/
@[simp]
theorem det_unitaryRotation (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    (unitaryRotation U).toLinearEquiv.toLinearMap.det = 1 := by
  have h := orientedVolume_bloch_unitary U
    (rayOfBloch (axis 0)) (rayOfBloch (axis 1)) (rayOfBloch (axis 2))
  change orientedVolume (unitaryAction U (axis 0)) (unitaryAction U (axis 1))
      (unitaryAction U (axis 2)) = _ at h
  rw [← orthogonalEquiv_unitaryRotation U, orientedVolume_orthogonalEquiv,
    bloch_rayOfBloch, bloch_rayOfBloch, bloch_rayOfBloch,
    orientedVolume_axes, mul_one] at h
  exact h

/-- Restrict a real orthogonal map and use the *same* Bloch inverse. -/
def rotationRayEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    ℙ ℂ ComplexPlane2 ≃ ℙ ℂ ComplexPlane2 :=
  (blochEquiv.trans (orthogonalEquiv R)).trans blochEquiv.symm

@[simp]
theorem bloch_rotationRayEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (p : ℙ ℂ ComplexPlane2) : bloch (rotationRayEquiv R p) = orthogonalEquiv R (bloch p) := by
  change bloch (rayOfBloch (orthogonalEquiv R (bloch p))) = _
  rw [bloch_rayOfBloch]

theorem transitionProbability_rotationRayEquiv (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (p q : ℙ ℂ ComplexPlane2) :
    transitionProbability (rotationRayEquiv R p) (rotationRayEquiv R q) =
      transitionProbability p q := by
  rw [transitionProbability_eq_bloch_dot, transitionProbability_eq_bloch_dot,
    bloch_rotationRayEquiv, bloch_rotationRayEquiv, dot_orthogonalEquiv]

/-- Every orientation-preserving real orthogonal map is the whole Bloch
action of an actual complex unitary. The antiunitary alternative is excluded
by the oriented triple, including in complex dimension two. -/
theorem exists_unitary_rotation (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) :
    ∃ U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2, unitaryRotation U = R := by
  rcases exists_linearIsometryEquiv_or_conjLinearIsometryEquiv
      (rotationRayEquiv R) (transitionProbability_rotationRayEquiv R) with
    ⟨U, hU⟩ | ⟨U, hU⟩
  · refine ⟨U, orthogonalEquiv_injective ?_⟩
    rw [orthogonalEquiv_unitaryRotation]
    ext p : 1
    have hp := congrArg bloch (congrFun hU (rayOfBloch p))
    simpa only [bloch_rotationRayEquiv, bloch_rayOfBloch] using! hp
  · have hp (p : BlochSphere) :
        bloch (ofSemilinearIsometryEquiv U (rayOfBloch p)) = orthogonalEquiv R p := by
      have hp := congrArg bloch (congrFun hU (rayOfBloch p))
      simpa only [bloch_rotationRayEquiv, bloch_rayOfBloch] using! hp
    have hvol := orientedVolume_bloch_antiunitary U
      (rayOfBloch (axis 0)) (rayOfBloch (axis 1)) (rayOfBloch (axis 2))
    rw [hp, hp, hp, orientedVolume_orthogonalEquiv, hR,
      bloch_rayOfBloch, bloch_rayOfBloch, bloch_rayOfBloch,
      orientedVolume_axes] at hvol
    norm_num at hvol

theorem unitaryRotation_symm (U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2) :
    unitaryRotation U.symm = (unitaryRotation U).symm := by
  apply orthogonalEquiv_injective
  rw [← orthogonalEquiv_symm, orthogonalEquiv_unitaryRotation,
    orthogonalEquiv_unitaryRotation]
  ext p : 1
  rfl

/-- The same unitary and its inverse realize the specified rotation and its
inverse on all rays; no independent inverse witness is chosen. -/
theorem exists_unitary_rotation_and_inverse (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) :
    ∃ U : ComplexPlane2 ≃ₗᵢ[ℂ] ComplexPlane2,
      unitaryRotation U = R ∧ unitaryRotation U.symm = R.symm := by
  obtain ⟨U, hU⟩ := exists_unitary_rotation R hR
  exact ⟨U, hU, by rw [unitaryRotation_symm, hU]⟩

end Projectivization.BlochSphere
