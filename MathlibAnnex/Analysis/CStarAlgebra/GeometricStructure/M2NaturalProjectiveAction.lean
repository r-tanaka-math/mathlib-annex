/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2ProjectiveGeneralLinear
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2ContinuousOrientation
import MathlibAnnex.Analysis.Quaternion.PlaneLinearActionManifold

/-!
# The natural oriented-frame projective action on actual M₂ filters

This is the geometric section obtained by applying the specified real
invertible map to a frame and using positive Gram–Schmidt. Its underlying
plane action is the actual linear image. Nonzero scalar independence is
proved from the square determinant on a two-plane. Thus the resulting section
depends only on the native PGL₄ class, with the same inverse class.

Unlike a fiberwise chosen orientation section, this section is proved real
analytic on the literal native sphere product, in both directions.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion MatrixGroups Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Quaternion Projectivization.BlochSphere

def filterPlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) :
    Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :=
  (filterQuaternionPlaneEquiv.trans (OrientedTwoPlane.mapLinear U)).trans
    filterQuaternionPlaneEquiv.symm

@[simp] theorem filterQuaternionPlaneEquiv_filterPlaneLinearEquiv
    (U : ℍ ≃ₗ[ℝ] ℍ) (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterQuaternionPlaneEquiv (filterPlaneLinearEquiv U F) =
      OrientedTwoPlane.mapLinear U (filterQuaternionPlaneEquiv F) := by
  exact filterQuaternionPlaneEquiv.apply_symm_apply _

@[simp] theorem filterPlaneLinearEquiv_symm (U : ℍ ≃ₗ[ℝ] ℍ) :
    (filterPlaneLinearEquiv U).symm = filterPlaneLinearEquiv U.symm := by
  ext F
  rfl

theorem filterUnderlyingPlane_filterPlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterUnderlyingPlane (filterPlaneLinearEquiv U F) =
      quaternionPlaneLinearAction U (filterUnderlyingPlane F) := by
  apply Subtype.ext
  change (filterQuaternionPlaneEquiv (filterPlaneLinearEquiv U F)).toSubmodule = _
  rw [filterQuaternionPlaneEquiv_filterPlaneLinearEquiv, OrientedTwoPlane.toSubmodule_mapLinear]
  rfl

theorem filterPlaneLinearEquiv_eq_of_action_eq (U V : ℍ ≃ₗ[ℝ] ℍ)
    (hUV : quaternionPlaneLinearAction U = quaternionPlaneLinearAction V) :
    filterPlaneLinearEquiv U = filterPlaneLinearEquiv V := by
  obtain ⟨c, hc, h⟩ := (quaternionPlaneLinearAction_eq_iff U V).mp hUV
  rw [filterPlaneLinearEquiv, filterPlaneLinearEquiv,
    OrientedTwoPlane.mapLinear_eq_of_pointwise_smul U V c hc h]

def filterPlaneLinearEquivHom : (ℍ ≃ₗ[ℝ] ℍ) →*
    Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) where
  toFun := filterPlaneLinearEquiv
  map_one' := by
    apply Equiv.ext
    intro F
    apply filterQuaternionPlaneEquiv.injective
    rw [filterQuaternionPlaneEquiv_filterPlaneLinearEquiv]
    exact congrArg (fun e : Equiv.Perm OrientedTwoPlane => e (filterQuaternionPlaneEquiv F))
      OrientedTwoPlane.mapLinear_refl
  map_mul' U V := by
    apply Equiv.ext
    intro F
    apply filterQuaternionPlaneEquiv.injective
    change filterQuaternionPlaneEquiv (filterPlaneLinearEquiv (U * V) F) =
      filterQuaternionPlaneEquiv (filterPlaneLinearEquiv U (filterPlaneLinearEquiv V F))
    rw [filterQuaternionPlaneEquiv_filterPlaneLinearEquiv,
      filterQuaternionPlaneEquiv_filterPlaneLinearEquiv,
      filterQuaternionPlaneEquiv_filterPlaneLinearEquiv]
    exact congrArg (fun e : Equiv.Perm OrientedTwoPlane => e (filterQuaternionPlaneEquiv F))
      (OrientedTwoPlane.mapLinearHom.map_mul U V)

theorem isClosureEquiv_meetClosure_filterPlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) :
    ClosureOperator.IsClosureEquiv
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
      (filterPlaneLinearEquiv U) :=
  (isClosureEquiv_meetClosure_iff_exists_plane_linearAction _).mpr
    ⟨U, filterUnderlyingPlane_filterPlaneLinearEquiv U⟩

def naturalLinearMeetHom : (ℍ ≃ₗ[ℝ] ℍ) →* MeetAutomorphism where
  toFun U := ⟨filterPlaneLinearEquiv U, isClosureEquiv_meetClosure_filterPlaneLinearEquiv U⟩
  map_one' := Subtype.ext filterPlaneLinearEquivHom.map_one
  map_mul' U V := Subtype.ext (filterPlaneLinearEquivHom.map_mul U V)

theorem naturalLinearMeetHom_eq_of_action_eq (U V : ℍ ≃ₗ[ℝ] ℍ)
    (hUV : quaternionPlaneLinearAction U = quaternionPlaneLinearAction V) :
    naturalLinearMeetHom U = naturalLinearMeetHom V :=
  Subtype.ext (filterPlaneLinearEquiv_eq_of_action_eq U V hUV)

/-- Choose only a representative of an already proved scalar quotient.
The induced action is independent of that choice by the preceding theorem;
no orientation is chosen in an individual Grassmannian fiber. -/
def naturalMeetProjectiveSection : QuaternionPlaneProjectiveGroup →* MeetAutomorphism where
  toFun g := naturalLinearMeetHom g.property.choose
  map_one' := by
    change naturalLinearMeetHom ((1 : QuaternionPlaneProjectiveGroup).property.choose) = 1
    rw [naturalLinearMeetHom_eq_of_action_eq _ 1 (by
      exact (1 : QuaternionPlaneProjectiveGroup).property.choose_spec.trans
        quaternionPlaneLinearActionHom.map_one.symm), map_one]
  map_mul' g k := by
    change naturalLinearMeetHom (g * k).property.choose =
      naturalLinearMeetHom g.property.choose * naturalLinearMeetHom k.property.choose
    rw [← map_mul]
    apply naturalLinearMeetHom_eq_of_action_eq
    change quaternionPlaneLinearActionHom (g * k).property.choose =
      quaternionPlaneLinearActionHom (g.property.choose * k.property.choose)
    rw [map_mul, g.property.choose_spec, k.property.choose_spec,
      (g * k).property.choose_spec]
    rfl

@[simp] theorem naturalMeetProjectiveSection_of_linear (U : ℍ ≃ₗ[ℝ] ℍ) :
    naturalMeetProjectiveSection ⟨quaternionPlaneLinearAction U, U, rfl⟩ =
      naturalLinearMeetHom U := by
  change naturalLinearMeetHom
    (⟨quaternionPlaneLinearAction U, U, rfl⟩ : QuaternionPlaneProjectiveGroup).property.choose = _
  apply naturalLinearMeetHom_eq_of_action_eq
  exact (⟨quaternionPlaneLinearAction U, U, rfl⟩ : QuaternionPlaneProjectiveGroup).property.choose_spec

@[simp] theorem meetProjectiveHom_naturalMeetProjectiveSection (g : QuaternionPlaneProjectiveGroup) :
    meetProjectiveHom (naturalMeetProjectiveSection g) = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro L
  obtain ⟨F, rfl⟩ := filterUnderlyingPlane_surjective L
  rw [← meetProjectiveHom_underlyingPlane]
  change filterUnderlyingPlane (filterPlaneLinearEquiv g.property.choose F) = _
  rw [filterUnderlyingPlane_filterPlaneLinearEquiv]
  exact congrArg (fun e : Equiv.Perm QuaternionTwoPlane => e (filterUnderlyingPlane F))
    g.property.choose_spec

theorem naturalMeetProjectiveSection_underlyingPlane (g : QuaternionPlaneProjectiveGroup)
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterUnderlyingPlane ((naturalMeetProjectiveSection g).val F) = g.val (filterUnderlyingPlane F) := by
  rw [meetProjectiveHom_underlyingPlane, meetProjectiveHom_naturalMeetProjectiveSection]

theorem nativeOrientedPlaneEquiv_filterNativeSphereEquiv
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    nativeOrientedPlaneEquiv (filterNativeSphereEquiv F) = filterQuaternionPlaneEquiv F := by
  simp only [nativeOrientedPlaneEquiv, filterNativeSphereEquiv, filterQuaternionPlaneEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]

@[simp] theorem nativeSphereFilterEquiv_filterPlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) :
    nativeSphereFilterEquiv (filterPlaneLinearEquiv U) = nativePlaneLinearEquiv U := by
  apply Equiv.ext
  intro p
  obtain ⟨F, rfl⟩ := filterNativeSphereEquiv.surjective p
  apply nativeOrientedPlaneEquiv.injective
  rw [nativeSphereFilterEquiv_filterNativeSphereEquiv,
    nativeOrientedPlaneEquiv_filterNativeSphereEquiv,
    filterQuaternionPlaneEquiv_filterPlaneLinearEquiv,
    nativeOrientedPlaneEquiv_nativePlaneLinearEquiv,
    nativeOrientedPlaneEquiv_filterNativeSphereEquiv]

theorem contMDiff_nativeSphereFilterEquiv_naturalMeetProjectiveSection
    (g : QuaternionPlaneProjectiveGroup) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
        (nativeSphereFilterEquiv (naturalMeetProjectiveSection g).val) ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω
        (nativeSphereFilterEquiv (naturalMeetProjectiveSection g).val.symm) := by
  change ContMDiff _ _ ω (nativeSphereFilterEquiv (filterPlaneLinearEquiv g.property.choose)) ∧
    ContMDiff _ _ ω (nativeSphereFilterEquiv (filterPlaneLinearEquiv g.property.choose).symm)
  rw [filterPlaneLinearEquiv_symm, nativeSphereFilterEquiv_filterPlaneLinearEquiv,
    nativeSphereFilterEquiv_filterPlaneLinearEquiv]
  exact ⟨contMDiff_nativePlaneLinearEquiv _, contMDiff_nativePlaneLinearEquiv _⟩

def naturalNativePGLMeetSection : PGL(4, ℝ) →* MeetAutomorphism :=
  naturalMeetProjectiveSection.comp quaternionPGLFourEquiv.toMonoidHom

@[simp] theorem naturalNativePGLMeetSection_mk (g : GL (Fin 4) ℝ) :
    naturalNativePGLMeetSection (Matrix.ProjGenLinGroup.mk g) =
      naturalLinearMeetHom (quaternionGeneralLinearEquiv g) := by
  apply naturalLinearMeetHom_eq_of_action_eq
  exact (quaternionPGLFourEquiv (Matrix.ProjGenLinGroup.mk g)).property.choose_spec

@[simp] theorem naturalNativePGLMeetSection_inv (g : PGL(4, ℝ)) :
    naturalNativePGLMeetSection g⁻¹ = (naturalNativePGLMeetSection g)⁻¹ := map_inv _ _

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
