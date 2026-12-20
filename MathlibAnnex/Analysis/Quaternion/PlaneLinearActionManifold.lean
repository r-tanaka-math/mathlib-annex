/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.GramSchmidtAnalytic
import MathlibAnnex.Analysis.Quaternion.PlaneLinearAction

/-!
# The natural GL(4,ℝ) action is analytic on the actual sphere-pair coordinates

The algebraic oriented-frame action has already descended by the positive
Gram--Schmidt orientation calculation. Here its values on each of the four
actual projection sections are exactly the analytic vector formulas from
`GramSchmidtAnalytic`. Local equality on open patches proves a global native
`ContMDiff` map. The actual inverse is the same construction with `U.symm`.
No arbitrary choice of a global frame enters the analytic argument.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff Topology

namespace Quaternion

open Projectivization.BlochSphere

def nativePlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) : NativeSpherePair ≃ NativeSpherePair :=
  (nativeOrientedPlaneEquiv.trans (OrientedTwoPlane.mapLinear U)).trans nativeOrientedPlaneEquiv.symm

@[simp] theorem nativeOrientedPlaneEquiv_nativePlaneLinearEquiv
    (U : ℍ ≃ₗ[ℝ] ℍ) (p : NativeSpherePair) :
    nativeOrientedPlaneEquiv (nativePlaneLinearEquiv U p) =
      OrientedTwoPlane.mapLinear U (nativeOrientedPlaneEquiv p) := by
  simp only [nativePlaneLinearEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

@[simp] theorem nativePlaneLinearEquiv_symm (U : ℍ ≃ₗ[ℝ] ℍ) :
    (nativePlaneLinearEquiv U).symm = nativePlaneLinearEquiv U.symm := by
  ext p : 1
  rfl

theorem nativePlaneLinearEquiv_trans (U V : ℍ ≃ₗ[ℝ] ℍ) :
    nativePlaneLinearEquiv (U.trans V) = (nativePlaneLinearEquiv U).trans (nativePlaneLinearEquiv V) := by
  ext p : 1
  simp only [nativePlaneLinearEquiv, OrientedTwoPlane.mapLinear_trans,
    Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The chart formula is the value of the same quotient action. -/
theorem nativePlaneLinearEquiv_local_frame (U : ℍ ≃ₗ[ℝ] ℍ)
    (i : Fin 4) (p : NativeSpherePair) (hp : p ∈ nativePlaneFrameSource i) :
    nativePlaneLinearEquiv U p = (OrthonormalTwoFrame.mapLinear U (nativePlaneFrame i p hp)).nativeCoordinates := by
  change nativeOrientedPlaneEquiv.symm (OrientedTwoPlane.mapLinear U (nativeOrientedPlaneEquiv p)) = _
  rw [← nativePlaneFrame_mk i p hp, OrientedTwoPlane.mapLinear_mk,
    nativeOrientedPlaneEquiv_symm_mk]

theorem nativePairEmbedding_nativePlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ)
    (i : Fin 4) (p : NativeSpherePair) (hp : p ∈ nativePlaneFrameSource i) :
    nativePairEmbedding (nativePlaneLinearEquiv U p) = nativePlaneImageCoordinateVector U i p := by
  rw [nativePlaneLinearEquiv_local_frame U i p hp]
  rfl

theorem contMDiff_nativePlaneLinearEquiv_embedding (U : ℍ ≃ₗ[ℝ] ℍ) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace × AmbientSpace) ω
      (fun p : NativeSpherePair => nativePairEmbedding (nativePlaneLinearEquiv U p)) := by
  intro p
  obtain ⟨i, hi⟩ := exists_mem_nativePlaneFrameSource p
  apply (contMDiffAt_nativePlaneImageCoordinateVector U i p hi).congr_of_eventuallyEq
  filter_upwards [(isOpen_nativePlaneFrameSource i).mem_nhds hi] with q hq
  exact nativePairEmbedding_nativePlaneLinearEquiv U i q hq

/-- Global intrinsic analyticity on the existing native sphere product. -/
theorem contMDiff_nativePlaneLinearEquiv (U : ℍ ≃ₗ[ℝ] ℍ) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ω (nativePlaneLinearEquiv U) := by
  have h := contMDiff_nativePlaneLinearEquiv_embedding U
  have h0 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace) ω
      (fun p => (nativePlaneLinearEquiv U p).1.val) := contDiff_fst.contMDiff.comp h
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace) ω
      (fun p => (nativePlaneLinearEquiv U p).2.val) := contDiff_snd.contMDiff.comp h
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (h0.codRestrict_sphere (n := 2) (fun p => (nativePlaneLinearEquiv U p).1.property)).prodMk
    (h1.codRestrict_sphere (n := 2) (fun p => (nativePlaneLinearEquiv U p).2.property))

def nativePlaneLinearDiffeomorph (U : ℍ ≃ₗ[ℝ] ℍ) :
    NativeSpherePair ≃ₘ^ω⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ NativeSpherePair where
  toEquiv := nativePlaneLinearEquiv U
  contMDiff_toFun := contMDiff_nativePlaneLinearEquiv U
  contMDiff_invFun := by
    rw [nativePlaneLinearEquiv_symm]
    exact contMDiff_nativePlaneLinearEquiv U.symm

@[simp] theorem nativePlaneLinearDiffeomorph_apply (U : ℍ ≃ₗ[ℝ] ℍ) (p : NativeSpherePair) :
    nativePlaneLinearDiffeomorph U p = nativePlaneLinearEquiv U p := rfl

@[simp] theorem nativePlaneLinearDiffeomorph_symm_apply (U : ℍ ≃ₗ[ℝ] ℍ) (p : NativeSpherePair) :
    (nativePlaneLinearDiffeomorph U).symm p = nativePlaneLinearDiffeomorph U.symm p := rfl

end Quaternion
