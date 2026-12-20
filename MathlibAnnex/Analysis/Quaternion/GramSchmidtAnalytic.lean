/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.OrientedPlaneTopology
import Mathlib.Topology.Algebra.Module.Star

/-!
# Analytic local Gram--Schmidt coordinates for actual quaternion planes

For a specified real linear equivalence, the two transformed local frame
vectors remain independent. Both Gram--Schmidt denominators are proved
nonzero from that fact. The actual quaternion frame-coordinate expression
is therefore analytic on every one of the four projection patches.
This file supplies analytic formulas; descent to the natural oriented-plane
action is a separate algebraic theorem and is not an input field here.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff

namespace Quaternion

open Projectivization.BlochSphere

def gramSchmidtFirstVector (q : ℍ) : ℍ := ‖q‖⁻¹ • q

def gramSchmidtRemainder (q r : ℍ) : ℍ :=
  r - (inner ℝ (gramSchmidtFirstVector q) r) • gramSchmidtFirstVector q

def gramSchmidtSecondVector (q r : ℍ) : ℍ :=
  ‖gramSchmidtRemainder q r‖⁻¹ • gramSchmidtRemainder q r

def gramSchmidtCoordinateVector (z : ℍ × ℍ) : AmbientSpace × AmbientSpace :=
  (imaginaryCoordinateProjection (gramSchmidtSecondVector z.1 z.2 * star (gramSchmidtFirstVector z.1)),
   imaginaryCoordinateProjection (star (gramSchmidtFirstVector z.1) * gramSchmidtSecondVector z.1 z.2))

theorem contDiffAt_gramSchmidtFirstVector (q : ℍ) (hq : q ≠ 0) :
    ContDiffAt ℝ ω gramSchmidtFirstVector q :=
  ((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_id

theorem contDiffAt_gramSchmidtRemainder (q r : ℍ) (hq : q ≠ 0) :
    ContDiffAt ℝ ω (fun z : ℍ × ℍ => gramSchmidtRemainder z.1 z.2) (q, r) := by
  have h0 := (contDiffAt_gramSchmidtFirstVector q hq).comp (q, r) contDiffAt_fst
  exact contDiffAt_snd.sub ((h0.inner ℝ contDiffAt_snd).smul h0)

theorem contDiffAt_gramSchmidtSecondVector (q r : ℍ) (hq : q ≠ 0)
    (hr : gramSchmidtRemainder q r ≠ 0) :
    ContDiffAt ℝ ω (fun z : ℍ × ℍ => gramSchmidtSecondVector z.1 z.2) (q, r) :=
  (contDiffAt_gramSchmidtFirstVector (gramSchmidtRemainder q r) hr).comp
    (f := fun z : ℍ × ℍ => gramSchmidtRemainder z.1 z.2) (g := gramSchmidtFirstVector) (q, r)
    (contDiffAt_gramSchmidtRemainder q r hq)

theorem contDiffAt_gramSchmidtCoordinateVector (q r : ℍ) (hq : q ≠ 0)
    (hr : gramSchmidtRemainder q r ≠ 0) :
    ContDiffAt ℝ ω gramSchmidtCoordinateVector (q, r) := by
  have h0 := (contDiffAt_gramSchmidtFirstVector q hq).comp (q, r) contDiffAt_fst
  have h1 := contDiffAt_gramSchmidtSecondVector q r hq hr
  letI : StarModule ℝ ℍ := ⟨Quaternion.star_smul⟩
  have hs := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contDiffAt.comp (q, r) h0
  have hL := imaginaryCoordinateProjection.toContinuousLinearMap.contDiff.contDiffAt.comp (q, r)
    (h1.mul hs)
  have hR := imaginaryCoordinateProjection.toContinuousLinearMap.contDiff.contDiffAt.comp (q, r)
    (hs.mul h1)
  exact hL.prodMk hR

theorem gramSchmidtRemainder_linearEquiv_frame_ne_zero (U : ℍ ≃ₗ[ℝ] ℍ)
    (e : OrthonormalTwoFrame) :
    gramSchmidtRemainder (U (e.val 0)) (U (e.val 1)) ≠ 0 := by
  intro hz
  have hu : U (e.val 0) ≠ 0 := by
    simpa only [map_zero] using U.injective.ne (e.property.ne_zero 0)
  let c : ℝ := inner ℝ (gramSchmidtFirstVector (U (e.val 0))) (U (e.val 1)) *
    ‖U (e.val 0)‖⁻¹
  have he : e.val 1 = c • e.val 0 := by
    apply U.injective
    rw [map_smul]
    have h := sub_eq_zero.mp hz
    simpa only [gramSchmidtRemainder, gramSchmidtFirstVector, smul_smul, c] using h
  have hi := e.property.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq,
    e.property.norm_eq_one 0, one_pow, mul_one] at hi
  exact e.property.ne_zero 1 (by rw [he, hi, zero_smul])

def nativePlaneImageCoordinateVector (U : ℍ ≃ₗ[ℝ] ℍ) (i : Fin 4)
    (p : NativeSpherePair) : AmbientSpace × AmbientSpace :=
  gramSchmidtCoordinateVector (U (nativePlaneFirstVector i p), U (nativePlaneSecondVector i p))

/-- Every specified real linear equivalence has analytic local image
coordinates on the same finite projection patches, without a global frame. -/
theorem contMDiffAt_nativePlaneImageCoordinateVector (U : ℍ ≃ₗ[ℝ] ℍ)
    (i : Fin 4) (p : NativeSpherePair) (hp : p ∈ nativePlaneFrameSource i) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace × AmbientSpace) ω
      (nativePlaneImageCoordinateVector U i) p := by
  have hu : U (nativePlaneFirstVector i p) ≠ 0 := by
    have h0 : nativePlaneFirstVector i p ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_nativePlaneFirstVector i p hp]
      exact one_ne_zero
    simpa only [map_zero] using U.injective.ne h0
  have hr := gramSchmidtRemainder_linearEquiv_frame_ne_zero U (nativePlaneFrame i p hp)
  have hc := contDiffAt_gramSchmidtCoordinateVector
    (U (nativePlaneFirstVector i p)) (U (nativePlaneSecondVector i p)) hu hr
  have h0 := U.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contMDiffAt
    (contMDiffAt_nativePlaneFirstVector i p hp)
  have h1 := U.toContinuousLinearEquiv.contDiff.contDiffAt.comp_contMDiffAt
    (contMDiffAt_nativePlaneSecondVector i p hp)
  exact hc.comp_contMDiffAt (x := p)
    (f := fun p => (U (nativePlaneFirstVector i p), U (nativePlaneSecondVector i p)))
    (h0.prodMk_space h1)

end Quaternion
