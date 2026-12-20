/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.RealProjectiveManifold
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.BlochAnalyticAtlas

/-!
# The same PU(2) field action as an analytic map on RP³ × S² × S²

RP³ has the independently proved ordinary affine manifold from
`RealProjectiveManifold`; S² has Mathlib's native sphere manifold. The actual
projective-unitary action becomes polynomial quaternion conjugation in each
normalized affine section. This proves analyticity locally on all four
ordinary projective patches. The actual inverse uses the same quaternion
matrix inverse, not a newly chosen section or an unrelated diffeomorphism.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization Manifold ContDiff Topology

namespace Quaternion

open Projectivization Projectivization.BlochSphere

private def imaginaryVectorLinear : AmbientSpace →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp

private def imaginaryCoordinatesLinear : ℍ →ₗ[ℝ] AmbientSpace where
  toFun q := !₂[q.imI, q.imJ, q.imK]
  map_add' q r := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp

private def blochQuaternionLinear : ℍ →ₗ[ℝ] ℍ where
  toFun := blochQuaternion
  map_add' q r := by ext <;> simp [blochQuaternion]
  map_smul' c q := by ext <;> simp [blochQuaternion]

private def quaternionStarLinear : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' c q := by simp only [star_smul, star_trivial, RingHom.id_apply]

def ambientQuaternionAction (z : ℍ × AmbientSpace) : AmbientSpace :=
  imaginaryCoordinatesLinear
    (star (blochQuaternion z.1) * imaginaryVectorLinear z.2 * blochQuaternion z.1)

theorem contDiff_ambientQuaternionAction : ContDiff ℝ ω ambientQuaternionAction := by
  have hq := blochQuaternionLinear.toContinuousLinearMap.contDiff.comp
    (contDiff_fst : ContDiff ℝ ω (fun z : ℍ × AmbientSpace => z.1))
  have hs := quaternionStarLinear.toContinuousLinearMap.contDiff.comp hq
  have hv := imaginaryVectorLinear.toContinuousLinearMap.contDiff.comp
    (contDiff_snd : ContDiff ℝ ω (fun z : ℍ × AmbientSpace => z.2))
  exact imaginaryCoordinatesLinear.toContinuousLinearMap.contDiff.comp ((hs.mul hv).mul hq)

def nativeRayEquiv : (ℙ ℂ ComplexPlane2) ≃ NativeSphere :=
  blochEquiv.trans nativeSphereEquiv

@[simp] theorem nativeRayEquiv_val (p : ℙ ℂ ComplexPlane2) :
    (nativeRayEquiv p).val = (bloch p).toEuclidean := rfl

def nativeProjectiveAction (g : ProjectiveUnitaryGroup ComplexPlane2) :
    NativeSphere ≃ NativeSphere :=
  (nativeRayEquiv.symm.trans (projectiveUnitaryAction ComplexPlane2 g)).trans nativeRayEquiv

@[simp] theorem nativeProjectiveAction_nativeRayEquiv
    (g : ProjectiveUnitaryGroup ComplexPlane2) (p : ℙ ℂ ComplexPlane2) :
    nativeProjectiveAction g (nativeRayEquiv p) =
      nativeRayEquiv (projectiveUnitaryAction ComplexPlane2 g p) := by
  simp only [nativeProjectiveAction, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem nativeProjectiveAction_symm_apply
    (g : ProjectiveUnitaryGroup ComplexPlane2) (p : NativeSphere) :
    (nativeProjectiveAction g).symm p = nativeProjectiveAction g⁻¹ p := by
  obtain ⟨q, rfl⟩ := nativeRayEquiv.surjective p
  simp only [nativeProjectiveAction, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, projectiveUnitaryAction_inv_apply]

/-- Polynomial coordinates of the specified actual matrix action. -/
theorem nativeProjectiveAction_projectiveUnitaryTwo_val (q : UnitSphere) (p : NativeSphere) :
    (nativeProjectiveAction (projectiveUnitaryTwo q) p).val = ambientQuaternionAction (q.val, p.val) := by
  obtain ⟨r, rfl⟩ := nativeRayEquiv.surjective p
  rw [nativeProjectiveAction_nativeRayEquiv, nativeRayEquiv_val]
  change (bloch (ofLinearIsometryEquiv (unitaryTwoOfNormOne q.val (norm_unitSphere q)) r)).toEuclidean = _
  rw [bloch_unitaryTwoOfNormOne]
  rfl

def unitSphereStar (q : UnitSphere) : UnitSphere :=
  ⟨star q.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_star, norm_unitSphere])⟩

theorem projectiveUnitaryTwo_unitSphereStar (q : UnitSphere) :
    projectiveUnitaryTwo (unitSphereStar q) = (projectiveUnitaryTwo q)⁻¹ := by
  change unitaryClass ComplexPlane2 (unitaryTwo (unitSphereStar q)) =
    (unitaryClass ComplexPlane2 (unitaryTwo q))⁻¹
  rw [← map_inv]
  apply congrArg (unitaryClass ComplexPlane2)
  apply LinearIsometryEquiv.ext
  intro v
  exact (unitaryTwoOfNormOne_symm_apply q.val (norm_unitSphere q) v).symm

theorem contMDiff_nativeProjectiveAction_family
    (f : RealProjectiveModel → UnitSphere)
    (hf : ContDiff ℝ ω (fun x => (f x).val)) :
    ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) (𝓡 2) ω
      (fun z : RealProjectiveModel × NativeSphere =>
        nativeProjectiveAction (projectiveUnitaryTwo (f z.1)) z.2) := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hin : ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2))
      𝓘(ℝ, ℍ × AmbientSpace) ω
      (fun z : RealProjectiveModel × NativeSphere => ((f z.1).val, z.2.val)) :=
    (hf.contMDiff.comp contMDiff_fst).prodMk_space
      ((contMDiff_coe_sphere (E := AmbientSpace) (n := 2) (m := ω)).comp contMDiff_snd)
  have h := contDiff_ambientQuaternionAction.contMDiff.comp hin
  have hval : ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) 𝓘(ℝ, AmbientSpace) ω
      (fun z : RealProjectiveModel × NativeSphere =>
        (nativeProjectiveAction (projectiveUnitaryTwo (f z.1)) z.2).val) := by
    simpa only [Function.comp_def, nativeProjectiveAction_projectiveUnitaryTwo_val] using h
  exact hval.codRestrict_sphere (n := 2) (fun z =>
    (nativeProjectiveAction (projectiveUnitaryTwo (f z.1)) z.2).property)

theorem contMDiff_nativeProjectiveAction_inverse_family
    (f : RealProjectiveModel → UnitSphere)
    (hf : ContDiff ℝ ω (fun x => (f x).val)) :
    ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) (𝓡 2) ω
      (fun z : RealProjectiveModel × NativeSphere =>
        (nativeProjectiveAction (projectiveUnitaryTwo (f z.1))).symm z.2) := by
  have h := contMDiff_nativeProjectiveAction_family (fun x => unitSphereStar (f x))
    (quaternionStarLinear.toContinuousLinearMap.contDiff.comp hf)
  simpa only [projectiveUnitaryTwo_unitSphereStar, nativeProjectiveAction_symm_apply] using h

def realProjectiveAction (p : ℙ ℝ ℍ) : NativeSphere ≃ NativeSphere :=
  nativeProjectiveAction (projectiveUnitaryRealProjectiveHomeomorph.symm p)

@[simp] theorem realProjectiveAction_affineRay (i : Fin 4) (x : RealProjectiveModel) :
    realProjectiveAction (realProjectiveAffineRay i x) =
      nativeProjectiveAction (projectiveUnitaryTwo (affineUnitQuaternion i x)) := rfl

/-- Analyticity is checked using a genuine ordinary projective chart near
every specified point; no global continuous unitary section is used. -/
theorem contMDiff_realProjectiveAction :
    ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) (𝓡 2) ω
      (fun z : (ℙ ℝ ℍ) × NativeSphere => realProjectiveAction z.1 z.2) := by
  intro z
  obtain ⟨i, hi⟩ := exists_mem_realProjectiveAffineChart_source z.1
  have hc : ContMDiffAt (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) 𝓘(ℝ, RealProjectiveModel) ω
      (fun y : (ℙ ℝ ℍ) × NativeSphere => realProjectiveAffineCoordinate i y.1) z :=
    (contMDiffAt_realProjectiveAffineCoordinate i z.1 hi).comp z contMDiffAt_fst
  have h := (contMDiff_nativeProjectiveAction_family (affineUnitQuaternion i)
    (contDiff_affineUnitQuaternion_val i)).contMDiffAt.comp z (hc.prodMk contMDiffAt_snd)
  apply h.congr_of_eventuallyEq
  have hnear : ∀ᶠ y : (ℙ ℝ ℍ) × NativeSphere in 𝓝 z,
      y.1 ∈ realProjectiveAffineSource i :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_realProjectiveAffineSource i).mem_nhds hi)
  filter_upwards [hnear] with y hy
  change realProjectiveAction y.1 y.2 =
    nativeProjectiveAction
      (projectiveUnitaryTwo (affineUnitQuaternion i (realProjectiveAffineCoordinate i y.1))) y.2
  rw [← realProjectiveAction_affineRay, realProjectiveAffineRay_coordinate i y.1 hy]

theorem contMDiff_realProjectiveAction_symm :
    ContMDiff (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) (𝓡 2) ω
      (fun z : (ℙ ℝ ℍ) × NativeSphere => (realProjectiveAction z.1).symm z.2) := by
  intro z
  obtain ⟨i, hi⟩ := exists_mem_realProjectiveAffineChart_source z.1
  have hc : ContMDiffAt (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) 𝓘(ℝ, RealProjectiveModel) ω
      (fun y : (ℙ ℝ ℍ) × NativeSphere => realProjectiveAffineCoordinate i y.1) z :=
    (contMDiffAt_realProjectiveAffineCoordinate i z.1 hi).comp z contMDiffAt_fst
  have h := (contMDiff_nativeProjectiveAction_inverse_family (affineUnitQuaternion i)
    (contDiff_affineUnitQuaternion_val i)).contMDiffAt.comp z (hc.prodMk contMDiffAt_snd)
  apply h.congr_of_eventuallyEq
  have hnear : ∀ᶠ y : (ℙ ℝ ℍ) × NativeSphere in 𝓝 z,
      y.1 ∈ realProjectiveAffineSource i :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_realProjectiveAffineSource i).mem_nhds hi)
  filter_upwards [hnear] with y hy
  change (realProjectiveAction y.1).symm y.2 =
    (nativeProjectiveAction
      (projectiveUnitaryTwo (affineUnitQuaternion i (realProjectiveAffineCoordinate i y.1)))).symm y.2
  rw [← realProjectiveAction_affineRay, realProjectiveAffineRay_coordinate i y.1 hy]

abbrev RealProjectiveSpherePair := (ℙ ℝ ℍ) × NativeSphere × NativeSphere

def realProjectiveFieldEquiv : RealProjectiveSpherePair ≃ RealProjectiveSpherePair where
  toFun z := (z.1, z.2.1, realProjectiveAction z.1 z.2.2)
  invFun z := (z.1, z.2.1, (realProjectiveAction z.1).symm z.2.2)
  left_inv z := by simp only [Equiv.symm_apply_apply]
  right_inv z := by simp only [Equiv.apply_symm_apply]

/-- The same projective-unitary field map is an actual analytic
diffeomorphism on the ordinary RP³ and native S² product manifolds. -/
def realProjectiveFieldDiffeomorph :
    RealProjectiveSpherePair ≃ₘ^ω⟮𝓘(ℝ, RealProjectiveModel).prod ((𝓡 2).prod (𝓡 2)),
      𝓘(ℝ, RealProjectiveModel).prod ((𝓡 2).prod (𝓡 2))⟯ RealProjectiveSpherePair where
  toEquiv := realProjectiveFieldEquiv
  contMDiff_toFun := by
    have hp : ContMDiff (𝓘(ℝ, RealProjectiveModel).prod ((𝓡 2).prod (𝓡 2)))
        (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) ω
        (fun z : RealProjectiveSpherePair => (z.1, z.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have h := contMDiff_realProjectiveAction.comp hp
    exact contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk h)
  contMDiff_invFun := by
    have hp : ContMDiff (𝓘(ℝ, RealProjectiveModel).prod ((𝓡 2).prod (𝓡 2)))
        (𝓘(ℝ, RealProjectiveModel).prod (𝓡 2)) ω
        (fun z : RealProjectiveSpherePair => (z.1, z.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have h := contMDiff_realProjectiveAction_symm.comp hp
    exact contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk h)

@[simp] theorem realProjectiveFieldDiffeomorph_apply (z : RealProjectiveSpherePair) :
    realProjectiveFieldDiffeomorph z = (z.1, z.2.1, realProjectiveAction z.1 z.2.2) := rfl

@[simp] theorem realProjectiveFieldDiffeomorph_symm_apply (z : RealProjectiveSpherePair) :
    realProjectiveFieldDiffeomorph.symm z =
      (z.1, z.2.1, (realProjectiveAction z.1).symm z.2.2) := rfl

end Quaternion
