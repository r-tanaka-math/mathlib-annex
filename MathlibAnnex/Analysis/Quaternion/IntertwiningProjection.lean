/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.OrientedPlane
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostManifold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Literal orthogonal projections and finite analytic oriented-frame patches

The projection onto `{q | x*q=q*y}` is `(q-x*q*y)/2`. Its range, fixed points,
self-adjointness and orthogonal remainder are proved in the actual quaternion
inner-product space. Projecting the four fixed real quaternion basis vectors
gives a finite nonzero open cover. Normalization on each patch gives the
actual frame `(u,x*u)`, with the previously proved orientation and inverse
coordinate formulas. Both vector-valued frame functions are analytic in the
native S² × S² manifold on their actual patches.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Quaternion Manifold ContDiff

namespace Quaternion

open Projectivization Projectivization.BlochSphere

def intertwiningProjection (x y : ImaginaryUnit) : ℍ →ₗ[ℝ] ℍ where
  toFun q := (1 / 2 : ℝ) • (q - (x : ℍ) * q * y)
  map_add' q r := by simp only [mul_add, add_mul, smul_add]; module
  map_smul' c q := by
    simp only [Algebra.mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, RingHom.id_apply]
    congr 1
    ring

@[simp] theorem intertwiningProjection_apply (x y : ImaginaryUnit) (q : ℍ) :
    intertwiningProjection x y q = (1 / 2 : ℝ) • (q - (x : ℍ) * q * y) := rfl

theorem intertwiningProjection_mem (x y : ImaginaryUnit) (q : ℍ) :
    intertwiningProjection x y q ∈ intertwiningPlane x y := by
  change (x : ℍ) * ((1 / 2 : ℝ) • (q - (x : ℍ) * q * y)) =
    ((1 / 2 : ℝ) • (q - (x : ℍ) * q * y)) * y
  rw [Algebra.mul_smul_comm, smul_mul_assoc]
  congr 1
  have hx : (x : ℍ) * ((x : ℍ) * q * y) = -(q * y) := by
    calc
      (x : ℍ) * ((x : ℍ) * q * y) = ((x : ℍ) * x) * (q * y) := by simp only [mul_assoc]
      _ = -(q * y) := by rw [x.mul_self, neg_one_mul]
  have hy : ((x : ℍ) * q * y) * y = -((x : ℍ) * q) := by
    calc
      ((x : ℍ) * q * y) * y = ((x : ℍ) * q) * ((y : ℍ) * y) := by simp only [mul_assoc]
      _ = -((x : ℍ) * q) := by rw [y.mul_self, mul_neg_one]
  rw [mul_sub, sub_mul, hx, hy]
  abel

theorem intertwiningProjection_eq_self (x y : ImaginaryUnit) {q : ℍ}
    (hq : q ∈ intertwiningPlane x y) : intertwiningProjection x y q = q := by
  have hxy : (x : ℍ) * q * y = -q := by
    rw [show (x : ℍ) * q = q * y from hq, mul_assoc, y.mul_self, mul_neg_one]
  rw [intertwiningProjection_apply, hxy]
  module

theorem intertwiningProjection_eq_self_iff (x y : ImaginaryUnit) (q : ℍ) :
    intertwiningProjection x y q = q ↔ q ∈ intertwiningPlane x y := by
  constructor
  · intro h
    exact h ▸ intertwiningProjection_mem x y q
  · exact intertwiningProjection_eq_self x y

@[simp] theorem intertwiningProjection_idempotent (x y : ImaginaryUnit) (q : ℍ) :
    intertwiningProjection x y (intertwiningProjection x y q) = intertwiningProjection x y q :=
  intertwiningProjection_eq_self x y (intertwiningProjection_mem x y q)

theorem range_intertwiningProjection (x y : ImaginaryUnit) :
    LinearMap.range (intertwiningProjection x y) = intertwiningPlane x y := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    exact intertwiningProjection_mem x y r
  · intro hq
    exact ⟨q, intertwiningProjection_eq_self x y hq⟩

theorem inner_intertwiningProjection (x y : ImaginaryUnit) (q r : ℍ) :
    inner ℝ (intertwiningProjection x y q) r = inner ℝ q (intertwiningProjection x y r) := by
  simp [intertwiningProjection_apply, Quaternion.inner_def, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    x.re_eq_zero, y.re_eq_zero] <;> ring

theorem inner_sub_intertwiningProjection_eq_zero (x y : ImaginaryUnit) (q : ℍ)
    {r : ℍ} (hr : r ∈ intertwiningPlane x y) :
    inner ℝ (q - intertwiningProjection x y q) r = 0 := by
  rw [inner_sub_left, inner_intertwiningProjection, intertwiningProjection_eq_self x y hr,
    sub_self]

def quaternionRealBasis : Module.Basis (Fin 4) ℝ ℍ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv

theorem exists_intertwiningProjection_basis_ne_zero (x y : ImaginaryUnit) :
    ∃ i : Fin 4, intertwiningProjection x y (quaternionRealBasis i) ≠ 0 := by
  by_contra h
  push_neg at h
  have hz : intertwiningProjection x y = 0 := by
    apply quaternionRealBasis.ext
    intro i
    exact h i
  obtain ⟨q, hqm, hqn⟩ := exists_norm_one_mem_intertwiningPlane x y
  have hq : q = 0 := by
    calc
      q = intertwiningProjection x y q := (intertwiningProjection_eq_self x y hqm).symm
      _ = 0 := by rw [hz, LinearMap.zero_apply]
  simpa only [hq, norm_zero, zero_ne_one] using hqn

def nativeImaginaryUnit (p : NativeSphere) : ImaginaryUnit :=
  ImaginaryUnit.ofBlochSphere (nativeSphereEquiv.symm p)

def imaginaryQuaternionLinear : AmbientSpace →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem nativeImaginaryUnit_val (p : NativeSphere) :
    (nativeImaginaryUnit p : ℍ) = imaginaryQuaternionLinear p.val := by
  have h := toEuclidean_nativeSphereEquiv_symm p
  apply Quaternion.ext
  · rfl
  · have he := congrArg (fun v : AmbientSpace => v 0) h
    exact he
  · have he := congrArg (fun v : AmbientSpace => v 1) h
    exact he
  · have he := congrArg (fun v : AmbientSpace => v 2) h
    exact he

theorem contMDiff_nativeImaginaryUnit_val :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℍ) ω (fun p : NativeSphere => (nativeImaginaryUnit p : ℍ)) := by
  letI : Fact (Module.finrank ℝ AmbientSpace = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := imaginaryQuaternionLinear.toContinuousLinearMap.contDiff.contMDiff.comp
    (contMDiff_coe_sphere (E := AmbientSpace) (n := 2) (m := ω))
  simpa only [Function.comp_def, nativeImaginaryUnit_val] using! h

def nativeOrientedPlaneEquiv : NativeSpherePair ≃ OrientedTwoPlane :=
  nativePairEquiv.symm.trans OrientedTwoPlane.blochPairEquiv

theorem nativeOrientedPlaneEquiv_apply (p : NativeSpherePair) :
    nativeOrientedPlaneEquiv p =
      OrientedTwoPlane.ofImaginaryPair (nativeImaginaryUnit p.1, nativeImaginaryUnit p.2) := rfl

def nativeIntertwiningProjection (p : NativeSpherePair) (q : ℍ) : ℍ :=
  intertwiningProjection (nativeImaginaryUnit p.1) (nativeImaginaryUnit p.2) q

theorem contMDiff_nativeIntertwiningProjection (q : ℍ) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℍ) ω
      (fun p : NativeSpherePair => nativeIntertwiningProjection p q) := by
  have hpoly : ContDiff ℝ ω (fun z : ℍ × ℍ =>
      (1 / 2 : ℝ) • (q - z.1 * q * z.2)) :=
    ((contDiff_const (c := q)).sub ((contDiff_fst.mul (contDiff_const (c := q))).mul contDiff_snd)).const_smul (1 / 2 : ℝ)
  have hcoords : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℍ × ℍ) ω
      (fun p : NativeSpherePair => ((nativeImaginaryUnit p.1 : ℍ), (nativeImaginaryUnit p.2 : ℍ))) :=
    (contMDiff_nativeImaginaryUnit_val.comp contMDiff_fst).prodMk_space
      (contMDiff_nativeImaginaryUnit_val.comp contMDiff_snd)
  have hc := hpoly.contMDiff.comp hcoords
  exact hc

def nativePlaneFrameSource (i : Fin 4) : Set NativeSpherePair :=
  {p | nativeIntertwiningProjection p (quaternionRealBasis i) ≠ 0}

theorem isOpen_nativePlaneFrameSource (i : Fin 4) : IsOpen (nativePlaneFrameSource i) :=
  (isClosed_singleton.preimage
    (contMDiff_nativeIntertwiningProjection (quaternionRealBasis i)).continuous).isOpen_compl

theorem exists_mem_nativePlaneFrameSource (p : NativeSpherePair) :
    ∃ i : Fin 4, p ∈ nativePlaneFrameSource i :=
  exists_intertwiningProjection_basis_ne_zero (nativeImaginaryUnit p.1) (nativeImaginaryUnit p.2)

def nativePlaneFirstVector (i : Fin 4) (p : NativeSpherePair) : ℍ :=
  ‖nativeIntertwiningProjection p (quaternionRealBasis i)‖⁻¹ •
    nativeIntertwiningProjection p (quaternionRealBasis i)

def nativePlaneSecondVector (i : Fin 4) (p : NativeSpherePair) : ℍ :=
  (nativeImaginaryUnit p.1 : ℍ) * nativePlaneFirstVector i p

theorem norm_nativePlaneFirstVector (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) : ‖nativePlaneFirstVector i p‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) hp

theorem nativePlaneFirstVector_mem (i : Fin 4) (p : NativeSpherePair) :
    nativePlaneFirstVector i p ∈ intertwiningPlane (nativeImaginaryUnit p.1) (nativeImaginaryUnit p.2) :=
  Submodule.smul_mem _ _ (intertwiningProjection_mem _ _ _)

def nativePlaneFrame (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) : OrthonormalTwoFrame :=
  ⟨![nativePlaneFirstVector i p, nativePlaneSecondVector i p], by
    convert (orthonormal_intertwiningPlaneFrame (nativeImaginaryUnit p.1)
      (nativeImaginaryUnit p.2) (nativePlaneFirstVector i p)
      (nativePlaneFirstVector_mem i p) (norm_nativePlaneFirstVector i p hp)).comp_linearIsometry
        (intertwiningPlane (nativeImaginaryUnit p.1) (nativeImaginaryUnit p.2)).subtypeₗᵢ using 1
    funext j
    fin_cases j <;> rfl⟩

@[simp] theorem nativePlaneFrame_val_zero (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) : (nativePlaneFrame i p hp).val 0 = nativePlaneFirstVector i p := rfl

@[simp] theorem nativePlaneFrame_val_one (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) : (nativePlaneFrame i p hp).val 1 = nativePlaneSecondVector i p := rfl

theorem nativePlaneFrame_coordinates (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) :
    (nativePlaneFrame i p hp).coordinates = (nativeImaginaryUnit p.1, nativeImaginaryUnit p.2) := by
  apply Prod.ext
  · exact frameLeft_intertwiningPlaneFrame _ _ _ (nativePlaneFirstVector_mem i p)
      (norm_nativePlaneFirstVector i p hp)
  · exact frameRight_intertwiningPlaneFrame _ _ _ (nativePlaneFirstVector_mem i p)
      (norm_nativePlaneFirstVector i p hp)

theorem nativePlaneFrame_mk (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) :
    OrientedTwoPlane.mk (nativePlaneFrame i p hp) = nativeOrientedPlaneEquiv p := by
  apply OrientedTwoPlane.imaginaryPairEquiv.symm.injective
  change (nativePlaneFrame i p hp).coordinates = (nativeOrientedPlaneEquiv p).coordinates
  rw [nativePlaneFrame_coordinates, nativeOrientedPlaneEquiv_apply,
    OrientedTwoPlane.coordinates_ofImaginaryPair]

theorem contMDiffAt_nativePlaneFirstVector (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℍ) ω (nativePlaneFirstVector i) p := by
  have hnorm : ContDiffAt ℝ ω (fun q : ℍ => ‖q‖⁻¹ • q)
      (nativeIntertwiningProjection p (quaternionRealBasis i)) :=
    ((contDiffAt_norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_id
  exact hnorm.comp_contMDiffAt (f := fun p => nativeIntertwiningProjection p (quaternionRealBasis i)) (x := p)
    ((contMDiff_nativeIntertwiningProjection (quaternionRealBasis i)).contMDiffAt)

theorem contMDiffAt_nativePlaneSecondVector (i : Fin 4) (p : NativeSpherePair)
    (hp : p ∈ nativePlaneFrameSource i) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℍ) ω (nativePlaneSecondVector i) p := by
  have hmul : ContDiff ℝ ω (fun z : ℍ × ℍ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact hmul.contDiffAt.comp_contMDiffAt
    (((contMDiff_nativeImaginaryUnit_val.comp contMDiff_fst).contMDiffAt).prodMk_space
      (contMDiffAt_nativePlaneFirstVector i p hp))

end Quaternion
