/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.IntertwiningProjection

/-!
# The ordinary oriented-frame quotient topology

The oriented Grassmannian carrier has the quotient topology of its literal
orthonormal frames. Its sphere coordinates are continuous polynomial
quaternion expressions. The inverse is continuous because the four explicit
projection patches admit continuous actual frames. Thus the previously
constructed algebraic equivalence is a homeomorphism for independently
specified native topologies. The same finite frame sections are analytic in
their two quaternion vector values, as proved in `IntertwiningProjection`.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Manifold ContDiff Topology

namespace Quaternion

open Projectivization Projectivization.BlochSphere

def imaginaryCoordinateProjection : ℍ →ₗ[ℝ] AmbientSpace where
  toFun q := !₂[q.imI, q.imJ, q.imK]
  map_add' q r := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp

def nativeSphereOfImaginaryUnit (x : ImaginaryUnit) : NativeSphere :=
  nativeSphereEquiv x.toBlochSphere

@[simp] theorem nativeSphereOfImaginaryUnit_val (x : ImaginaryUnit) :
    (nativeSphereOfImaginaryUnit x).val = imaginaryCoordinateProjection x.val := rfl

@[simp] theorem nativeSphereOfImaginaryUnit_nativeImaginaryUnit (p : NativeSphere) :
    nativeSphereOfImaginaryUnit (nativeImaginaryUnit p) = p := by
  simp only [nativeSphereOfImaginaryUnit, nativeImaginaryUnit,
    ImaginaryUnit.toBlochSphere_ofBlochSphere, Equiv.apply_symm_apply]

@[simp] theorem nativeImaginaryUnit_nativeSphereOfImaginaryUnit (x : ImaginaryUnit) :
    nativeImaginaryUnit (nativeSphereOfImaginaryUnit x) = x := by
  simp only [nativeSphereOfImaginaryUnit, nativeImaginaryUnit,
    Equiv.symm_apply_apply, ImaginaryUnit.ofBlochSphere_toBlochSphere]

def imaginaryUnitNativeSphereHomeomorph : ImaginaryUnit ≃ₜ NativeSphere where
  toFun := nativeSphereOfImaginaryUnit
  invFun := nativeImaginaryUnit
  left_inv := nativeImaginaryUnit_nativeSphereOfImaginaryUnit
  right_inv := nativeSphereOfImaginaryUnit_nativeImaginaryUnit
  continuous_toFun :=
    (imaginaryCoordinateProjection.toContinuousLinearMap.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := contMDiff_nativeImaginaryUnit_val.continuous.subtype_mk _

namespace OrthonormalTwoFrame

def nativeCoordinates (e : OrthonormalTwoFrame) : NativeSpherePair :=
  (nativeSphereOfImaginaryUnit e.coordinates.1, nativeSphereOfImaginaryUnit e.coordinates.2)

@[simp] theorem nativeCoordinates_fst_val (e : OrthonormalTwoFrame) :
    (nativeCoordinates e).1.val = imaginaryCoordinateProjection (e.val 1 * star (e.val 0)) := rfl

@[simp] theorem nativeCoordinates_snd_val (e : OrthonormalTwoFrame) :
    (nativeCoordinates e).2.val = imaginaryCoordinateProjection (star (e.val 0) * e.val 1) := rfl

theorem continuous_nativeCoordinates : Continuous nativeCoordinates := by
  have h0 : Continuous (fun e : OrthonormalTwoFrame => e.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous (fun e : OrthonormalTwoFrame => e.val 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hL := imaginaryCoordinateProjection.toContinuousLinearMap.continuous.comp (h1.mul h0.star)
  have hR := imaginaryCoordinateProjection.toContinuousLinearMap.continuous.comp (h0.star.mul h1)
  exact (hL.subtype_mk _).prodMk (hR.subtype_mk _)

end OrthonormalTwoFrame

/-- The independent ordinary topology: actual orthonormal frames modulo SO(2). -/
instance instTopologicalSpaceOrientedTwoPlane : TopologicalSpace OrientedTwoPlane :=
  inferInstanceAs (TopologicalSpace (Quotient OrthonormalTwoFrame.orientedSetoid))

theorem orientedTwoPlaneMk_isQuotientMap :
    Topology.IsQuotientMap OrientedTwoPlane.mk := isQuotientMap_quot_mk

theorem nativeOrientedPlaneEquiv_symm_mk (e : OrthonormalTwoFrame) :
    nativeOrientedPlaneEquiv.symm (OrientedTwoPlane.mk e) = e.nativeCoordinates := rfl

theorem continuous_nativeOrientedPlaneEquiv_symm : Continuous nativeOrientedPlaneEquiv.symm := by
  rw [orientedTwoPlaneMk_isQuotientMap.continuous_iff]
  exact OrthonormalTwoFrame.continuous_nativeCoordinates

def nativePlaneFrameSection (i : Fin 4) : nativePlaneFrameSource i → OrthonormalTwoFrame :=
  fun p => nativePlaneFrame i p.val p.property

theorem continuous_nativePlaneFrameSection (i : Fin 4) : Continuous (nativePlaneFrameSection i) := by
  have h0 : Continuous (fun p : nativePlaneFrameSource i => nativePlaneFirstVector i p.val) :=
    continuousOn_iff_continuous_domRestrict.mp (fun p hp =>
      (contMDiffAt_nativePlaneFirstVector i p hp).continuousAt.continuousWithinAt)
  have h1 : Continuous (fun p : nativePlaneFrameSource i => nativePlaneSecondVector i p.val) :=
    continuousOn_iff_continuous_domRestrict.mp (fun p hp =>
      (contMDiffAt_nativePlaneSecondVector i p hp).continuousAt.continuousWithinAt)
  have h : Continuous (fun p : nativePlaneFrameSource i => (nativePlaneFrameSection i p).val) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact h0
    · exact h1
  exact h.subtype_mk _

theorem continuousOn_nativeOrientedPlaneEquiv (i : Fin 4) :
    ContinuousOn nativeOrientedPlaneEquiv (nativePlaneFrameSource i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := orientedTwoPlaneMk_isQuotientMap.continuous.comp (continuous_nativePlaneFrameSection i)
  convert h using 1
  funext p
  exact (nativePlaneFrame_mk i p.val p.property).symm

theorem continuous_nativeOrientedPlaneEquiv : Continuous nativeOrientedPlaneEquiv := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := exists_mem_nativePlaneFrameSource p
  exact (continuousOn_nativeOrientedPlaneEquiv i).continuousAt
    ((isOpen_nativePlaneFrameSource i).mem_nhds hi)

/-- Same algebraic map and same inverse, now with both actual native topologies. -/
def nativeOrientedPlaneHomeomorph : NativeSpherePair ≃ₜ OrientedTwoPlane where
  toEquiv := nativeOrientedPlaneEquiv
  continuous_toFun := continuous_nativeOrientedPlaneEquiv
  continuous_invFun := continuous_nativeOrientedPlaneEquiv_symm

@[simp] theorem nativeOrientedPlaneHomeomorph_apply (p : NativeSpherePair) :
    nativeOrientedPlaneHomeomorph p = nativeOrientedPlaneEquiv p := rfl

@[simp] theorem nativeOrientedPlaneHomeomorph_symm_apply (P : OrientedTwoPlane) :
    nativeOrientedPlaneHomeomorph.symm P = nativeOrientedPlaneEquiv.symm P := rfl

end Quaternion
