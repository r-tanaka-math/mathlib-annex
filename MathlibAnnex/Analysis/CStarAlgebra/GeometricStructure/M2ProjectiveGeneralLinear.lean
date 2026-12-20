/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2MeetAutomorphismGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# The native PGL₄(ℝ) factor of the actual M₂ meet automorphism group

The standard quaternion basis identifies GL₄(ℝ) with the actual invertible
real maps of ℍ. The center consists exactly of scalar matrices. Their actual
action is proved scalar, and the previously proved plane-action kernel gives
the quotient identification. Thus the final group factor is Mathlib's native
projective general linear group, not an abstractly named replacement.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion MatrixGroups

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

def quaternionCoordinateBasis : Module.Basis (Fin 4) ℝ ℍ :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

def quaternionGeneralLinearEquiv : GL (Fin 4) ℝ ≃* (ℍ ≃ₗ[ℝ] ℍ) :=
  (Matrix.GeneralLinearGroup.toLin' quaternionCoordinateBasis).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℍ)

open scoped Matrix in
theorem quaternionGeneralLinearEquiv_scalar (c : ℝˣ) (x : ℍ) :
    quaternionGeneralLinearEquiv (Matrix.GeneralLinearGroup.scalar (Fin 4) c) x = (c : ℝ) • x := by
  change (Matrix.GeneralLinearGroup.toLin' quaternionCoordinateBasis
    (Matrix.GeneralLinearGroup.scalar (Fin 4) c)).toLinearEquiv x = _
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  have hm : (Matrix.GeneralLinearGroup.scalar (Fin 4) c : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ
      (quaternionCoordinateBasis.repr x) = (c : ℝ) •
        (quaternionCoordinateBasis.repr x : Fin 4 → ℝ) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hm, map_smul, Fintype.linearCombination_apply, quaternionCoordinateBasis.sum_repr]

/-- The center maps to exactly the actual plane-action kernel. -/
theorem quaternionGeneralLinearEquiv_map_center :
    (Subgroup.center (GL (Fin 4) ℝ)).map quaternionGeneralLinearEquiv.toMonoidHom =
      quaternionPlaneLinearActionHom.ker := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  ext U
  rw [mem_quaternionPlaneLinearActionHom_ker_iff]
  constructor
  · rintro ⟨g, ⟨c, rfl⟩, rfl⟩
    exact ⟨c.val, c.ne_zero, quaternionGeneralLinearEquiv_scalar c⟩
  · rintro ⟨c, hc, hU⟩
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 4) (Units.mk0 c hc),
      ⟨Units.mk0 c hc, rfl⟩, ?_⟩
    apply LinearEquiv.ext
    intro x
    exact (quaternionGeneralLinearEquiv_scalar (Units.mk0 c hc) x).trans (hU x).symm

/-- Native PGL₄(ℝ), with its actual quotient group law, is the faithful plane
permutation group used in the same-automorphism classification. -/
def quaternionPGLFourEquiv : PGL(4, ℝ) ≃* QuaternionPlaneProjectiveGroup :=
  (QuotientGroup.congr (Subgroup.center (GL (Fin 4) ℝ)) quaternionPlaneLinearActionHom.ker
    quaternionGeneralLinearEquiv quaternionGeneralLinearEquiv_map_center).trans
      quaternionPlaneScalarQuotientEquiv

@[simp] theorem quaternionPGLFourEquiv_mk (g : GL (Fin 4) ℝ) :
    (quaternionPGLFourEquiv (Matrix.ProjGenLinGroup.mk g)).val =
      quaternionPlaneLinearAction (quaternionGeneralLinearEquiv g) := rfl

def nativePGLPlaneSignAction : PGL(4, ℝ) →* MulAut (QuaternionTwoPlane → ℤˣ) :=
  quaternionPlaneSignAction.comp quaternionPGLFourEquiv.toMonoidHom

@[simp] theorem nativePGLPlaneSignAction_apply (g : PGL(4, ℝ))
    (ε : QuaternionTwoPlane → ℤˣ) (L : QuaternionTwoPlane) :
    nativePGLPlaneSignAction g ε L = ε ((quaternionPGLFourEquiv g).val.symm L) := rfl

/-- The native statement of the full abstract group isomorphism in §13.3.
All actual maximal-filter automorphisms occur and all sign functions occur.
Its algebraic splitting still uses the documented classical orientation
choice; this theorem makes no analytic claim about that splitting. -/
def meetAutomorphismNativePGLSemidirectEquiv : MeetAutomorphism ≃*
    (QuaternionTwoPlane → ℤˣ) ⋊[nativePGLPlaneSignAction] PGL(4, ℝ) :=
  meetAutomorphismSignSemidirectEquiv.trans
    (SemidirectProduct.congr (MulEquiv.refl _) quaternionPGLFourEquiv.symm (by
      intro g
      apply MulEquiv.ext
      intro ε
      funext L
      change ε (g.val.symm L) = ε ((quaternionPGLFourEquiv (quaternionPGLFourEquiv.symm g)).val.symm L)
      rw [quaternionPGLFourEquiv.apply_symm_apply]))

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
