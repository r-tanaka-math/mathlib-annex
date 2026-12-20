/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2RealCollineation
import MathlibAnnex.Logic.Equiv.TwoPointFibers
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The actual two-plane base and its two-point maximal-filter fibers

The base is a subtype of the actual real submodule lattice of ℍ. The product
coordinates select one of the two proved orientations in each fiber. This
selection is purely algebraic and carries no continuity assertion. The base
linear action has exactly the nonzero real scalar kernel.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization Quaternion

abbrev QuaternionTwoPlane := {L : Submodule ℝ ℍ // Module.finrank ℝ L = 2}

def filterUnderlyingPlane
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) : QuaternionTwoPlane :=
  ⟨(filterQuaternionPlaneEquiv F).toSubmodule, finrank_filterQuaternionPlane F⟩

def filterOrientationReverse :
    Equiv.Perm (NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :=
  coordinateFilterMap 2 simultaneousOrthogonal

theorem filterOrientationReverse_involutive : Function.Involutive filterOrientationReverse := by
  intro F
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  simp only [filterOrientationReverse, coordinateFilterMap_apply, simultaneousOrthogonal_involutive p]

theorem filterOrientationReverse_ne_self
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) : filterOrientationReverse F ≠ F := by
  obtain ⟨p, rfl⟩ := (coordinateEquiv 2).surjective F
  rw [filterOrientationReverse, coordinateFilterMap_apply]
  exact (coordinateEquiv 2).injective.ne (simultaneousOrthogonal_ne_self p)

@[simp] theorem filterUnderlyingPlane_reverse
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterUnderlyingPlane (filterOrientationReverse F) = filterUnderlyingPlane F := by
  apply Subtype.ext
  exact congrArg OrientedTwoPlane.toSubmodule
    (filterQuaternionPlaneEquiv_coordinateFilterMap_simultaneousOrthogonal F) |>.trans
      (OrientedTwoPlane.toSubmodule_reverse _)

theorem filterUnderlyingPlane_surjective : Function.Surjective filterUnderlyingPlane := by
  intro L
  obtain ⟨P, hP⟩ := OrientedTwoPlane.exists_toSubmodule_eq L.val L.property
  refine ⟨filterQuaternionPlaneEquiv.symm P, ?_⟩
  apply Subtype.ext
  change (filterQuaternionPlaneEquiv (filterQuaternionPlaneEquiv.symm P)).toSubmodule = L.val
  rw [filterQuaternionPlaneEquiv.apply_symm_apply, hP]

theorem filterUnderlyingPlane_eq_iff
    (F G : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    filterUnderlyingPlane F = filterUnderlyingPlane G ↔ G = F ∨ G = filterOrientationReverse F := by
  rw [Subtype.ext_iff]
  change (filterQuaternionPlaneEquiv F).toSubmodule = (filterQuaternionPlaneEquiv G).toSubmodule ↔ _
  rw [eq_comm]
  change G ∈ {V | (filterQuaternionPlaneEquiv V).toSubmodule =
    (filterQuaternionPlaneEquiv F).toSubmodule} ↔ _
  rw [filterQuaternionPlane_fiber]
  rfl

/-- Actual product coordinates, with a classical orientation choice in each
fiber. This is used only for an abstract algebraic group splitting. -/
def filterPlaneBoolEquiv :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) ≃ QuaternionTwoPlane × Bool :=
  Equiv.twoPointFiberEquiv filterUnderlyingPlane filterUnderlyingPlane_surjective
    filterOrientationReverse filterOrientationReverse_involutive filterOrientationReverse_ne_self
    filterUnderlyingPlane_reverse filterUnderlyingPlane_eq_iff

@[simp] theorem filterPlaneBoolEquiv_fst
    (F : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    (filterPlaneBoolEquiv F).1 = filterUnderlyingPlane F := rfl

@[simp] theorem filterUnderlyingPlane_filterPlaneBoolEquiv_symm (x : QuaternionTwoPlane × Bool) :
    filterUnderlyingPlane (filterPlaneBoolEquiv.symm x) = x.1 :=
  Equiv.twoPointFiberEquiv_symm_projection _ _ _ _ _ _ _ x

/-- The actual underlying-plane action of a specified invertible real map. -/
def quaternionPlaneLinearAction (U : ℍ ≃ₗ[ℝ] ℍ) : Equiv.Perm QuaternionTwoPlane where
  toFun L := ⟨L.val.map U.toLinearMap, (U.finrank_map_eq L.val).trans L.property⟩
  invFun L := ⟨L.val.map U.symm.toLinearMap, (U.symm.finrank_map_eq L.val).trans L.property⟩
  left_inv L := by
    apply Subtype.ext
    ext x
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_symm, U.symm_apply_apply]
  right_inv L := by
    apply Subtype.ext
    ext x
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_symm, U.apply_symm_apply]

@[simp] theorem quaternionPlaneLinearAction_val (U : ℍ ≃ₗ[ℝ] ℍ) (L : QuaternionTwoPlane) :
    (quaternionPlaneLinearAction U L).val = L.val.map U.toLinearMap := rfl

@[simp] theorem quaternionPlaneLinearAction_symm (U : ℍ ≃ₗ[ℝ] ℍ) :
    (quaternionPlaneLinearAction U).symm = quaternionPlaneLinearAction U.symm := by ext L; rfl

def quaternionPlaneLinearActionHom : (ℍ ≃ₗ[ℝ] ℍ) →* Equiv.Perm QuaternionTwoPlane where
  toFun := quaternionPlaneLinearAction
  map_one' := by
    apply Equiv.ext
    intro L
    apply Subtype.ext
    ext x
    simp only [quaternionPlaneLinearAction_val, Submodule.mem_map_equiv]
    rfl
  map_mul' U V := by
    apply Equiv.ext
    intro L
    apply Subtype.ext
    ext x
    simp only [Equiv.Perm.mul_apply, quaternionPlaneLinearAction_val, Submodule.mem_map_equiv]
    rfl

/-- The image is an actual faithful permutation realization of PGL₄(ℝ). -/
abbrev QuaternionPlaneProjectiveGroup := quaternionPlaneLinearActionHom.range

def quaternionPlaneScalarQuotientEquiv :
    (ℍ ≃ₗ[ℝ] ℍ) ⧸ quaternionPlaneLinearActionHom.ker ≃* QuaternionPlaneProjectiveGroup :=
  QuotientGroup.quotientKerEquivRange quaternionPlaneLinearActionHom

/-- The kernel identification is a theorem about all actual two-planes. -/
theorem quaternionPlaneLinearAction_eq_iff (U V : ℍ ≃ₗ[ℝ] ℍ) :
    quaternionPlaneLinearAction U = quaternionPlaneLinearAction V ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℍ, U x = c • V x := by
  constructor
  · intro h
    apply (real_linearEquiv_star_action_eq_iff U V).mp
    intro p
    induction p using Projectivization.ind with
    | h x hx =>
      ext F
      rw [mem_realProjectiveQuaternionStar_iff, mem_realProjectiveQuaternionStar_iff,
        Projectivization.map_mk, Projectivization.map_mk,
        Projectivization.submodule_mk, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      have hi := congrArg (fun e : Equiv.Perm QuaternionTwoPlane => e.symm (filterUnderlyingPlane F)) h
      have hv := congrArg Subtype.val hi
      have hm := Iff.of_eq (congrArg (fun L : Submodule ℝ ℍ => x ∈ L) hv)
      simp only [quaternionPlaneLinearAction_symm, quaternionPlaneLinearAction_val,
        Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hm
      exact hm
  · rintro ⟨c, hc, hUV⟩
    apply Equiv.ext
    intro L
    apply Subtype.ext
    ext x
    simp only [quaternionPlaneLinearAction_val, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨c • y, L.val.smul_mem c hy, ?_⟩
      change V (c • y) = x
      change U y = x at hxy
      rw [map_smul, ← hUV, hxy]
    · rintro ⟨y, hy, hxy⟩
      refine ⟨c⁻¹ • y, L.val.smul_mem c⁻¹ hy, ?_⟩
      change U (c⁻¹ • y) = x
      change V y = x at hxy
      rw [hUV, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hxy]

theorem mem_quaternionPlaneLinearActionHom_ker_iff (U : ℍ ≃ₗ[ℝ] ℍ) :
    U ∈ quaternionPlaneLinearActionHom.ker ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℍ, U x = c • x := by
  rw [MonoidHom.mem_ker, ← quaternionPlaneLinearActionHom.map_one]
  exact quaternionPlaneLinearAction_eq_iff U 1

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
