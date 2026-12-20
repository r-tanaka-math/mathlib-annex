/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.IntertwiningPlane
import Mathlib.Tactic.Module

/-!
# The orientation and inverse frame formula of quaternion planes

The orientation of `(u,x*u)` is independent of the specified unit vector.
Conversely an actual orthonormal two-frame `(u,v)` gives the unit imaginary
pair `(v*star u,star u*v)` and its entire plane. This supplies both the actual
subspace and its frame, before any topological Grassmannian assertion.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

/-- Any two unit-vector frames of the same intertwining plane have
determinant one, not just positive determinant. -/
theorem det_intertwiningPlaneBasis (x y : ImaginaryUnit) (u v : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hv : v ∈ intertwiningPlane x y)
    (hun : ‖u‖ = 1) (hvn : ‖v‖ = 1) :
    (intertwiningPlaneBasis x y u hu hun).toBasis.det
      (intertwiningPlaneBasis x y v hv hvn).toBasis = 1 := by
  let b := intertwiningPlaneBasis x y u hu hun
  let c := intertwiningPlaneBasis x y v hv hvn
  have hu0 : u ≠ 0 := by intro h; simpa [h] using hun
  obtain ⟨a, d, hvd⟩ := exists_real_frame_coordinates x y hu hu0 hv
  have h0 : c 0 = a • b 0 + d • b 1 := by
    apply Subtype.ext
    simp only [b, c, intertwiningPlaneBasis_apply]
    exact hvd
  have h1 : c 1 = (-d) • b 0 + a • b 1 := by
    apply Subtype.ext
    simp only [b, c, intertwiningPlaneBasis_apply]
    change (x : ℍ) * v = (-d) • u + a • ((x : ℍ) * u)
    rw [hvd, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      ← mul_assoc, x.mul_self, neg_one_mul]
    module
  have hr : b.repr (c 0) = !₂[a, d] := by
    rw [h0]
    ext i
    fin_cases i <;> simp
  have hs : ‖b.repr (c 0)‖ ^ 2 = 1 := by
    rw [b.repr.norm_map, c.orthonormal.norm_eq_one 0, one_pow]
  rw [hr] at hs
  have had : a ^ 2 + d ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs] using hs
  have hm : b.toBasis.toMatrix c.toBasis = !![a, -d; d, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, h0, h1]
  change b.toBasis.det c.toBasis = 1
  rw [Module.Basis.det_apply, hm, Matrix.det_fin_two]
  change a * a - (-d) * d = 1
  nlinarith [had]

theorem orientation_intertwiningPlaneBasis_eq (x y : ImaginaryUnit) (u v : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hv : v ∈ intertwiningPlane x y)
    (hun : ‖u‖ = 1) (hvn : ‖v‖ = 1) :
    (intertwiningPlaneBasis x y u hu hun).toBasis.orientation =
      (intertwiningPlaneBasis x y v hv hvn).toBasis.orientation := by
  rw [Module.Basis.orientation_eq_iff_det_pos,
    det_intertwiningPlaneBasis x y u v hu hv hun hvn]
  norm_num

/-- The well-defined orientation uses a unit solution whose existence was
proved in the preceding module. -/
def intertwiningPlaneOrientation (x y : ImaginaryUnit) :
    Orientation ℝ (intertwiningPlane x y) (Fin 2) :=
  (intertwiningPlaneBasis x y (intertwiningPlaneUnitVector x y)
    (intertwiningPlaneUnitVector_mem x y) (norm_intertwiningPlaneUnitVector x y)).toBasis.orientation

theorem intertwiningPlaneBasis_orientation (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) :
    (intertwiningPlaneBasis x y u hu hun).toBasis.orientation = intertwiningPlaneOrientation x y :=
  orientation_intertwiningPlaneBasis_eq x y u (intertwiningPlaneUnitVector x y)
    hu (intertwiningPlaneUnitVector_mem x y) hun (norm_intertwiningPlaneUnitVector x y)

theorem re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- Left imaginary unit recovered from an actual orthonormal frame. -/
def frameLeft (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : ImaginaryUnit :=
  ⟨v * star u, by
      rw [← Quaternion.inner_def, real_inner_comm, huv],
    by rw [norm_mul, norm_star, hu, hv, one_mul]⟩

/-- Right imaginary unit recovered from the same actual frame. -/
def frameRight (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : ImaginaryUnit :=
  ⟨star u * v, by
      rw [re_mul_comm, ← Quaternion.inner_def, real_inner_comm, huv],
    by rw [norm_mul, norm_star, hu, hv, one_mul]⟩

@[simp] theorem frameLeft_val (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : (frameLeft u v hu hv huv : ℍ) = v * star u := rfl

@[simp] theorem frameRight_val (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : (frameRight u v hu hv huv : ℍ) = star u * v := rfl

theorem frameLeft_mul_first (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : (frameLeft u v hu hv huv : ℍ) * u = v := by
  rw [frameLeft_val, mul_assoc, star_mul_eq_one_of_norm_eq_one hu, mul_one]

theorem first_mul_frameRight (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : u * (frameRight u v hu hv huv : ℍ) = v := by
  rw [frameRight_val, ← mul_assoc, mul_star_eq_one_of_norm_eq_one hu, one_mul]

theorem frame_first_mem (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    u ∈ intertwiningPlane (frameLeft u v hu hv huv) (frameRight u v hu hv huv) := by
  change (frameLeft u v hu hv huv : ℍ) * u = u * frameRight u v hu hv huv
  rw [frameLeft_mul_first, first_mul_frameRight]

theorem frame_second_mem (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    v ∈ intertwiningPlane (frameLeft u v hu hv huv) (frameRight u v hu hv huv) := by
  change (v * star u) * v = v * (star u * v)
  exact mul_assoc _ _ _

/-- The recovered pair gives exactly the span of the original frame. -/
theorem intertwiningPlane_frame_eq_span (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    intertwiningPlane (frameLeft u v hu hv huv) (frameRight u v hu hv huv) =
      Submodule.span ℝ ({u, v} : Set ℍ) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨a, b, hab⟩ := exists_real_frame_coordinates _ _ (frame_first_mem u v hu hv huv)
      (by intro h; simpa [h] using hu) hq
    rw [frameLeft_mul_first] at hab
    rw [hab]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro q hq
    rcases hq with hqu | hq
    · subst q
      exact frame_first_mem u v hu hv huv
    · have hq' : q = v := by simpa only [Set.mem_singleton_iff] using hq
      subst q
      exact frame_second_mem u v hu hv huv

/-- Applying the inverse frame formula to `(u,x*u)` recovers the same x. -/
theorem frameLeft_intertwiningPlaneFrame (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) :
    frameLeft u ((x : ℍ) * u) hun ((norm_mul_imaginary x u).trans hun)
      (inner_self_mul_imaginary_eq_zero x hun) = x := by
  apply Subtype.ext
  change ((x : ℍ) * u) * star u = (x : ℍ)
  rw [mul_assoc, mul_star_eq_one_of_norm_eq_one hun, mul_one]

/-- The same inverse formula recovers the same y, with no new choice. -/
theorem frameRight_intertwiningPlaneFrame (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) :
    frameRight u ((x : ℍ) * u) hun ((norm_mul_imaginary x u).trans hun)
      (inner_self_mul_imaginary_eq_zero x hun) = y := by
  apply Subtype.ext
  change star u * ((x : ℍ) * u) = (y : ℍ)
  rw [show (x : ℍ) * u = u * y from hu, ← mul_assoc,
    star_mul_eq_one_of_norm_eq_one hun, one_mul]

/-- Every actual real two-plane is one of the constructed intertwining
planes. The finite-dimensional subspace hypothesis is only its dimension. -/
theorem exists_intertwiningPlane_eq (L : Submodule ℝ ℍ)
    (hL : Module.finrank ℝ L = 2) :
    ∃ x y : ImaginaryUnit, intertwiningPlane x y = L := by
  let b : OrthonormalBasis (Fin 2) ℝ L :=
    (stdOrthonormalBasis ℝ L).reindex (finCongr hL)
  let u : ℍ := b 0
  let v : ℍ := b 1
  have hu : ‖u‖ = 1 := b.orthonormal.norm_eq_one 0
  have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one 1
  have huv : inner ℝ u v = 0 := b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨frameLeft u v hu hv huv, frameRight u v hu hv huv, ?_⟩
  rw [intertwiningPlane_frame_eq_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro q hq
    rcases hq with rfl | hq
    · exact (b 0).property
    · have hq' : q = v := by simpa only [Set.mem_singleton_iff] using hq
      subst q
      exact (b 1).property
  · intro q hq
    have hrep := congrArg (fun z : L => (z : ℍ)) (b.sum_repr ⟨q, hq⟩)
    have hq' : q = (b.repr ⟨q, hq⟩ 0) • u + (b.repr ⟨q, hq⟩ 1) • v := by
      simpa [Fin.sum_univ_succ, u, v] using hrep.symm
    rw [hq']
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end Quaternion
