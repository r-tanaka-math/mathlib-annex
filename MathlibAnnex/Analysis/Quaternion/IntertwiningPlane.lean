/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.ImaginarySphere
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Actual quaternion intertwining planes

For unit imaginary quaternions x,y, the equation x*q=q*y defines an actual
real submodule of Mathlib's quaternion algebra. A nonzero solution is
constructed, including the antipodal case. Every unit solution gives the
orthonormal frame (u,x*u), and the centralizer calculation proves that this
frame spans the entire submodule. In particular its real dimension is two.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

/-- The actual subspace `L(x,y)`, with the multiplication order fixed. -/
def intertwiningPlane (x y : ImaginaryUnit) : Submodule ℝ ℍ where
  carrier := {q | (x : ℍ) * q = q * y}
  zero_mem' := by simp
  add_mem' hq hr := by
    simp only [Set.mem_setOf_eq] at hq hr ⊢
    simp only [mul_add, add_mul, hq, hr]
  smul_mem' r q hq := by
    simp only [Set.mem_setOf_eq] at hq ⊢
    simpa only [Algebra.mul_smul_comm, smul_mul_assoc] using congrArg (fun z : ℍ => r • z) hq

@[simp] theorem mem_intertwiningPlane (x y : ImaginaryUnit) (q : ℍ) :
    q ∈ intertwiningPlane x y ↔ (x : ℍ) * q = q * y := Iff.rfl

theorem intertwiningPlane_antipode (x y : ImaginaryUnit) :
    intertwiningPlane x.antipode y.antipode = intertwiningPlane x y := by
  ext q
  simp only [mem_intertwiningPlane, ImaginaryUnit.coe_antipode, neg_mul, mul_neg,
    neg_inj]

private theorem exists_ne_zero_anticommuter (y : ImaginaryUnit) :
    ∃ q : ℍ, q ≠ 0 ∧ -(y : ℍ) * q = q * y := by
  by_cases hi : (y : ℍ).imI = 0
  · by_cases hj : (y : ℍ).imJ = 0
    · refine ⟨⟨0, 1, 0, 0⟩, ?_, ?_⟩
      · intro h
        have hh := congrArg QuaternionAlgebra.imI h
        norm_num at hh
      · ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, y.re_eq_zero, hi, hj]
    · refine ⟨⟨0, -(y : ℍ).imJ, (y : ℍ).imI, 0⟩, ?_, ?_⟩
      · intro h
        have hh := congrArg QuaternionAlgebra.imI h
        apply hj
        simpa using neg_eq_zero.mp hh
      · ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, y.re_eq_zero] <;> ring
  · refine ⟨⟨0, -(y : ℍ).imJ, (y : ℍ).imI, 0⟩, ?_, ?_⟩
    · intro h
      apply hi
      exact congrArg QuaternionAlgebra.imJ h
    · ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, y.re_eq_zero] <;> ring

/-- A nonzero solution exists also when x and y are antipodal. -/
theorem exists_ne_zero_mem_intertwiningPlane (x y : ImaginaryUnit) :
    ∃ q : ℍ, q ≠ 0 ∧ q ∈ intertwiningPlane x y := by
  by_cases h : (x : ℍ) + y = 0
  · have hxy : (x : ℍ) = -(y : ℍ) := eq_neg_of_add_eq_zero_left h
    obtain ⟨q, hq, heq⟩ := exists_ne_zero_anticommuter y
    exact ⟨q, hq, by simpa only [mem_intertwiningPlane, hxy] using heq⟩
  · refine ⟨(x : ℍ) + y, h, ?_⟩
    change (x : ℍ) * (x + y) = (x + y) * y
    rw [mul_add, add_mul, x.mul_self, y.mul_self]
    exact add_comm _ _

theorem exists_norm_one_mem_intertwiningPlane (x y : ImaginaryUnit) :
    ∃ u : ℍ, u ∈ intertwiningPlane x y ∧ ‖u‖ = 1 := by
  obtain ⟨q, hq, hqL⟩ := exists_ne_zero_mem_intertwiningPlane x y
  refine ⟨‖q‖⁻¹ • q, (intertwiningPlane x y).smul_mem _ hqL, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

def intertwiningPlaneUnitVector (x y : ImaginaryUnit) : ℍ :=
  (exists_norm_one_mem_intertwiningPlane x y).choose

theorem intertwiningPlaneUnitVector_mem (x y : ImaginaryUnit) :
    intertwiningPlaneUnitVector x y ∈ intertwiningPlane x y :=
  (exists_norm_one_mem_intertwiningPlane x y).choose_spec.1

@[simp] theorem norm_intertwiningPlaneUnitVector (x y : ImaginaryUnit) :
    ‖intertwiningPlaneUnitVector x y‖ = 1 :=
  (exists_norm_one_mem_intertwiningPlane x y).choose_spec.2

theorem mul_mem_intertwiningPlane (x y : ImaginaryUnit) {q : ℍ}
    (hq : q ∈ intertwiningPlane x y) : (x : ℍ) * q ∈ intertwiningPlane x y := by
  change (x : ℍ) * (x * q) = (x * q) * y
  calc
    (x : ℍ) * (x * q) = (x : ℍ) * (q * y) :=
      congrArg (fun z : ℍ => (x : ℍ) * z) hq
    _ = ((x : ℍ) * q) * y := (mul_assoc _ _ _).symm

/-- Every vector is a real linear combination of `(u,x*u)` for any specified
nonzero vector u in the plane. -/
theorem exists_real_frame_coordinates (x y : ImaginaryUnit) {u q : ℍ}
    (hu : u ∈ intertwiningPlane x y) (hu0 : u ≠ 0)
    (hq : q ∈ intertwiningPlane x y) :
    ∃ a b : ℝ, q = a • u + b • ((x : ℍ) * u) := by
  have hswap : u⁻¹ * (x : ℍ) = (y : ℍ) * u⁻¹ := by
    have hh := congrArg (fun z : ℍ => u⁻¹ * z * u⁻¹)
      (show (x : ℍ) * u = u * y from hu)
    simpa [mul_assoc, hu0] using hh
  have hz : (y : ℍ) * (u⁻¹ * q) = (u⁻¹ * q) * y := by
    calc
      (y : ℍ) * (u⁻¹ * q) = ((y : ℍ) * u⁻¹) * q := (mul_assoc _ _ _).symm
      _ = (u⁻¹ * (x : ℍ)) * q := by rw [hswap]
      _ = u⁻¹ * (q * y) := by rw [mul_assoc, show (x : ℍ) * q = q * y from hq]
      _ = (u⁻¹ * q) * y := (mul_assoc _ _ _).symm
  obtain ⟨a, b, hab⟩ := (ImaginaryUnit.commute_iff_exists_real_span y (u⁻¹ * q)).mp hz
  refine ⟨a, b, ?_⟩
  calc
    q = u * (u⁻¹ * q) := by simp only [mul_inv_cancel_left₀ hu0]
    _ = u * (a • (1 : ℍ) + b • (y : ℍ)) := by rw [hab]
    _ = a • u + b • ((x : ℍ) * u) := by
      rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
        mul_one, show u * (y : ℍ) = (x : ℍ) * u from hu.symm]

theorem inner_self_mul_imaginary_eq_zero (x : ImaginaryUnit) {u : ℍ} (hu : ‖u‖ = 1) :
    inner ℝ u ((x : ℍ) * u) = 0 := by
  rw [Quaternion.inner_def, star_mul, ← mul_assoc,
    mul_star_eq_one_of_norm_eq_one hu, one_mul, x.star_eq_neg,
    Quaternion.re_neg, x.re_eq_zero, neg_zero]

theorem norm_mul_imaginary (x : ImaginaryUnit) (u : ℍ) : ‖(x : ℍ) * u‖ = ‖u‖ := by
  rw [norm_mul, x.norm_eq_one, one_mul]

def intertwiningPlaneFrame (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) : Fin 2 → intertwiningPlane x y :=
  ![⟨u, hu⟩, ⟨(x : ℍ) * u, mul_mem_intertwiningPlane x y hu⟩]

theorem orthonormal_intertwiningPlaneFrame (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) :
    Orthonormal ℝ (intertwiningPlaneFrame x y u hu) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · change inner ℝ u u = 1
    rw [real_inner_self_eq_norm_sq, hun, one_pow]
  · change inner ℝ u ((x : ℍ) * u) = 0
    exact inner_self_mul_imaginary_eq_zero x hun
  · change inner ℝ ((x : ℍ) * u) u = 0
    rw [real_inner_comm]
    exact inner_self_mul_imaginary_eq_zero x hun
  · change inner ℝ ((x : ℍ) * u) ((x : ℍ) * u) = 1
    rw [real_inner_self_eq_norm_sq, norm_mul_imaginary, hun, one_pow]

theorem span_intertwiningPlaneFrame (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hu0 : u ≠ 0) :
    ⊤ ≤ Submodule.span ℝ (Set.range (intertwiningPlaneFrame x y u hu)) := by
  intro q _
  obtain ⟨a, b, hq⟩ := exists_real_frame_coordinates x y hu hu0 q.property
  have hq' : q = a • intertwiningPlaneFrame x y u hu 0 +
      b • intertwiningPlaneFrame x y u hu 1 := Subtype.ext hq
  rw [hq']
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))

/-- The specified unit vector supplies the entire actual orthonormal basis. -/
def intertwiningPlaneBasis (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ (intertwiningPlane x y) :=
  OrthonormalBasis.mk (orthonormal_intertwiningPlaneFrame x y u hu hun)
    (span_intertwiningPlaneFrame x y u hu (by
      intro h
      have hn := hun
      rw [h, norm_zero] at hn
      norm_num at hn))

@[simp] theorem intertwiningPlaneBasis_apply (x y : ImaginaryUnit) (u : ℍ)
    (hu : u ∈ intertwiningPlane x y) (hun : ‖u‖ = 1) (i : Fin 2) :
    intertwiningPlaneBasis x y u hu hun i = intertwiningPlaneFrame x y u hu i := by
  simp only [intertwiningPlaneBasis, OrthonormalBasis.coe_mk]

/-- Real finrank two is a conclusion, including the antipodal case. -/
theorem finrank_intertwiningPlane (x y : ImaginaryUnit) :
    Module.finrank ℝ (intertwiningPlane x y) = 2 := by
  let b := intertwiningPlaneBasis x y (intertwiningPlaneUnitVector x y)
    (intertwiningPlaneUnitVector_mem x y) (norm_intertwiningPlaneUnitVector x y)
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b.toBasis

/-- Forgetting the orientation identifies exactly simultaneous antipodes.
The proof uses a common unit vector, so all antipodal and non-generic cases
are included. -/
theorem intertwiningPlane_eq_iff (x y z w : ImaginaryUnit) :
    intertwiningPlane x y = intertwiningPlane z w ↔
      (z = x ∧ w = y) ∨ (z = x.antipode ∧ w = y.antipode) := by
  constructor
  · intro hL
    obtain ⟨u, hu, hun⟩ := exists_norm_one_mem_intertwiningPlane x y
    have hu' : u ∈ intertwiningPlane z w := hL ▸ hu
    have hu0 : u ≠ 0 := by intro h; simpa [h] using hun
    have hzu : (z : ℍ) * u ∈ intertwiningPlane x y :=
      hL.symm ▸ mul_mem_intertwiningPlane z w hu'
    obtain ⟨a, b, hab⟩ := exists_real_frame_coordinates x y hu hu0 hzu
    have ha : a = 0 := by
      have hi := congrArg (fun q : ℍ => inner ℝ u q) hab
      simp only [inner_self_mul_imaginary_eq_zero z hun, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hun, one_pow,
        inner_self_mul_imaginary_eq_zero x hun, mul_one, mul_zero, add_zero] at hi
      exact hi.symm
    have hbu : (z : ℍ) * u = b • ((x : ℍ) * u) := by
      simpa only [ha, zero_smul, zero_add] using hab
    have hb : |b| = 1 := by
      have hn := congrArg norm hbu
      rw [norm_mul_imaginary, hun, norm_smul, norm_mul_imaginary, hun,
        mul_one, Real.norm_eq_abs] at hn
      exact hn.symm
    have hz : (z : ℍ) = b • (x : ℍ) := by
      have hh := congrArg (fun q : ℍ => q * star u) hbu
      simpa only [smul_mul_assoc, mul_assoc,
        mul_star_eq_one_of_norm_eq_one hun, mul_one] using hh
    have hw : (w : ℍ) = b • (y : ℍ) := by
      have hh : u * (w : ℍ) = b • (u * (y : ℍ)) := by
        rw [← show (z : ℍ) * u = u * w from hu',
          ← show (x : ℍ) * u = u * y from hu]
        exact hbu
      have hi := congrArg (fun q : ℍ => star u * q) hh
      simpa only [Algebra.mul_smul_comm, ← mul_assoc,
        star_mul_eq_one_of_norm_eq_one hun, one_mul] using hi
    have hb' : b = 1 ∨ b = -1 := abs_eq_abs.mp (by simpa only [abs_one] using hb)
    rcases hb' with hb' | hb'
    · exact Or.inl ⟨Subtype.ext (by simpa only [hb', one_smul] using hz),
        Subtype.ext (by simpa only [hb', one_smul] using hw)⟩
    · exact Or.inr ⟨Subtype.ext (by simpa only [hb', neg_one_smul] using! hz),
        Subtype.ext (by simpa only [hb', neg_one_smul] using! hw)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (intertwiningPlane_antipode x y).symm

/-- The defining equation is exactly projective point/graph incidence. -/
theorem mem_intertwiningPlane_iff_conjugate (x y : ImaginaryUnit) {q : ℍ} (hq : q ≠ 0) :
    q ∈ intertwiningPlane x y ↔ q⁻¹ * (x : ℍ) * q = (y : ℍ) := by
  constructor
  · intro h
    calc
      q⁻¹ * (x : ℍ) * q = q⁻¹ * ((x : ℍ) * q) := mul_assoc _ _ _
      _ = q⁻¹ * (q * (y : ℍ)) := by rw [show (x : ℍ) * q = q * y from h]
      _ = (y : ℍ) := inv_mul_cancel_left₀ hq _
  · intro h
    have hh := congrArg (fun z : ℍ => q * z) h
    rw [mem_intertwiningPlane]
    simpa only [← mul_assoc, mul_inv_cancel₀ hq, one_mul] using hh

end Quaternion
