/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.Quaternion.OrientedPlane
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Positive Gram–Schmidt and the natural action on oriented quaternion planes

The normalized first vector and normalized perpendicular residual are explicit.
The two quaternion alternating products detect the orientation. Their
determinant transformation formula proves frame independence and functoriality
without selecting an orientation in each underlying plane.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion

namespace Quaternion

def planeGramFirst (u : ℍ) : ℍ := ‖u‖⁻¹ • u

def planeGramResidual (u v : ℍ) : ℍ :=
  v - (inner ℝ (planeGramFirst u) v) • planeGramFirst u

theorem norm_planeGramFirst (u : ℍ) (hu : u ≠ 0) : ‖planeGramFirst u‖ = 1 := by
  rw [planeGramFirst, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem inner_planeGramFirst_residual (u v : ℍ) (hu : u ≠ 0) :
    inner ℝ (planeGramFirst u) (planeGramResidual u v) = 0 := by
  rw [planeGramResidual, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_planeGramFirst u hu, one_pow, mul_one, sub_self]

theorem planeGramResidual_ne_zero (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    planeGramResidual u v ≠ 0 := by
  intro h
  have he : (-(inner ℝ (planeGramFirst u) v) * ‖u‖⁻¹) • u + (1 : ℝ) • v = 0 := by
    simpa only [planeGramResidual, planeGramFirst, smul_smul, neg_mul, neg_smul,
      one_smul, sub_eq_add_neg, add_comm] using h
  exact one_ne_zero ((LinearIndependent.pair_iff.mp huv) _ _ he).2

def planeGramFrame (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) : OrthonormalTwoFrame := by
  let w := planeGramResidual u v
  have hu : u ≠ 0 := huv.ne_zero 0
  have hw : w ≠ 0 := planeGramResidual_ne_zero u v huv
  have hun := norm_planeGramFirst u hu
  have hwn : ‖‖w‖⁻¹ • w‖ = 1 := norm_planeGramFirst w hw
  have hi : inner ℝ (planeGramFirst u) (‖w‖⁻¹ • w) = 0 := by
    rw [real_inner_smul_right, inner_planeGramFirst_residual u v hu, mul_zero]
  refine ⟨![planeGramFirst u, ‖w‖⁻¹ • w], ?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [real_inner_self_eq_norm_sq, hun]
  · simpa using hi
  · simpa [real_inner_comm] using hi
  · simp [real_inner_self_eq_norm_sq, hwn]

@[simp] theorem planeGramFrame_val_zero (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    (planeGramFrame u v huv).val 0 = ‖u‖⁻¹ • u := rfl

@[simp] theorem planeGramFrame_val_one (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    (planeGramFrame u v huv).val 1 =
      ‖planeGramResidual u v‖⁻¹ • planeGramResidual u v := rfl

def planeGramFactor (u v : ℍ) : ℝ := ‖u‖⁻¹ * ‖planeGramResidual u v‖⁻¹

theorem planeGramFactor_pos (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    0 < planeGramFactor u v :=
  mul_pos (inv_pos.mpr (norm_pos_iff.mpr (huv.ne_zero 0)))
    (inv_pos.mpr (norm_pos_iff.mpr (planeGramResidual_ne_zero u v huv)))

def planeWedgeLeft (u v : ℍ) : ℍ := v * star u - u * star v
def planeWedgeRight (u v : ℍ) : ℍ := star u * v - star v * u

theorem planeWedgeLeft_combination (u v : ℍ) (a b c d : ℝ) :
    planeWedgeLeft (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) • planeWedgeLeft u v := by
  simp only [planeWedgeLeft, star_add, Quaternion.star_smul, mul_add, add_mul,
    Algebra.mul_smul_comm, smul_mul_assoc]
  module

theorem planeWedgeRight_combination (u v : ℍ) (a b c d : ℝ) :
    planeWedgeRight (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) • planeWedgeRight u v := by
  simp only [planeWedgeRight, star_add, Quaternion.star_smul, mul_add, add_mul,
    Algebra.mul_smul_comm, smul_mul_assoc]
  module

theorem planeGramFrame_triangular (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    (planeGramFrame u v huv).val 0 = ‖u‖⁻¹ • u + (0 : ℝ) • v ∧
    (planeGramFrame u v huv).val 1 =
      (-(‖planeGramResidual u v‖⁻¹ * inner ℝ (planeGramFirst u) v * ‖u‖⁻¹)) • u +
        ‖planeGramResidual u v‖⁻¹ • v := by
  constructor
  · simp only [planeGramFrame_val_zero, zero_smul, add_zero]
  · simp only [planeGramFrame_val_one, planeGramResidual, planeGramFirst]
    module

theorem planeWedgeLeft_gramFrame (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    planeWedgeLeft ((planeGramFrame u v huv).val 0) ((planeGramFrame u v huv).val 1) =
      planeGramFactor u v • planeWedgeLeft u v := by
  rw [(planeGramFrame_triangular u v huv).1, (planeGramFrame_triangular u v huv).2,
    planeWedgeLeft_combination, zero_mul, sub_zero]
  rfl

theorem planeWedgeRight_gramFrame (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    planeWedgeRight ((planeGramFrame u v huv).val 0) ((planeGramFrame u v huv).val 1) =
      planeGramFactor u v • planeWedgeRight u v := by
  rw [(planeGramFrame_triangular u v huv).1, (planeGramFrame_triangular u v huv).2,
    planeWedgeRight_combination, zero_mul, sub_zero]
  rfl

namespace OrthonormalTwoFrame

theorem planeWedgeLeft_eq_coordinates (e : OrthonormalTwoFrame) :
    planeWedgeLeft (e.val 0) (e.val 1) = (2 : ℝ) • ((coordinates e).1 : ℍ) := by
  have hs := ((coordinates e).1).star_eq_neg
  change star (e.val 1 * star (e.val 0)) = -(e.val 1 * star (e.val 0)) at hs
  simp only [star_mul, star_star] at hs
  change e.val 1 * star (e.val 0) - e.val 0 * star (e.val 1) =
    (2 : ℝ) • (e.val 1 * star (e.val 0))
  rw [hs]
  module

theorem planeWedgeRight_eq_coordinates (e : OrthonormalTwoFrame) :
    planeWedgeRight (e.val 0) (e.val 1) = (2 : ℝ) • ((coordinates e).2 : ℍ) := by
  have hs := ((coordinates e).2).star_eq_neg
  change star (star (e.val 0) * e.val 1) = -(star (e.val 0) * e.val 1) at hs
  simp only [star_mul, star_star] at hs
  change star (e.val 0) * e.val 1 - star (e.val 1) * e.val 0 =
    (2 : ℝ) • (star (e.val 0) * e.val 1)
  rw [hs]
  module

theorem norm_planeWedgeLeft (e : OrthonormalTwoFrame) :
    ‖planeWedgeLeft (e.val 0) (e.val 1)‖ = 2 := by
  rw [planeWedgeLeft_eq_coordinates, norm_smul, ImaginaryUnit.norm_eq_one, mul_one]
  norm_num

/-- The two alternating quaternion products detect the same positive
orientation of two actual orthonormal frames. -/
theorem coordinates_eq_of_positive_wedge_multiple (e f : OrthonormalTwoFrame)
    (c : ℝ) (hc : 0 < c)
    (hl : planeWedgeLeft (f.val 0) (f.val 1) = c • planeWedgeLeft (e.val 0) (e.val 1))
    (hr : planeWedgeRight (f.val 0) (f.val 1) = c • planeWedgeRight (e.val 0) (e.val 1)) :
    coordinates e = coordinates f := by
  have hn := congrArg norm hl
  rw [norm_planeWedgeLeft, norm_smul, norm_planeWedgeLeft, Real.norm_eq_abs, abs_of_pos hc] at hn
  have hc1 : c = 1 := by linarith
  rw [hc1, one_smul, planeWedgeLeft_eq_coordinates, planeWedgeLeft_eq_coordinates] at hl
  rw [hc1, one_smul, planeWedgeRight_eq_coordinates, planeWedgeRight_eq_coordinates] at hr
  apply Prod.ext
  · apply Subtype.ext
    have h := congrArg (fun q : ℍ => (2 : ℝ)⁻¹ • q) hl
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h.symm
  · apply Subtype.ext
    have h := congrArg (fun q : ℍ => (2 : ℝ)⁻¹ • q) hr
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h.symm

theorem linearIndependent_map (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    LinearIndependent ℝ ![U (e.val 0), U (e.val 1)] := by
  have h := e.property.linearIndependent.map' U.toLinearMap (LinearMap.ker_eq_bot.mpr U.injective)
  convert h using 1
  funext i
  fin_cases i <;> rfl

def mapLinear (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) : OrthonormalTwoFrame :=
  planeGramFrame (U (e.val 0)) (U (e.val 1)) (linearIndependent_map U e)

@[simp] theorem mapLinear_val_zero (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    (mapLinear U e).val 0 = ‖U (e.val 0)‖⁻¹ • U (e.val 0) := rfl

@[simp] theorem mapLinear_val_one (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    (mapLinear U e).val 1 =
      ‖planeGramResidual (U (e.val 0)) (U (e.val 1))‖⁻¹ •
        planeGramResidual (U (e.val 0)) (U (e.val 1)) := rfl

theorem mapLinear_residual_ne_zero (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    planeGramResidual (U (e.val 0)) (U (e.val 1)) ≠ 0 :=
  planeGramResidual_ne_zero _ _ (linearIndependent_map U e)

end OrthonormalTwoFrame

theorem planeGramFrame_coordinates_eq_of_positive_wedge_multiple
    (u v u' v' : ℍ) (huv : LinearIndependent ℝ ![u, v])
    (huv' : LinearIndependent ℝ ![u', v']) (c : ℝ) (hc : 0 < c)
    (hl : planeWedgeLeft u' v' = c • planeWedgeLeft u v)
    (hr : planeWedgeRight u' v' = c • planeWedgeRight u v) :
    (planeGramFrame u v huv).coordinates = (planeGramFrame u' v' huv').coordinates := by
  have hk := planeGramFactor_pos u v huv
  have hk' := planeGramFactor_pos u' v' huv'
  apply OrthonormalTwoFrame.coordinates_eq_of_positive_wedge_multiple _ _
    (planeGramFactor u' v' * c / planeGramFactor u v)
    (div_pos (mul_pos hk' hc) hk)
  · rw [planeWedgeLeft_gramFrame, planeWedgeLeft_gramFrame, hl, smul_smul, smul_smul,
      div_mul_cancel₀ _ (ne_of_gt hk)]
  · rw [planeWedgeRight_gramFrame, planeWedgeRight_gramFrame, hr, smul_smul, smul_smul,
      div_mul_cancel₀ _ (ne_of_gt hk)]

theorem planeWedgeLeft_linear_gramFrame (V : ℍ →ₗ[ℝ] ℍ) (u v : ℍ)
    (huv : LinearIndependent ℝ ![u, v]) :
    planeWedgeLeft (V ((planeGramFrame u v huv).val 0))
        (V ((planeGramFrame u v huv).val 1)) =
      planeGramFactor u v • planeWedgeLeft (V u) (V v) := by
  rw [(planeGramFrame_triangular u v huv).1, (planeGramFrame_triangular u v huv).2]
  simp only [map_add, map_smul, planeWedgeLeft_combination, zero_mul, sub_zero]
  rfl

theorem planeWedgeRight_linear_gramFrame (V : ℍ →ₗ[ℝ] ℍ) (u v : ℍ)
    (huv : LinearIndependent ℝ ![u, v]) :
    planeWedgeRight (V ((planeGramFrame u v huv).val 0))
        (V ((planeGramFrame u v huv).val 1)) =
      planeGramFactor u v • planeWedgeRight (V u) (V v) := by
  rw [(planeGramFrame_triangular u v huv).1, (planeGramFrame_triangular u v huv).2]
  simp only [map_add, map_smul, planeWedgeRight_combination, zero_mul, sub_zero]
  rfl

namespace OrthonormalTwoFrame

/-- Positive Gram–Schmidt respects precisely the ordinary SO(2) relation. -/
theorem sameOrientation_mapLinear (U : ℍ ≃ₗ[ℝ] ℍ) {e f : OrthonormalTwoFrame}
    (hef : SameOrientation e f) : SameOrientation (mapLinear U e) (mapLinear U f) := by
  obtain ⟨a, b, hab, hf0, hf1⟩ := hef
  apply sameOrientation_of_coordinates_eq
  apply planeGramFrame_coordinates_eq_of_positive_wedge_multiple _ _ _ _
    (linearIndependent_map U e) (linearIndependent_map U f) 1 zero_lt_one
  · rw [hf0, hf1, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      planeWedgeLeft_combination]
    have hd : a * a - b * (-b) = 1 := by nlinarith [hab]
    rw [hd]
  · rw [hf0, hf1, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      planeWedgeRight_combination]
    have hd : a * a - b * (-b) = 1 := by nlinarith [hab]
    rw [hd]

theorem coordinates_mapLinear_refl (e : OrthonormalTwoFrame) :
    (mapLinear (LinearEquiv.refl ℝ ℍ) e).coordinates = e.coordinates := by
  symm
  apply coordinates_eq_of_positive_wedge_multiple _ _
    (planeGramFactor (e.val 0) (e.val 1))
    (planeGramFactor_pos _ _ (linearIndependent_map (LinearEquiv.refl ℝ ℍ) e))
  · exact planeWedgeLeft_gramFrame _ _ _
  · exact planeWedgeRight_gramFrame _ _ _

theorem coordinates_mapLinear_trans (U V : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    (mapLinear (U.trans V) e).coordinates = (mapLinear V (mapLinear U e)).coordinates := by
  apply planeGramFrame_coordinates_eq_of_positive_wedge_multiple _ _ _ _
    (linearIndependent_map (U.trans V) e) (linearIndependent_map V (mapLinear U e))
    (planeGramFactor (U (e.val 0)) (U (e.val 1)))
    (planeGramFactor_pos _ _ (linearIndependent_map U e))
  · exact planeWedgeLeft_linear_gramFrame V.toLinearMap _ _ _
  · exact planeWedgeRight_linear_gramFrame V.toLinearMap _ _ _

theorem coordinates_mapLinear_symm_mapLinear (U : ℍ ≃ₗ[ℝ] ℍ)
    (e : OrthonormalTwoFrame) :
    (mapLinear U.symm (mapLinear U e)).coordinates = e.coordinates := by
  rw [← coordinates_mapLinear_trans]
  have he : U.trans U.symm = LinearEquiv.refl ℝ ℍ := by
    ext q : 1
    exact U.symm_apply_apply q
  rw [he, coordinates_mapLinear_refl]

end OrthonormalTwoFrame

namespace OrientedTwoPlane

def mapLinearFunction (U : ℍ ≃ₗ[ℝ] ℍ) : OrientedTwoPlane → OrientedTwoPlane :=
  Quotient.map (OrthonormalTwoFrame.mapLinear U)
    (fun _ _ h => OrthonormalTwoFrame.sameOrientation_mapLinear U h)

@[simp] theorem mapLinearFunction_mk (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    mapLinearFunction U (mk e) = mk (OrthonormalTwoFrame.mapLinear U e) := rfl

/-- The natural action of a real invertible map on actual oriented two-planes.
The inverse is obtained by the same Gram–Schmidt construction with `U.symm`. -/
def mapLinear (U : ℍ ≃ₗ[ℝ] ℍ) : OrientedTwoPlane ≃ OrientedTwoPlane where
  toFun := mapLinearFunction U
  invFun := mapLinearFunction U.symm
  left_inv P := by
    induction P using Quotient.inductionOn with
    | h e =>
      apply Quotient.sound
      apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
      exact OrthonormalTwoFrame.coordinates_mapLinear_symm_mapLinear U e
  right_inv P := by
    induction P using Quotient.inductionOn with
    | h e =>
      apply Quotient.sound
      apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
      exact OrthonormalTwoFrame.coordinates_mapLinear_symm_mapLinear U.symm e

@[simp] theorem mapLinear_mk (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    mapLinear U (mk e) = mk (OrthonormalTwoFrame.mapLinear U e) := rfl

@[simp] theorem mapLinear_symm (U : ℍ ≃ₗ[ℝ] ℍ) :
    (mapLinear U).symm = mapLinear U.symm := by
  ext P
  rfl

@[simp] theorem mapLinear_refl : mapLinear (LinearEquiv.refl ℝ ℍ) = Equiv.refl _ := by
  ext P
  induction P using Quotient.inductionOn with
  | h e =>
    apply Quotient.sound
    apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
    exact OrthonormalTwoFrame.coordinates_mapLinear_refl e

theorem mapLinear_trans (U V : ℍ ≃ₗ[ℝ] ℍ) :
    mapLinear (U.trans V) = (mapLinear U).trans (mapLinear V) := by
  ext P
  induction P using Quotient.inductionOn with
  | h e =>
    apply Quotient.sound
    apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
    exact OrthonormalTwoFrame.coordinates_mapLinear_trans U V e

end OrientedTwoPlane

theorem span_planeGramFrame (u v : ℍ) (huv : LinearIndependent ℝ ![u, v]) :
    Submodule.span ℝ (Set.range (planeGramFrame u v huv).val) = Submodule.span ℝ {u, v} := by
  let e := planeGramFrame u v huv
  let L := Submodule.span ℝ (Set.range e.val)
  have hu : u ≠ 0 := huv.ne_zero 0
  have hr : planeGramResidual u v ≠ 0 := planeGramResidual_ne_zero u v huv
  have h0 : e.val 0 ∈ L := Submodule.subset_span ⟨0, rfl⟩
  have h1 : e.val 1 ∈ L := Submodule.subset_span ⟨1, rfl⟩
  have huL : u ∈ L := by
    have h := L.smul_mem ‖u‖ h0
    simpa only [e, planeGramFrame_val_zero, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul] using h
  have hrL : planeGramResidual u v ∈ L := by
    have h := L.smul_mem ‖planeGramResidual u v‖ h1
    simpa only [e, planeGramFrame_val_one, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul] using h
  have hvL : v ∈ L := by
    have h := L.add_mem hrL (L.smul_mem (inner ℝ (planeGramFirst u) v) h0)
    change planeGramResidual u v + inner ℝ (planeGramFirst u) v • planeGramFirst u ∈ L at h
    simpa only [planeGramResidual, sub_add_cancel] using h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have huS : u ∈ Submodule.span ℝ {u, v} := Submodule.subset_span (by simp)
    have hvS : v ∈ Submodule.span ℝ {u, v} := Submodule.subset_span (by simp)
    fin_cases i
    · exact (Submodule.span ℝ {u, v}).smul_mem _ huS
    · apply (Submodule.span ℝ {u, v}).smul_mem
      exact (Submodule.span ℝ {u, v}).sub_mem hvS
        ((Submodule.span ℝ {u, v}).smul_mem _
          ((Submodule.span ℝ {u, v}).smul_mem _ huS))
  · exact Submodule.span_le.mpr (by simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using! And.intro huL hvL)

theorem planeGramResidual_neg_right (u v : ℍ) :
    planeGramResidual u (-v) = -planeGramResidual u v := by
  simp only [planeGramResidual, inner_neg_right, neg_smul]
  abel

namespace OrthonormalTwoFrame

/-- Every nonzero real scalar acts trivially on the orientation of a
two-plane; the relevant determinant is the positive square of the scalar. -/
theorem coordinates_mapLinear_eq_of_pointwise_smul (U V : ℍ ≃ₗ[ℝ] ℍ)
    (c : ℝ) (hc : c ≠ 0) (hUV : ∀ q, U q = c • V q) (e : OrthonormalTwoFrame) :
    (mapLinear U e).coordinates = (mapLinear V e).coordinates := by
  symm
  apply planeGramFrame_coordinates_eq_of_positive_wedge_multiple _ _ _ _
    (linearIndependent_map V e) (linearIndependent_map U e) (c * c) (mul_self_pos.mpr hc)
  · rw [hUV, hUV]
    simpa only [zero_smul, add_zero, zero_add, mul_zero, sub_zero] using
      (planeWedgeLeft_combination (V (e.val 0)) (V (e.val 1)) c 0 0 c)
  · rw [hUV, hUV]
    simpa only [zero_smul, add_zero, zero_add, mul_zero, sub_zero] using
      (planeWedgeRight_combination (V (e.val 0)) (V (e.val 1)) c 0 0 c)

theorem mapLinear_reverse (U : ℍ ≃ₗ[ℝ] ℍ) (e : OrthonormalTwoFrame) :
    mapLinear U e.reverse = (mapLinear U e).reverse := by
  apply Subtype.ext
  funext i
  fin_cases i
  · change ‖U (e.val 0)‖⁻¹ • U (e.val 0) = ‖U (e.val 0)‖⁻¹ • U (e.val 0)
    rfl
  · change ‖planeGramResidual (U (e.val 0)) (U (-e.val 1))‖⁻¹ •
        planeGramResidual (U (e.val 0)) (U (-e.val 1)) =
      -(‖planeGramResidual (U (e.val 0)) (U (e.val 1))‖⁻¹ •
        planeGramResidual (U (e.val 0)) (U (e.val 1)))
    rw [map_neg, planeGramResidual_neg_right, norm_neg, smul_neg]

end OrthonormalTwoFrame

namespace OrientedTwoPlane

/-- The underlying ordinary plane is the actual linear image, independent
of the normalization used for its oriented representative. -/
theorem toSubmodule_mapLinear (U : ℍ ≃ₗ[ℝ] ℍ) (P : OrientedTwoPlane) :
    (mapLinear U P).toSubmodule = P.toSubmodule.map U.toLinearMap := by
  induction P using Quotient.inductionOn with
  | h e =>
    change (mapLinear U (mk e)).toSubmodule = (mk e).toSubmodule.map U.toLinearMap
    rw [mapLinear_mk, toSubmodule_mk, toSubmodule_mk]
    change Submodule.span ℝ (Set.range (planeGramFrame _ _ _).val) = _
    rw [span_planeGramFrame, Submodule.map_span]
    congr 1
    ext q
    constructor
    · intro hq
      rcases hq with rfl | hq
      · exact ⟨e.val 0, ⟨0, rfl⟩, rfl⟩
      · have hq' : q = U (e.val 1) := by simpa only [Set.mem_singleton_iff] using hq
        exact ⟨e.val 1, ⟨1, rfl⟩, hq'.symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> simp

theorem mapLinear_eq_of_pointwise_smul (U V : ℍ ≃ₗ[ℝ] ℍ)
    (c : ℝ) (hc : c ≠ 0) (hUV : ∀ q, U q = c • V q) :
    mapLinear U = mapLinear V := by
  ext P
  induction P using Quotient.inductionOn with
  | h e =>
    apply Quotient.sound
    apply OrthonormalTwoFrame.sameOrientation_of_coordinates_eq
    exact OrthonormalTwoFrame.coordinates_mapLinear_eq_of_pointwise_smul U V c hc hUV e

theorem mapLinear_reverse (U : ℍ ≃ₗ[ℝ] ℍ) (P : OrientedTwoPlane) :
    mapLinear U P.reverse = (mapLinear U P).reverse := by
  induction P using Quotient.inductionOn with
  | h e =>
    change mapLinear U (mk e).reverse = (mapLinear U (mk e)).reverse
    rw [reverse_mk, mapLinear_mk, mapLinear_mk, reverse_mk,
      OrthonormalTwoFrame.mapLinear_reverse]

/-- The natural action as a homomorphism, using function composition for
both linear equivalences and permutations. -/
def mapLinearHom : (ℍ ≃ₗ[ℝ] ℍ) →* Equiv.Perm OrientedTwoPlane where
  toFun := mapLinear
  map_one' := mapLinear_refl
  map_mul' U V := by
    change mapLinear (V.trans U) = _
    exact mapLinear_trans V U

end OrientedTwoPlane

end Quaternion
