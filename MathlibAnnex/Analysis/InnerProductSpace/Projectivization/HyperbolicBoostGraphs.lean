/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.SplitQuadraticGraph
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoostAnalytic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orientation and full graph transport for the hyperbolic boost

The determinant of `B A⁻¹` is continuous in the boost parameter. Its absolute
value is one because the graph transform is an isometry. The intermediate
value theorem then keeps its determinant equal to that of the initial graph.
Thus determinant-one graphs, including their entire spheres, are preserved.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Projectivization.BlochSphere

def boostGraph (t : ℝ) (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace := (boost t).graphTransform R

theorem det_boostGraph_formula (t : ℝ) (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    (boostGraph t R).toLinearEquiv.toLinearMap.det =
      ((boost t).graphSnd R).det / ((boost t).graphFst R).det := by
  change LinearMap.det
      (((boost t).graphSndEquiv R).toLinearMap.comp
        ((boost t).graphFstEquiv R).symm.toLinearMap) = _
  rw [LinearMap.det_comp, LinearEquiv.det_coe_symm, div_eq_mul_inv] <;> rfl

theorem continuous_det_boostGraph (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    Continuous (fun t : ℝ => (boostGraph t R).toLinearEquiv.toLinearMap.det) := by
  have hA : Continuous (fun t : ℝ => ((boost t).graphFst R).toContinuousLinearMap) := by
    rw [continuous_clm_apply]
    intro x
    exact contDiff_boostVector.continuous.fst.comp
      (continuous_id.prodMk (continuous_const (y := (x, R x))))
  have hB : Continuous (fun t : ℝ => ((boost t).graphSnd R).toContinuousLinearMap) := by
    rw [continuous_clm_apply]
    intro x
    exact contDiff_boostVector.continuous.snd.comp
      (continuous_id.prodMk (continuous_const (y := (x, R x))))
  have hA0 (t : ℝ) : ((boost t).graphFst R).det ≠ 0 :=
    ((boost t).graphFstEquiv R).isUnit_det'.ne_zero
  have h := (ContinuousLinearMap.continuous_det.comp hB).div
    (ContinuousLinearMap.continuous_det.comp hA) hA0
  convert h using 1
  funext t
  exact det_boostGraph_formula t R

@[simp]
theorem boostGraph_zero (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) : boostGraph 0 R = R := by
  have hA : (boost 0).graphFstEquiv R = LinearEquiv.refl ℝ AmbientSpace := by
    apply LinearEquiv.ext
    intro x
    change (boostVector 0 (x, R x)).1 = x
    rw [boostVector_zero]
  apply LinearIsometryEquiv.ext
  intro x
  change (boost 0).graphSndEquiv R (((boost 0).graphFstEquiv R).symm x) = R x
  rw [hA]
  change (boostVector 0 (x, R x)).2 = R x
  rw [boostVector_zero]

theorem det_boostGraph_eq_one_or_neg_one (t : ℝ)
    (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    (boostGraph t R).toLinearEquiv.toLinearMap.det = 1 ∨
      (boostGraph t R).toLinearEquiv.toLinearMap.det = -1 := by
  have h : ‖(boostGraph t R).toLinearEquiv.toLinearMap.det‖ = 1 := by
    rw [← LinearMap.normDet_eq_norm_det]
    exact (boostGraph t R).toLinearIsometry.normDet_eq_one
  apply abs_eq_abs.mp
  simpa only [Real.norm_eq_abs, abs_one] using h

theorem det_boostGraph (t : ℝ) (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    (boostGraph t R).toLinearEquiv.toLinearMap.det = R.toLinearEquiv.toLinearMap.det := by
  let d : ℝ → ℝ := fun s => (boostGraph s R).toLinearEquiv.toLinearMap.det
  have hd : Continuous d := continuous_det_boostGraph R
  have hcases (s : ℝ) : d s = 1 ∨ d s = -1 := det_boostGraph_eq_one_or_neg_one s R
  have hne (s : ℝ) : d s ≠ 0 := by
    rcases hcases s with hs | hs <;> rw [hs] <;> norm_num
  have heq : d t = d 0 := by
    rcases hcases t with ht | ht <;> rcases hcases 0 with h0 | h0
    · exact ht.trans h0.symm
    · obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hd
        (show (0 : ℝ) ∈ Set.Icc (d 0) (d t) by rw [h0, ht]; constructor <;> norm_num)
      exact (hne s hs).elim
    · obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hd
        (show (0 : ℝ) ∈ Set.Icc (d t) (d 0) by rw [ht, h0]; constructor <;> norm_num)
      exact (hne s hs).elim
    · exact ht.trans h0.symm
  simpa only [d, boostGraph_zero] using heq

def sphereGraph (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) : Set (BlochSphere × BlochSphere) :=
  pairSphereEquiv ⁻¹' R.sphereGraph

theorem boostEquiv_image_sphereGraph (t : ℝ)
    (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    boostEquiv t '' sphereGraph R = sphereGraph (boostGraph t R) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := (boost t).mapSphere_mem_graphTransform R hp
    simpa only [sphereGraph, Set.mem_preimage, boostEquiv, Equiv.trans_apply,
      Equiv.apply_symm_apply, SplitQuadraticIsometry.sphereEquiv, Equiv.coe_fn_mk, boostGraph] using! h
  · intro hq
    refine ⟨(boostEquiv t).symm q, ?_, (boostEquiv t).apply_symm_apply q⟩
    have h := (boost t).symm_mapSphere_mem_sphereGraph R hq
    simpa only [sphereGraph, Set.mem_preimage, boostEquiv, Equiv.symm_trans,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      SplitQuadraticIsometry.sphereEquiv, Equiv.coe_fn_symm_mk] using! h

/-- A whole determinant-one graph is transported to a determinant-one graph. -/
theorem exists_rotationGraph_image (t : ℝ) (R : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) :
    ∃ R' : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace,
      R'.toLinearEquiv.toLinearMap.det = 1 ∧
      boostEquiv t '' sphereGraph R = sphereGraph R' := by
  exact ⟨boostGraph t R, (det_boostGraph t R).trans hR, boostEquiv_image_sphereGraph t R⟩

end Projectivization.BlochSphere
