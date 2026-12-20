/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralBounds
import MathlibAnnex.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.HalfLineDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Right continuity of actual half-line spectral projection order

Membership in all strictly larger half-line kernels implies membership
in the endpoint kernel. This follows from the norm continuity of the
actual distance calculus as the scalar endpoint decreases, and not from
any assumed countable spectral resolution. Coordinate order therefore
detects the lower projection at a right endpoint.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ENNReal

namespace ContinuousLinearMap

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector in every strictly larger actual half-line kernel lies in
the endpoint kernel. The operator may have arbitrary spectrum. -/
theorem cfc_infDist_Iic_apply_eq_zero_of_forall_gt
    (T : H →L[ℂ] H) (t : ℝ) (xi : H)
    (hxi : ∀ s : ℝ, t < s → cfc (fun x : ℝ => Metric.infDist x (Iic s)) T xi = 0) :
    cfc (fun x : ℝ => Metric.infDist x (Iic t)) T xi = 0 := by
  have hbound : ∀ n : ℕ,
      ‖cfc (fun x : ℝ => Metric.infDist x (Iic t)) T xi‖ ≤
        ((2 : ℝ)⁻¹) ^ n * ‖xi‖ := by
    intro n
    let d : ℝ := ((2 : ℝ)⁻¹) ^ n
    have hd : 0 < d := by dsimp [d]; positivity
    have hz := hxi (t + d) (lt_add_of_pos_right t hd)
    have hdist : |t - (t + d)| = d := by
      rw [show t - (t + d) = -d by ring, abs_neg, abs_of_pos hd]
    calc
      ‖cfc (fun x : ℝ => Metric.infDist x (Iic t)) T xi‖ =
          ‖(cfc (fun x : ℝ => Metric.infDist x (Iic t)) T -
            cfc (fun x : ℝ => Metric.infDist x (Iic (t + d))) T) xi‖ := by
        rw [ContinuousLinearMap.sub_apply, hz, sub_zero]
      _ ≤ ‖cfc (fun x : ℝ => Metric.infDist x (Iic t)) T -
          cfc (fun x : ℝ => Metric.infDist x (Iic (t + d))) T‖ * ‖xi‖ :=
        (cfc (fun x : ℝ => Metric.infDist x (Iic t)) T -
          cfc (fun x : ℝ => Metric.infDist x (Iic (t + d))) T).le_opNorm xi
      _ ≤ d * ‖xi‖ := mul_le_mul_of_nonneg_right
        ((CFC.norm_cfc_infDist_Iic_sub_le T t (t + d)).trans_eq hdist) (norm_nonneg xi)
  have ht : Tendsto (fun _ : ℕ => ‖cfc (fun x : ℝ => Metric.infDist x (Iic t)) T xi‖)
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun n => norm_nonneg _
    · exact Filter.Eventually.of_forall hbound
    · simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
          (show (2 : ℝ)⁻¹ < 1 by norm_num)).mul_const ‖xi‖
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

end ContinuousLinearMap

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

theorem range_closedSpectralProjection_Iic_apply
    (X : OperatorBoundedProduct H) (t : ℝ) (i : ι) :
    (closedSpectralProjection X (Iic t) i).range =
      (cfc (fun x : ℝ => Metric.infDist x (Iic t)) (X i)).ker := by
  rw [closedSpectralProjection_eq_functionalKernelProjection X (F := Iic t) ⟨t, Set.mem_Iic.mpr le_rfl⟩,
    range_functionalKernelProjection_apply]

/-- The actual endpoint projection is the greatest projection below
all strictly larger cuts, stated without adding a product-lattice carrier. -/
theorem forall_le_closedSpectralProjection_Iic_of_forall_gt
    (X P : OperatorBoundedProduct H) (hP : IsStarProjection P) (t : ℝ)
    (h : ∀ s : ℝ, t < s → ∀ i, P i ≤ closedSpectralProjection X (Iic s) i) :
    ∀ i, P i ≤ closedSpectralProjection X (Iic t) i := by
  intro i
  apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
    (hP.map (coordinateEvaluation i))
    ((isStarProjection_closedSpectralProjection X (Iic t)).map (coordinateEvaluation i))).mpr
  simp only [coordinateEvaluation_apply, range_closedSpectralProjection_Iic_apply]
  intro xi hxi
  apply ContinuousLinearMap.cfc_infDist_Iic_apply_eq_zero_of_forall_gt (X i) t xi
  intro s hs
  have hr := (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
    (hP.map (coordinateEvaluation i))
    ((isStarProjection_closedSpectralProjection X (Iic s)).map (coordinateEvaluation i))).mp (h s hs i)
  simp only [coordinateEvaluation_apply, range_closedSpectralProjection_Iic_apply] at hr
  exact hr hxi

theorem forall_le_closedSpectralProjection_Iic_iff_forall_gt
    (X P : OperatorBoundedProduct H) (hP : IsStarProjection P) (t : ℝ) :
    (∀ i, P i ≤ closedSpectralProjection X (Iic t) i) ↔
      ∀ s : ℝ, t < s → ∀ i, P i ≤ closedSpectralProjection X (Iic s) i := by
  constructor
  · intro h s hs i
    exact (h i).trans (closedSpectralProjection_mono X (fun x hx => hx.trans hs.le) i)
  · exact forall_le_closedSpectralProjection_Iic_of_forall_gt X P hP t

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
