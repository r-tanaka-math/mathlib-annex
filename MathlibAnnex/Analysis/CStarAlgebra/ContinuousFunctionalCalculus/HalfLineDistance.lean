/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.Linarith

/-!
# Half-line distance calculus

The actual real distance to a lower half-line is the positive part of
the shifted variable. Its continuous functional calculus is therefore
the positive part of the same shifted self-adjoint element.
-/

set_option autoImplicit false
noncomputable section

namespace Metric

theorem infDist_Iic_eq_posPart (x t : ℝ) :
    infDist x (Set.Iic t) = (x - t)⁺ := by
  by_cases hxt : x ≤ t
  · rw [infDist_zero_of_mem (show x ∈ Set.Iic t from hxt), _root_.posPart_def,
      max_eq_right (sub_nonpos.mpr hxt)]
  · have htx : t < x := lt_of_not_ge hxt
    rw [_root_.posPart_def, max_eq_left (sub_nonneg.mpr htx.le)]
    apply le_antisymm
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htx.le)] using
        infDist_le_dist_of_mem (x := x) (show t ∈ Set.Iic t from Set.self_mem_Iic)
    · apply (le_infDist (show (Set.Iic t).Nonempty from ⟨t, Set.self_mem_Iic⟩)).mpr
      intro y hy
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy.trans htx.le))]
      exact sub_le_sub_left hy x

theorem infDist_Ici_eq_negPart (x t : ℝ) :
    infDist x (Set.Ici t) = (x - t)⁻ := by
  by_cases htx : t ≤ x
  · rw [infDist_zero_of_mem (show x ∈ Set.Ici t from htx), _root_.negPart_def,
      max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr htx))]
  · have hxt : x < t := lt_of_not_ge htx
    rw [_root_.negPart_def, max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr hxt.le))]
    apply le_antisymm
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxt.le)] using
        infDist_le_dist_of_mem (x := x) (show t ∈ Set.Ici t from Set.self_mem_Ici)
    · apply (le_infDist (show (Set.Ici t).Nonempty from ⟨t, Set.self_mem_Ici⟩)).mpr
      intro y hy
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hxt.le.trans hy))]
      change t ≤ y at hy
      linarith

end Metric

namespace Real

/-- Moving the endpoint of a half-line changes its scalar distance by
at most the endpoint displacement. -/
theorem abs_posPart_shift_sub_le (x s t : ℝ) :
    |(x - s)⁺ - (x - t)⁺| ≤ |s - t| := by
  rw [_root_.posPart_def, _root_.posPart_def]
  have habs : 0 ≤ |s - t| := abs_nonneg _
  have hst : s - t ≤ |s - t| := le_abs_self _
  have hts : t - s ≤ |s - t| := by linarith [neg_le_abs (s - t)]
  have hleft : max (x - s) 0 ≤ max (x - t) 0 + |s - t| := by
    apply max_le
    · linarith [le_max_left (x - t) 0]
    · exact add_nonneg (le_max_right (x - t) 0) habs
  have hright : max (x - t) 0 ≤ max (x - s) 0 + |s - t| := by
    apply max_le
    · linarith [le_max_left (x - s) 0]
    · exact add_nonneg (le_max_right (x - s) 0) habs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Real

namespace CFC

universe u
variable {A : Type u} [CStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The actual distance calculus used in the spectral kernel definition
agrees with the positive part of the same shifted element. -/
theorem cfc_infDist_Iic (a : A) (ha : IsSelfAdjoint a) (t : ℝ) :
    cfc (fun x : ℝ => Metric.infDist x (Set.Iic t)) a = (a - t • 1)⁺ := by
  have hshift : cfc (fun x : ℝ => x - t) a = a - t • 1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => t) a,
      cfc_id' ℝ a ha, cfc_const t a ha, Algebra.algebraMap_eq_smul_one]
  rw [CFC.posPart_def, cfcₙ_eq_cfc, ← hshift, ← cfc_comp (·⁺ : ℝ → ℝ)
    (fun x : ℝ => x - t) a ha]
  exact cfc_congr fun x _ => Metric.infDist_Iic_eq_posPart x t

theorem cfc_infDist_Ici (a : A) (ha : IsSelfAdjoint a) (t : ℝ) :
    cfc (fun x : ℝ => Metric.infDist x (Set.Ici t)) a = (a - t • 1)⁻ := by
  have hshift : cfc (fun x : ℝ => x - t) a = a - t • 1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => t) a,
      cfc_id' ℝ a ha, cfc_const t a ha, Algebra.algebraMap_eq_smul_one]
  rw [CFC.negPart_def, cfcₙ_eq_cfc, ← hshift, ← cfc_comp (·⁻ : ℝ → ℝ)
    (fun x : ℝ => x - t) a ha]
  exact cfc_congr fun x _ => Metric.infDist_Ici_eq_negPart x t

/-- Both calculus values are taken at the same actual element. This
uniform estimate varies the endpoint, not the operator. -/
theorem norm_cfc_infDist_Iic_sub_le (a : A) (s t : ℝ) :
    ‖cfc (fun x : ℝ => Metric.infDist x (Set.Iic s)) a -
      cfc (fun x : ℝ => Metric.infDist x (Set.Iic t)) a‖ ≤ |s - t| := by
  rw [← cfc_sub (fun x : ℝ => Metric.infDist x (Set.Iic s))
    (fun x : ℝ => Metric.infDist x (Set.Iic t)) a
    (Metric.continuous_infDist_pt _).continuousOn (Metric.continuous_infDist_pt _).continuousOn]
  apply norm_cfc_le (abs_nonneg _)
  intro x hx
  simpa only [Real.norm_eq_abs, Metric.infDist_Iic_eq_posPart] using
    Real.abs_posPart_shift_sub_le x s t

end CFC
