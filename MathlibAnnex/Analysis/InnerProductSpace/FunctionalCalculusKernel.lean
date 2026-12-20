/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Functional-calculus kernels and their scalar zero sets

On a compact spectrum, a continuous nonnegative function which vanishes
on the zeros of another belongs to the uniform closure of its principal
ideal. The explicit regularized quotient is `g / max δ f`.

Applying continuous functional calculus and the closedness of the
annihilator of a fixed vector proves the kernel inclusion. Thus equal
scalar zero sets give the same actual Hilbert-space kernel; no finite
spectrum or spectral-measure hypothesis is used. The Hilbert space may
be zero.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace CFC

/-- Compactness turns inclusion of scalar zero sets into a uniform
small-value implication. -/
theorem exists_pos_forall_lt_of_zero_set_subset
    {K : Set ℝ} (hK : IsCompact K) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ K, 0 ≤ f t)
    (hz : ∀ t ∈ K, f t = 0 → g t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, f t < δ → g t < ε := by
  let S : Set ℝ := K ∩ {t | ε ≤ g t}
  have hS : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const hg)
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
    have hδ : 0 < f t₀ := by
      by_contra hnot
      have hfzero : f t₀ = 0 := le_antisymm (le_of_not_gt hnot) (hf0 t₀ ht₀.1)
      have hzero := hz t₀ ht₀.1 hfzero
      have hlarge : ε ≤ g t₀ := ht₀.2
      linarith
    refine ⟨f t₀, hδ, ?_⟩
    intro t ht hlt
    by_contra hge
    have hm : f t₀ ≤ f t := hmin ⟨ht, le_of_not_gt hge⟩
    exact (not_lt_of_ge hm) hlt
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht _
    by_contra hge
    exact hne ⟨t, ht, le_of_not_gt hge⟩

/-- An explicit continuous quotient approximates `g` by a multiple of
`f`, uniformly on the compact set on which their zero sets are related. -/
theorem exists_continuous_mul_approx_of_nonneg_of_zero_set_subset
    {K : Set ℝ} (hK : IsCompact K) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ K, 0 ≤ f t) (hg0 : ∀ t ∈ K, 0 ≤ g t)
    (hz : ∀ t ∈ K, f t = 0 → g t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t ∈ K, ‖g t - h t * f t‖ ≤ ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_forall_lt_of_zero_set_subset
    hK hf hg hf0 hz hε
  let h : ℝ → ℝ := fun t => g t / max δ (f t)
  have hh : Continuous h := hg.div (continuous_const.max hf) (fun t =>
    ne_of_gt (lt_of_lt_of_le hδ (le_max_left δ (f t))))
  refine ⟨h, hh, ?_⟩
  intro t ht
  by_cases htf : δ ≤ f t
  · have hfne : f t ≠ 0 := ne_of_gt (hδ.trans_le htf)
    have heq : h t * f t = g t := by
      dsimp only [h]
      rw [max_eq_right htf, div_mul_cancel₀ _ hfne]
    rw [heq, sub_self, norm_zero]
    exact hε.le
  · have htf' : f t < δ := lt_of_not_ge htf
    have hleft : 0 ≤ g t / δ * f t :=
      mul_nonneg (div_nonneg (hg0 t ht) hδ.le) (hf0 t ht)
    have hright : g t / δ * f t ≤ g t := by
      calc
        g t / δ * f t ≤ g t / δ * δ :=
          mul_le_mul_of_nonneg_left htf'.le (div_nonneg (hg0 t ht) hδ.le)
        _ = g t := div_mul_cancel₀ _ hδ.ne'
    have herr : 0 ≤ g t - h t * f t := by
      dsimp only [h]
      rw [max_eq_left htf'.le]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg herr]
    have hle : g t - h t * f t ≤ g t := by
      dsimp only [h]
      rw [max_eq_left htf'.le]
      linarith
    exact hle.trans (hsmall t ht htf').le

end CFC

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual operator value belongs to the norm closure of multiples
of the other functional-calculus value. -/
theorem cfc_mem_closure_range_mul_of_nonneg_of_zero_set_subset
    (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ spectrum ℝ T, 0 ≤ f t)
    (hg0 : ∀ t ∈ spectrum ℝ T, 0 ≤ g t)
    (hz : ∀ t ∈ spectrum ℝ T, f t = 0 → g t = 0) :
    cfc g T ∈ closure (Set.range (fun D : H →L[ℂ] H => D * cfc f T)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h, hh, hbound⟩ :=
    CFC.exists_continuous_mul_approx_of_nonneg_of_zero_set_subset
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T) hf hg hf0 hg0 hz
      (show 0 < ε / 2 by linarith)
  refine ⟨cfc h T * cfc f T, Set.mem_range_self _, ?_⟩
  have hnorm : ‖cfc g T - cfc h T * cfc f T‖ ≤ ε / 2 := by
    rw [← cfc_mul h f T hh.continuousOn hf.continuousOn,
      ← cfc_sub g (fun t => h t * f t) T hg.continuousOn
        (hh.mul hf).continuousOn]
    exact norm_cfc_le (by linarith) hbound
  have hlt : ‖cfc g T - cfc h T * cfc f T‖ < ε := by linarith
  simpa only [dist_eq_norm, norm_sub_rev] using hlt

/-- Scalar zero-set inclusion gives inclusion of the actual CFC kernels.
The closed set used here is the annihilator of the same vector. -/
theorem ker_cfc_le_of_nonneg_of_zero_set_subset
    (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ spectrum ℝ T, 0 ≤ f t)
    (hg0 : ∀ t ∈ spectrum ℝ T, 0 ≤ g t)
    (hz : ∀ t ∈ spectrum ℝ T, f t = 0 → g t = 0) :
    (cfc f T).ker ≤ (cfc g T).ker := by
  intro ξ hξ
  change cfc f T ξ = 0 at hξ
  change cfc g T ξ = 0
  have hclosed : IsClosed {D : H →L[ℂ] H | D ξ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  apply closure_minimal (s := Set.range (fun D : H →L[ℂ] H => D * cfc f T))
    (t := {D : H →L[ℂ] H | D ξ = 0}) ?_ hclosed
    (cfc_mem_closure_range_mul_of_nonneg_of_zero_set_subset T hf hg hf0 hg0 hz)
  rintro _ ⟨D, rfl⟩
  change D (cfc f T ξ) = 0
  rw [hξ, map_zero]

/-- Equal zero sets on the same spectrum give equal actual kernels.
This remains valid for the zero Hilbert space. -/
theorem ker_cfc_eq_of_nonneg_of_zero_set_eq
    (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ spectrum ℝ T, 0 ≤ f t)
    (hg0 : ∀ t ∈ spectrum ℝ T, 0 ≤ g t)
    (hz : ∀ t ∈ spectrum ℝ T, f t = 0 ↔ g t = 0) :
    (cfc f T).ker = (cfc g T).ker := by
  apply le_antisymm
  · exact ker_cfc_le_of_nonneg_of_zero_set_subset T hf hg hf0 hg0
      (fun t ht => (hz t ht).mp)
  · exact ker_cfc_le_of_nonneg_of_zero_set_subset T hg hf hg0 hf0
      (fun t ht => (hz t ht).mpr)

end ContinuousLinearMap
