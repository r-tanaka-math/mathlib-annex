/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.PositiveKernel
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Actual kernel projections for finite real spectra

Lagrange interpolation proves continuity on a spectrum contained in a
displayed finite set. The ordinary continuous functional calculus then
applies to indicator functions on that finite spectrum. Its zero-set
indicator has exactly the kernel range of the original calculus value.

The finite set is explicit and can be empty when the operator algebra is
zero. No eigenbasis, finite-dimensional Hilbert hypothesis, or Borel
calculus is used.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An arbitrary real function is continuous on the actual spectrum
when that spectrum lies in the displayed finite set. -/
theorem continuousOn_spectrum_of_subset_finset
    (T : H →L[ℂ] H) (s : Finset ℝ) (hs : spectrum ℝ T ⊆ (s : Set ℝ))
    (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) := by
  classical
  let p : Polynomial ℝ := Lagrange.interpolate s id f
  apply p.continuous.continuousOn.congr
  intro t ht
  exact (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs ht)).symm

open scoped Classical

/-- A finite-spectrum real indicator gives an actual orthogonal projection. -/
theorem isStarProjection_cfc_indicator_of_spectrum_subset_finset
    (T : H →L[ℂ] H) (s : Finset ℝ) (hs : spectrum ℝ T ⊆ (s : Set ℝ))
    (F : Set ℝ) :
    IsStarProjection (cfc (fun t : ℝ => if t ∈ F then 1 else 0) T) := by
  classical
  let f : ℝ → ℝ := fun t => if t ∈ F then 1 else 0
  have hf := continuousOn_spectrum_of_subset_finset T s hs f
  constructor
  · change cfc f T * cfc f T = cfc f T
    rw [← cfc_mul f f T hf hf]
    apply cfc_congr
    intro t ht
    by_cases h : t ∈ F <;> simp only [f, h, if_true, if_false, one_mul, zero_mul]
  · exact IsSelfAdjoint.cfc

/-- The range of the finite-spectrum zero indicator is the actual
continuous-linear-map kernel of the displayed calculus value. -/
theorem range_cfc_zeroIndicator_of_spectrum_subset_finset
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (s : Finset ℝ) (hs : spectrum ℝ T ⊆ (s : Set ℝ)) (f : ℝ → ℝ) :
    (cfc (fun t : ℝ => if f t = 0 then 1 else 0) T).range = (cfc f T).ker := by
  classical
  let p : ℝ → ℝ := fun t => if f t = 0 then 1 else 0
  let g : ℝ → ℝ := fun t => (f t)⁻¹
  let P := cfc p T
  let D := cfc f T
  have hcont (k : ℝ → ℝ) := continuousOn_spectrum_of_subset_finset T s hs k
  have hDP : D * P = 0 := by
    change cfc f T * cfc p T = 0
    rw [← cfc_mul f p T (hcont f) (hcont p)]
    calc
      cfc (fun t => f t * p t) T = cfc (fun _ : ℝ => 0) T := by
        apply cfc_congr
        intro t ht
        by_cases hf : f t = 0 <;> simp only [p, hf, if_true, if_false, zero_mul, mul_zero]
      _ = 0 := cfc_const_zero ℝ T
  have hgD : cfc g T * D = 1 - P := by
    change cfc g T * cfc f T = 1 - cfc p T
    calc
      cfc g T * cfc f T = cfc (fun t => g t * f t) T :=
        (cfc_mul g f T (hcont g) (hcont f)).symm
      _ = cfc (fun t : ℝ => 1 - p t) T := by
        apply cfc_congr
        intro t ht
        by_cases hf : f t = 0
        · simp only [g, p, hf, if_true, inv_zero, mul_zero, sub_self]
        · simp only [g, p, hf, if_false, inv_mul_cancel₀ hf, sub_zero]
      _ = 1 - cfc p T := by
        rw [cfc_sub (fun _ : ℝ => 1) p T continuousOn_const (hcont p),
          cfc_const_one ℝ T hT]
  change P.range = D.ker
  apply le_antisymm
  · rintro xi ⟨eta, rfl⟩
    exact congrArg (fun S : H →L[ℂ] H => S eta) hDP
  · intro xi hxi
    have he := congrArg (fun S : H →L[ℂ] H => S xi) hgD
    change D xi = 0 at hxi
    have hz : xi - P xi = 0 := by
      change cfc g T (D xi) = xi - P xi at he
      simpa only [hxi, map_zero] using he.symm
    exact ⟨xi, (sub_eq_zero.mp hz).symm⟩

/-- The continuous functional calculus on the displayed finite spectrum
is the actual weighted sum of its singleton indicator values. -/
theorem cfc_eq_sum_smul_singletonIndicator_of_spectrum_subset_finset
    (T : H →L[ℂ] H) (s : Finset ℝ) (hs : spectrum ℝ T ⊆ (s : Set ℝ))
    (f : ℝ → ℝ) :
    cfc f T = ∑ r ∈ s, f r • cfc (fun t : ℝ => if t = r then 1 else 0) T := by
  classical
  let g : ℝ → ℝ → ℝ := fun r t => f r * (if t = r then 1 else 0)
  calc
    cfc f T = cfc (∑ r ∈ s, g r) T := by
      apply cfc_congr
      intro t ht
      simp only [Finset.sum_apply]
      change f t = ∑ r ∈ s, f r * (if t = r then 1 else 0)
      rw [Finset.sum_eq_single t]
      · simp only [if_true, mul_one]
      · intro r hr hrt
        simp only [hrt.symm, if_false, mul_zero]
      · intro hts
        exact (hts (hs ht)).elim
    _ = ∑ r ∈ s, cfc (g r) T :=
      cfc_sum g T s fun r _ => continuousOn_spectrum_of_subset_finset T s hs (g r)
    _ = ∑ r ∈ s, f r • cfc (fun t : ℝ => if t = r then 1 else 0) T := by
      apply Finset.sum_congr rfl
      intro r hr
      exact cfc_const_mul (f r) (fun t : ℝ => if t = r then 1 else 0) T
        (continuousOn_spectrum_of_subset_finset T s hs _)

end ContinuousLinearMap
