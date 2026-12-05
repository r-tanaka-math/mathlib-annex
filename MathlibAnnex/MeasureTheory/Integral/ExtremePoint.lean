/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extreme integral averages are almost everywhere constant

The finite-measure average theorem applies the existing measurable splitting
lemma. The two normalized conditional averages lie in the same closed convex
set, and their open segment contains the original average. Extremality forces
the two averages to coincide, contradicting the nonconstant alternative.
No strict convexity of the set or of the norm is assumed.

`MeasureTheory.average` is defined using the ENNReal normalization
`(μ Set.univ)⁻¹ • μ`. The conclusion below is with respect to the original μ.
For μ = volume.restrict C this avoids changing the carrier measure downstream.
Source candidate only: elaboration and compilation have not been run.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Convex

/-- A finite-measure average that is extreme in a closed convex set forces
the original integrable function to be almost everywhere constant. -/
theorem MathlibAnnex.ae_eq_const_of_average_mem_extremePoints
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {K : Set E} (hKc : IsClosed K) (hKv : Convex ℝ K)
    {f : Ω → E} (hfi : Integrable f μ)
    (hfK : ∀ᵐ x ∂μ, f x ∈ K)
    (hext : (⨍ x, f x ∂μ) ∈ K.extremePoints ℝ) :
    f =ᵐ[μ] fun _ => ⨍ x, f x ∂μ := by
  rcases ae_eq_const_or_exists_average_ne_compl hfi with
    hconst | ⟨s, hsm, hs0, hsc0, hne⟩
  · filter_upwards [hconst] with x hx
    exact hx
  · have hsK : (⨍ x in s, f x ∂μ) ∈ K :=
      hKv.set_average_mem hKc hs0 (by finiteness)
        (ae_restrict_of_ae hfK) hfi.integrableOn
    have hscK : (⨍ x in sᶜ, f x ∂μ) ∈ K :=
      hKv.set_average_mem hKc hsc0 (by finiteness)
        (ae_restrict_of_ae hfK) hfi.integrableOn
    have hsegment :=
      average_mem_openSegment_compl_self hsm.nullMeasurableSet hs0 hsc0 hfi
    have heq := (mem_extremePoints.mp hext).2 _ hsK _ hscK hsegment
    exact (hne (heq.1.trans heq.2.symm)).elim

/-- Set-average form. The conclusion uses the unnormalized restriction of μ;
only finiteness of the measure of the set is required. -/
theorem MathlibAnnex.ae_eq_const_of_setAverage_mem_extremePoints
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {s : Set Ω} (hfinite : μ s ≠ ∞)
    {K : Set E} (hKc : IsClosed K) (hKv : Convex ℝ K)
    {f : Ω → E} (hfi : IntegrableOn f s μ)
    (hfK : ∀ᵐ x ∂μ.restrict s, f x ∈ K)
    (hext : (⨍ x in s, f x ∂μ) ∈ K.extremePoints ℝ) :
    f =ᵐ[μ.restrict s] fun _ => ⨍ x in s, f x ∂μ := by
  letI : Fact (μ s < ∞) := ⟨hfinite.lt_top⟩
  exact MathlibAnnex.ae_eq_const_of_average_mem_extremePoints hKc hKv hfi hfK hext

/-- Probability-space form of the extreme-average theorem. -/
theorem MathlibAnnex.ae_eq_const_of_integral_mem_extremePoints
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {f : Ω → E} (hfi : MeasureTheory.Integrable f μ)
    (hfK : ∀ᵐ x ∂μ, f x ∈ K)
    (hext : (∫ x, f x ∂μ) ∈ K.extremePoints ℝ) :
    f =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  have havg : (⨍ x, f x ∂μ) ∈ K.extremePoints ℝ := by
    simpa only [average_eq_integral] using hext
  simpa only [average_eq_integral] using
    MathlibAnnex.ae_eq_const_of_average_mem_extremePoints
      hKc.isClosed hKv hfi hfK havg
