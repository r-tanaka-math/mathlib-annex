/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralOrder

/-!
# Spectral bounds for actual distance-kernel projections

If a nonempty real set contains every coordinate spectrum, its actual
kernel spectral projection is the identity. A closed set disjoint from
every coordinate spectrum gives zero. In particular, cuts outside the
norm interval are the actual zero or identity families. No spectrum is
assumed finite, and empty index sets and zero Hilbert fibers are allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

local instance spectralBoundKernelComplete
    (f : ℝ → ℝ) (X : OperatorBoundedProduct H) (i : ι) :
    CompleteSpace (cfc f (X i)).ker :=
  (cfc f (X i)).isClosed_ker.completeSpace_coe

/-- Coordinate calculus zero gives the same identity family, including
the case of a zero Hilbert space. -/
theorem functionalKernelProjection_eq_identity_of_cfc_eq_zero
    (f : ℝ → ℝ) (X : OperatorBoundedProduct H)
    (hf : ∀ i, cfc f (X i) = 0) :
    functionalKernelProjection f X = identity H := by
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  change (cfc f (X i)).ker.starProjection xi = xi
  apply Submodule.starProjection_eq_self_iff.mpr
  change cfc f (X i) xi = 0
  rw [hf i, ContinuousLinearMap.zero_apply]

/-- Invertibility of each actual calculus value annihilates its kernel
projection. The inverse is used on the same Hilbert space. -/
theorem functionalKernelProjection_eq_zero_of_isUnit
    (f : ℝ → ℝ) (X : OperatorBoundedProduct H)
    (hf : ∀ i, IsUnit (cfc f (X i))) :
    functionalKernelProjection f X = 0 := by
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  obtain ⟨U, hU⟩ := hf i
  have hk : cfc f (X i) ((cfc f (X i)).ker.starProjection xi) = 0 :=
    (cfc f (X i)).ker.starProjection_apply_mem xi
  have hi := congrArg (fun eta : H i => (↑U⁻¹ : H i →L[ℂ] H i) eta) hk
  change (cfc f (X i)).ker.starProjection xi = 0
  simpa only [← hU, ← ContinuousLinearMap.mul_apply, ← mul_assoc, Units.inv_mul, one_mul,
    ContinuousLinearMap.one_apply, map_zero] using hi

/-- A nonempty set containing the full real spectra has identity as its
actual distance-kernel projection. Closedness of the set is unnecessary. -/
theorem closedSpectralProjection_eq_identity_of_spectrum_subset
    (X : OperatorBoundedProduct H) {F : Set ℝ} (hne : F.Nonempty)
    (hF : ∀ i, spectrum ℝ (X i) ⊆ F) :
    closedSpectralProjection X F = identity H := by
  rw [closedSpectralProjection_eq_functionalKernelProjection X hne]
  apply functionalKernelProjection_eq_identity_of_cfc_eq_zero
  intro i
  calc
    cfc (fun t : ℝ => Metric.infDist t F) (X i) = cfc (fun _ : ℝ => 0) (X i) :=
      cfc_congr fun t ht => Metric.infDist_zero_of_mem (hF i ht)
    _ = 0 := by simp only [cfc_const_zero]

/-- A closed set disjoint from each actual spectrum gives zero. This
uses invertibility of its distance calculus, rather than an extra
faithfulness premise or an indicator discontinuity assertion. -/
theorem closedSpectralProjection_eq_zero_of_disjoint_spectrum
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {F : Set ℝ} (hF : IsClosed F)
    (hdis : ∀ i, Disjoint (spectrum ℝ (X i)) F) :
    closedSpectralProjection X F = 0 := by
  by_cases hne : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection X hne]
    apply functionalKernelProjection_eq_zero_of_isUnit
    intro i
    apply (isUnit_cfc_iff (fun t : ℝ => Metric.infDist t F) (X i)
      (Metric.continuous_infDist_pt F).continuousOn (hX i)).mpr
    intro t ht hzero
    exact Set.disjoint_left.mp (hdis i) ht ((hF.mem_iff_infDist_zero hne).mpr hzero)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, closedSpectralProjection_empty]

/-- Every actual real coordinate spectrum lies in the norm interval
of the one bounded family. -/
theorem spectrum_subset_Icc_norm (X : OperatorBoundedProduct H) (i : ι) :
    spectrum ℝ (X i) ⊆ Set.Icc (-‖X‖) ‖X‖ := by
  intro t ht
  have h : ‖t‖ ≤ ‖X‖ :=
    (quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ (X i) ht)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero X i)
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)

/-- A cut at or above the family norm is the same explicit identity. -/
theorem closedSpectralProjection_Iic_eq_identity
    (X : OperatorBoundedProduct H) {t : ℝ} (ht : ‖X‖ ≤ t) :
    closedSpectralProjection X (Set.Iic t) = identity H := by
  apply closedSpectralProjection_eq_identity_of_spectrum_subset X (F := Set.Iic t) ⟨t, Set.mem_Iic.mpr le_rfl⟩
  intro i r hr
  exact ((spectrum_subset_Icc_norm X i hr).2).trans ht

/-- A strict cut below the negative norm is zero, including when the
family norm is zero. No boundary endpoint is silently discarded. -/
theorem closedSpectralProjection_Iic_eq_zero
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {t : ℝ} (ht : t < -‖X‖) :
    closedSpectralProjection X (Set.Iic t) = 0 := by
  apply closedSpectralProjection_eq_zero_of_disjoint_spectrum X hX isClosed_Iic
  intro i
  apply Set.disjoint_left.mpr
  intro r hr hrt
  exact (not_le_of_gt (ht.trans_le (spectrum_subset_Icc_norm X i hr).1)) hrt

/-- The upper-ray counterparts retain the opposite endpoint convention. -/
theorem closedSpectralProjection_Ici_eq_identity
    (X : OperatorBoundedProduct H) {t : ℝ} (ht : t ≤ -‖X‖) :
    closedSpectralProjection X (Set.Ici t) = identity H := by
  apply closedSpectralProjection_eq_identity_of_spectrum_subset X (F := Set.Ici t) ⟨t, Set.mem_Ici.mpr le_rfl⟩
  intro i r hr
  exact ht.trans (spectrum_subset_Icc_norm X i hr).1

theorem closedSpectralProjection_Ici_eq_zero
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {t : ℝ} (ht : ‖X‖ < t) :
    closedSpectralProjection X (Set.Ici t) = 0 := by
  apply closedSpectralProjection_eq_zero_of_disjoint_spectrum X hX isClosed_Ici
  intro i
  apply Set.disjoint_left.mpr
  intro r hr htr
  exact (not_le_of_gt ((spectrum_subset_Icc_norm X i hr).2.trans_lt ht)) htr

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
