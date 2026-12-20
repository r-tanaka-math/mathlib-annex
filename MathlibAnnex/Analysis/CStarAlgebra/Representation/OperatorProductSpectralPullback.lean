/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectralBounds
import MathlibAnnex.Analysis.InnerProductSpace.FunctionalCalculusKernel

/-!
# Continuous pullback of the actual closed spectral projections

`componentCFC` is the bounded family of the coordinate CFC values. Its
construction uses the common norm interval and does not require the
Hilbert fibers to be nonzero. For a selfadjoint family, closed spectral
sets pull back under an arbitrary continuous real scalar function.

The proof compares the actual kernels of two distance functions, using
equality of their zero sets on the same compact spectrum. The empty
preimage case is proved by actual invertibility, rather than treating
`infDist` to the empty set as a nonzero function.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
noncomputable section
open scoped ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- Coordinate functional calculus, bundled by a bound on the one common
norm interval. No nonzero-fiber instance is required. -/
def componentCFC (g : ℝ → ℝ) (hg : Continuous g)
    (X : OperatorBoundedProduct H) : OperatorBoundedProduct H := by
  refine ⟨fun i => cfc g (X i), ?_⟩
  obtain ⟨C, hC⟩ := ((show IsCompact (Set.Icc (-‖X‖) ‖X‖) from isCompact_Icc).image
    hg.norm).bddAbove
  apply memℓp_infty
  refine ⟨max 0 C, ?_⟩
  rintro _ ⟨i, rfl⟩
  apply norm_cfc_le (le_max_left 0 C)
  intro t ht
  exact (hC ⟨t, spectrum_subset_Icc_norm X i ht, rfl⟩).trans (le_max_right 0 C)

@[simp]
theorem componentCFC_apply (g : ℝ → ℝ) (hg : Continuous g)
    (X : OperatorBoundedProduct H) (i : ι) :
    componentCFC g hg X i = cfc g (X i) := rfl

theorem isSelfAdjoint_componentCFC (g : ℝ → ℝ) (hg : Continuous g)
    (X : OperatorBoundedProduct H) (i : ι) :
    IsSelfAdjoint (componentCFC g hg X i) := IsSelfAdjoint.cfc

theorem componentCFC_comp (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    componentCFC f hf (componentCFC g hg X) = componentCFC (f ∘ g) (hf.comp hg) X := by
  apply lp.ext
  funext i
  exact (cfc_comp f g (X i) (hX i) hf.continuousOn hg.continuousOn).symm

/-- Literal value of reflection, including zero fibers. -/
theorem componentCFC_const_sub (r : ℝ) (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    componentCFC (fun t : ℝ => r - t) (by fun_prop) X = r • identity H - X := by
  apply lp.ext
  funext i
  change cfc (fun t : ℝ => r - t) (X i) = r • (1 : H i →L[ℂ] H i) - X i
  rw [cfc_sub (fun _ : ℝ => r) (fun t : ℝ => t) (X i)
    continuousOn_const continuousOn_id, cfc_const r (X i) (hX i),
    cfc_id' ℝ (X i) (hX i), Algebra.algebraMap_eq_smul_one]

theorem componentCFC_neg (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    componentCFC (fun t : ℝ => -t) (by fun_prop) X = -X := by
  apply lp.ext
  funext i
  exact cfc_neg_id (X i) (hX i)

theorem componentCFC_add_const (r : ℝ) (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    componentCFC (fun t : ℝ => t + r) (by fun_prop) X = X + r • identity H := by
  apply lp.ext
  funext i
  change cfc (fun t : ℝ => t + r) (X i) = X i + r • (1 : H i →L[ℂ] H i)
  rw [cfc_add_const r (fun t : ℝ => t) (X i) continuousOn_id (hX i),
    cfc_id' ℝ (X i) (hX i), Algebra.algebraMap_eq_smul_one]

theorem componentCFC_mul_self (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    componentCFC (fun t : ℝ => t * t) (by fun_prop) X = X * X := by
  apply lp.ext
  funext i
  change cfc (fun t : ℝ => t * t) (X i) = X i * X i
  rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) (X i)
    continuousOn_id continuousOn_id, cfc_id' ℝ (X i) (hX i)]

/-- Composition of the actual functional kernels, with the same
coordinate operators and no auxiliary spectral representatives. -/
theorem functionalKernelProjection_componentCFC
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    functionalKernelProjection f (componentCFC g hg X) =
      functionalKernelProjection (f ∘ g) X := by
  apply lp.ext
  funext i
  have heq : cfc f (componentCFC g hg X i) = cfc (f ∘ g) (X i) :=
    (cfc_comp f g (X i) (hX i) hf.continuousOn hg.continuousOn).symm
  have hker := congrArg (fun T : H i →L[ℂ] H i => T.ker) heq
  apply le_antisymm
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      ((isStarProjection_functionalKernelProjection f (componentCFC g hg X)).map
        (coordinateEvaluation i))
      ((isStarProjection_functionalKernelProjection (f ∘ g) X).map
        (coordinateEvaluation i))).mpr
    simpa only [coordinateEvaluation_apply, range_functionalKernelProjection_apply] using hker.le
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      ((isStarProjection_functionalKernelProjection (f ∘ g) X).map
        (coordinateEvaluation i))
      ((isStarProjection_functionalKernelProjection f (componentCFC g hg X)).map
        (coordinateEvaluation i))).mpr
    simpa only [coordinateEvaluation_apply, range_functionalKernelProjection_apply] using hker.ge

/-- The actual projection depends only on the scalar zero set on every
coordinate spectrum. -/
theorem functionalKernelProjection_eq_of_nonneg_of_zero_set_eq
    (X : OperatorBoundedProduct H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ i, ∀ t ∈ spectrum ℝ (X i), 0 ≤ f t)
    (hg0 : ∀ i, ∀ t ∈ spectrum ℝ (X i), 0 ≤ g t)
    (hz : ∀ i, ∀ t ∈ spectrum ℝ (X i), f t = 0 ↔ g t = 0) :
    functionalKernelProjection f X = functionalKernelProjection g X := by
  apply lp.ext
  funext i
  have hk := ContinuousLinearMap.ker_cfc_eq_of_nonneg_of_zero_set_eq
    (X i) hf hg (hf0 i) (hg0 i) (hz i)
  apply le_antisymm
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      ((isStarProjection_functionalKernelProjection f X).map (coordinateEvaluation i))
      ((isStarProjection_functionalKernelProjection g X).map (coordinateEvaluation i))).mpr
    simpa only [coordinateEvaluation_apply, range_functionalKernelProjection_apply] using hk.le
  · apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      ((isStarProjection_functionalKernelProjection g X).map (coordinateEvaluation i))
      ((isStarProjection_functionalKernelProjection f X).map (coordinateEvaluation i))).mpr
    simpa only [coordinateEvaluation_apply, range_functionalKernelProjection_apply] using hk.ge

/-- Closed spectral sets pull back along the actual continuous coordinate
functional calculus. Empty sets and empty inverse images are retained. -/
theorem closedSpectralProjection_componentCFC
    (g : ℝ → ℝ) (hg : Continuous g) (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection (componentCFC g hg X) F =
      closedSpectralProjection X (g ⁻¹' F) := by
  by_cases hFne : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection _ hFne,
      functionalKernelProjection_componentCFC _ g (Metric.continuous_infDist_pt F) hg X hX]
    by_cases hGne : (g ⁻¹' F).Nonempty
    · rw [closedSpectralProjection_eq_functionalKernelProjection X hGne]
      apply functionalKernelProjection_eq_of_nonneg_of_zero_set_eq X
        ((Metric.continuous_infDist_pt F).comp hg)
        (Metric.continuous_infDist_pt (g ⁻¹' F))
      · intro i t ht
        exact Metric.infDist_nonneg
      · intro i t ht
        exact Metric.infDist_nonneg
      · intro i t ht
        change Metric.infDist (g t) F = 0 ↔ Metric.infDist t (g ⁻¹' F) = 0
        rw [← hF.mem_iff_infDist_zero hFne,
          ← (hF.preimage hg).mem_iff_infDist_zero hGne]
        rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp hGne, closedSpectralProjection_empty]
      apply functionalKernelProjection_eq_zero_of_isUnit
      intro i
      apply (isUnit_cfc_iff ((fun t => Metric.infDist t F) ∘ g) (X i)
        ((Metric.continuous_infDist_pt F).comp hg).continuousOn (hX i)).mpr
      intro t ht hzero
      exact hGne ⟨t, (hF.mem_iff_infDist_zero hFne).mpr hzero⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hFne]
    simp only [Set.preimage_empty, closedSpectralProjection_empty]

theorem closedSpectralProjection_const_sub
    (r : ℝ) (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection (r • identity H - X) F =
      closedSpectralProjection X ((fun t : ℝ => r - t) ⁻¹' F) := by
  rw [← componentCFC_const_sub r X hX]
  exact closedSpectralProjection_componentCFC _ (by fun_prop) X hX hF

theorem closedSpectralProjection_neg
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection (-X) F =
      closedSpectralProjection X ((fun t : ℝ => -t) ⁻¹' F) := by
  rw [← componentCFC_neg X hX]
  exact closedSpectralProjection_componentCFC _ (by fun_prop) X hX hF

theorem closedSpectralProjection_add_const
    (r : ℝ) (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection (X + r • identity H) F =
      closedSpectralProjection X ((fun t : ℝ => t + r) ⁻¹' F) := by
  rw [← componentCFC_add_const r X hX]
  exact closedSpectralProjection_componentCFC _ (by fun_prop) X hX hF

theorem closedSpectralProjection_mul_self
    (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i))
    {F : Set ℝ} (hF : IsClosed F) :
    closedSpectralProjection (X * X) F =
      closedSpectralProjection X ((fun t : ℝ => t * t) ⁻¹' F) := by
  rw [← componentCFC_mul_self X hX]
  exact closedSpectralProjection_componentCFC _ (by fun_prop) X hX hF

/-- The reflected lower cut is the original upper cut, on the nose. -/
theorem closedSpectralProjection_const_sub_Iic
    (r t : ℝ) (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    closedSpectralProjection (r • identity H - X) (Set.Iic t) =
      closedSpectralProjection X (Set.Ici (r - t)) := by
  rw [closedSpectralProjection_const_sub r X hX isClosed_Iic]
  congr 1
  ext s
  change r - s ≤ t ↔ r - t ≤ s
  constructor <;> intro hs <;> linarith

theorem closedSpectralProjection_const_sub_Ici
    (r t : ℝ) (X : OperatorBoundedProduct H) (hX : ∀ i, IsSelfAdjoint (X i)) :
    closedSpectralProjection (r • identity H - X) (Set.Ici t) =
      closedSpectralProjection X (Set.Iic (r - t)) := by
  rw [closedSpectralProjection_const_sub r X hX isClosed_Ici]
  congr 1
  ext s
  change t ≤ r - s ↔ s ≤ r - t
  constructor <;> intro hs <;> linarith

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
