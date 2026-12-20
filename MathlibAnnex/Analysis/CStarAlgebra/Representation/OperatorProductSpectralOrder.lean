/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductProjection
import MathlibAnnex.Analysis.InnerProductSpace.PositiveKernel

/-!
# Order and complement laws for actual kernel spectral projections

Projection order is the usual coordinate operator order. The kernel of
an actual projection is its literal complementary projection. Positive
operator order gives kernel antitonicity, and the actual distance-CFC
definition of closed spectral projections is monotone in its real set.

These results apply to empty index families and zero Hilbert fibers.
The spectral-set empty case remains zero, whereas the kernel projection
of the zero operator is the identity family.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The explicit identity is a projection even when a standard unital
`lp` instance would require nonzero fibers. -/
theorem isStarProjection_identity : IsStarProjection (identity H) := by
  apply (isStarProjection_iff_forall _).mpr
  intro i
  exact IsStarProjection.one _

/-- The same explicit identity defines the actual complementary family. -/
theorem isStarProjection_identity_sub {P : OperatorBoundedProduct H}
    (hP : IsStarProjection P) : IsStarProjection (identity H - P) := by
  apply (isStarProjection_iff_forall _).mpr
  intro i
  exact (hP.map (coordinateEvaluation i)).one_sub

/-- The kernel projection of an actual projection is its literal
complement. No separate inverse or support representative is chosen. -/
theorem kernelProjection_eq_identity_sub {P : OperatorBoundedProduct H}
    (hP : IsStarProjection P) : kernelProjection P = identity H - P := by
  have hQ := isStarProjection_identity_sub hP
  have hPQ : P * (identity H - P) = 0 := by
    rw [mul_sub, mul_identity, hP.isIdempotentElem.eq, sub_self]
  have hQle := (projection_le_kernelProjection_iff P (identity H - P) hQ).mpr hPQ
  have hQK : (identity H - P) * kernelProjection P = kernelProjection P := by
    rw [sub_mul, identity_mul, mul_kernelProjection, sub_zero]
  apply lp.ext
  funext i
  apply le_antisymm
  · apply (((isStarProjection_kernelProjection P).map (coordinateEvaluation i)).le_iff_mul_eq_right (hQ.map (coordinateEvaluation i))).mpr
    exact congrArg (fun X : OperatorBoundedProduct H => X i) hQK
  · exact hQle i

@[simp]
theorem kernelProjection_identity : kernelProjection (identity H) = 0 := by
  rw [kernelProjection_eq_identity_sub isStarProjection_identity, sub_self]

/-- Applying the actual kernel construction to a complementary projection
returns the original projection. -/
theorem kernelProjection_identity_sub {P : OperatorBoundedProduct H}
    (hP : IsStarProjection P) : kernelProjection (identity H - P) = P := by
  rw [kernelProjection_eq_identity_sub (isStarProjection_identity_sub hP), sub_sub_cancel]

/-- Kernels are antitone on actual positive coordinate families. -/
theorem kernelProjection_antitone_of_nonneg
    {X Y : OperatorBoundedProduct H} (hX : ∀ i, 0 ≤ X i)
    (hXY : ∀ i, X i ≤ Y i) : ∀ i, kernelProjection Y i ≤ kernelProjection X i := by
  intro i
  rw [ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
    (show IsStarProjection (kernelProjection Y i) from
      (isStarProjection_kernelProjection Y).map (coordinateEvaluation i))
    (show IsStarProjection (kernelProjection X i) from
      (isStarProjection_kernelProjection X).map (coordinateEvaluation i)),
    range_kernelProjection_apply, range_kernelProjection_apply]
  exact ContinuousLinearMap.ker_le_ker_of_nonneg_of_le (hX i) (hXY i)

/-- The same kernel antitonicity for continuous real functional calculus.
Only the scalar order on each actual spectrum is used. -/
theorem functionalKernelProjection_le_of_nonneg_of_le
    (X : OperatorBoundedProduct H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ i, ∀ t ∈ spectrum ℝ (X i), 0 ≤ f t)
    (hfg : ∀ i, ∀ t ∈ spectrum ℝ (X i), f t ≤ g t) :
    ∀ i, functionalKernelProjection g X i ≤ functionalKernelProjection f X i := by
  intro i
  rw [ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
    (show IsStarProjection (functionalKernelProjection g X i) from
      (isStarProjection_functionalKernelProjection g X).map (coordinateEvaluation i))
    (show IsStarProjection (functionalKernelProjection f X i) from
      (isStarProjection_functionalKernelProjection f X).map (coordinateEvaluation i)),
    range_functionalKernelProjection_apply, range_functionalKernelProjection_apply]
  exact ContinuousLinearMap.ker_le_ker_of_nonneg_of_le
    (cfc_nonneg (hf0 i)) (cfc_mono (hfg i) hf.continuousOn hg.continuousOn)

/-- A larger real set has a larger actual closed-set kernel projection.
This includes the explicitly separate empty-set branch. -/
theorem closedSpectralProjection_mono (X : OperatorBoundedProduct H)
    {F G : Set ℝ} (hFG : F ⊆ G) :
    ∀ i, closedSpectralProjection X F i ≤ closedSpectralProjection X G i := by
  by_cases hF : F.Nonempty
  · have hG : G.Nonempty := hF.mono hFG
    rw [closedSpectralProjection_eq_functionalKernelProjection X hF,
      closedSpectralProjection_eq_functionalKernelProjection X hG]
    apply functionalKernelProjection_le_of_nonneg_of_le X
      (Metric.continuous_infDist_pt G) (Metric.continuous_infDist_pt F)
    · intro i t ht
      exact Metric.infDist_nonneg
    · intro i t ht
      exact Metric.infDist_le_infDist_of_subset hFG hF
  · have hFe : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    rw [hFe, closedSpectralProjection_empty]
    intro i
    exact ((isStarProjection_closedSpectralProjection X G).map (coordinateEvaluation i)).nonneg

/-- The zero scalar function has the whole coordinate Hilbert space as
its kernel; it therefore gives the actual identity family. -/
@[simp]
theorem functionalKernelProjection_zero (X : OperatorBoundedProduct H) :
    functionalKernelProjection (fun _ : ℝ => 0) X = identity H := by
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  letI : CompleteSpace (cfc (fun _ : ℝ => 0) (X i)).ker :=
    (cfc (fun _ : ℝ => 0) (X i)).isClosed_ker.completeSpace_coe
  change (cfc (fun _ : ℝ => 0) (X i)).ker.starProjection xi = xi
  apply Submodule.starProjection_eq_self_iff.mpr
  change cfc (0 : ℝ → ℝ) (X i) xi = 0
  simp only [cfc_zero, ContinuousLinearMap.zero_apply]

/-- The whole real line has the identity spectral projection, also for
zero fibers and an empty index family. -/
@[simp]
theorem closedSpectralProjection_univ (X : OperatorBoundedProduct H) :
    closedSpectralProjection X Set.univ = identity H := by
  have hf : (fun t : ℝ => Metric.infDist t Set.univ) = fun _ => 0 := by
    funext t
    exact Metric.infDist_zero_of_mem (Set.mem_univ t)
  rw [closedSpectralProjection_eq_functionalKernelProjection X Set.univ_nonempty,
    hf, functionalKernelProjection_zero]

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
