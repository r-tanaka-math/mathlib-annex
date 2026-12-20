/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.KernelApproximation
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductKernelProjection

/-!
# One bounded kernel approximation on every Hilbert coordinate

The same explicit scalar function and natural-number index are used in
every coordinate. The bound one is uniform over all coordinates, including
an empty index family and zero Hilbert fibers. Coordinate strong convergence
is to the already defined actual `kernelProjection`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ENNReal

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- The actual family of simultaneous continuous-calculus approximants. -/
def kernelApproximation (X : OperatorBoundedProduct H) (n : ℕ) :
    OperatorBoundedProduct H :=
  ⟨fun i => ContinuousLinearMap.kernelApproximation (X i) n,
    memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      exact ContinuousLinearMap.norm_kernelApproximation_le_one (X i) n⟩⟩

@[simp]
theorem kernelApproximation_apply (X : OperatorBoundedProduct H) (n : ℕ) (i : ι) :
    kernelApproximation X n i = ContinuousLinearMap.kernelApproximation (X i) n := rfl

theorem norm_kernelApproximation_le_one (X : OperatorBoundedProduct H) (n : ℕ) :
    ‖kernelApproximation X n‖ ≤ 1 := by
  apply (norm_le_iff _ zero_le_one).mpr
  intro i
  exact ContinuousLinearMap.norm_kernelApproximation_le_one (X i) n

theorem isSelfAdjoint_kernelApproximation (X : OperatorBoundedProduct H) (n : ℕ) :
    IsSelfAdjoint (kernelApproximation X n) := by
  apply lp.ext
  funext i
  exact IsSelfAdjoint.cfc.star_eq

/-- The norm estimate is uniform over all coordinates and uses the same
original product multiplication. -/
theorem norm_mul_kernelApproximation_le (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) (n : ℕ) :
    ‖X * kernelApproximation X n‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  apply (norm_le_iff _ (by positivity)).mpr
  intro i
  exact ContinuousLinearMap.norm_mul_kernelApproximation_le (X i) (hX i) n

theorem tendsto_mul_kernelApproximation_zero (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    Tendsto (fun n : ℕ => X * kernelApproximation X n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Eventually.of_forall fun n => norm_nonneg _
  · exact Eventually.of_forall fun n => norm_mul_kernelApproximation_le X hX n
  · simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Coordinate strong convergence to the same actual kernel projection.
The index set need not be countable and the fibers need not be separable. -/
theorem stronglyConverges_kernelApproximation_apply (X : OperatorBoundedProduct H)
    (hX : ∀ i, IsSelfAdjoint (X i)) (i : ι) :
    ContinuousLinearMap.StronglyConverges (fun n : ℕ => kernelApproximation X n i)
      atTop (kernelProjection X i) := by
  letI : CompleteSpace (X i).ker := (X i).isClosed_ker.completeSpace_coe
  simpa only [kernelApproximation_apply, kernelProjection_apply] using
    (ContinuousLinearMap.stronglyConverges_kernelApproximation (X i) (hX i))

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
