/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductKernelProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kernel-support formula for closed spectral sets

For a nonempty closed real set `F`, the closed spectral projection of a
selfadjoint operator is the orthogonal projection onto the kernel of
`dist(·, F)` applied by continuous functional calculus. The empty set is
handled separately, since Mathlib's `infDist` convention for the empty set
would otherwise give the wrong projection.

This module constructs that actual projection and proves its literal
kernel and lower-ray formulas. It does not define a full Borel functional
calculus or assert its countable-additivity/monotone convergence theorem.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

local instance functionalKernelHasOrthogonalProjection
    (f : ℝ → ℝ) (X : OperatorBoundedProduct H) (i : ι) :
    (cfc f (X i)).ker.HasOrthogonalProjection := by
  letI : CompleteSpace (cfc f (X i)).ker := (cfc f (X i)).isClosed_ker.completeSpace_coe
  infer_instance

/-- Actual orthogonal projections onto the coordinate functional-calculus
kernels. They are uniformly bounded even without bounding `f`. -/
def functionalKernelProjection (f : ℝ → ℝ) (X : OperatorBoundedProduct H) :
    OperatorBoundedProduct H :=
  ⟨fun i => (cfc f (X i)).ker.starProjection, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    exact (cfc f (X i)).ker.starProjection_norm_le⟩⟩

@[simp]
theorem functionalKernelProjection_apply (f : ℝ → ℝ)
    (X : OperatorBoundedProduct H) (i : ι) :
    functionalKernelProjection f X i = (cfc f (X i)).ker.starProjection := rfl

theorem isStarProjection_functionalKernelProjection (f : ℝ → ℝ)
    (X : OperatorBoundedProduct H) : IsStarProjection (functionalKernelProjection f X) := by
  constructor
  · apply lp.ext
    funext i
    exact (isStarProjection_starProjection (U := (cfc f (X i)).ker)).isIdempotentElem.eq
  · apply lp.ext
    funext i
    exact (isStarProjection_starProjection (U := (cfc f (X i)).ker)).isSelfAdjoint.star_eq

@[simp]
theorem range_functionalKernelProjection_apply (f : ℝ → ℝ)
    (X : OperatorBoundedProduct H) (i : ι) :
    (functionalKernelProjection f X i).range = (cfc f (X i)).ker :=
  Submodule.range_starProjection _

theorem rankOneProjection_le_functionalKernelProjection_iff (f : ℝ → ℝ)
    (X : OperatorBoundedProduct H) (i : ι) (p : ℙ ℂ (H i)) :
    p.rankOneProjection ≤ functionalKernelProjection f X i ↔
      cfc f (X i) p.unitRepresentative = 0 := by
  rw [p.rankOneProjection_le_iff_unitRepresentative_mem (functionalKernelProjection f X i)
    ((isStarProjection_functionalKernelProjection f X).map (coordinateEvaluation i)),
    range_functionalKernelProjection_apply]
  rfl

/-- The kernel-support formula for a closed real spectral set.  Its full
spectral meaning is used only for selfadjoint coordinate families. -/
def closedSpectralProjection (X : OperatorBoundedProduct H) (F : Set ℝ) :
    OperatorBoundedProduct H := by
  classical
  exact if F.Nonempty then
    functionalKernelProjection (fun t => Metric.infDist t F) X else 0

@[simp]
theorem closedSpectralProjection_empty (X : OperatorBoundedProduct H) :
    closedSpectralProjection X ∅ = 0 := by
  simp only [closedSpectralProjection, Set.not_nonempty_empty, ↓reduceIte]

theorem closedSpectralProjection_eq_functionalKernelProjection
    (X : OperatorBoundedProduct H) {F : Set ℝ} (hF : F.Nonempty) :
    closedSpectralProjection X F =
      functionalKernelProjection (fun t => Metric.infDist t F) X := if_pos hF

theorem isStarProjection_closedSpectralProjection
    (X : OperatorBoundedProduct H) (F : Set ℝ) :
    IsStarProjection (closedSpectralProjection X F) := by
  by_cases hF : F.Nonempty
  · rw [closedSpectralProjection_eq_functionalKernelProjection X hF]
    exact isStarProjection_functionalKernelProjection _ X
  · simp only [closedSpectralProjection, hF, ↓reduceIte]
    exact IsStarProjection.zero _

theorem closedSpectralProjection_apply_eq_self_iff
    (X : OperatorBoundedProduct H) {F : Set ℝ} (hF : F.Nonempty)
    (i : ι) (xi : H i) :
    closedSpectralProjection X F i xi = xi ↔
      cfc (fun t => Metric.infDist t F) (X i) xi = 0 := by
  rw [closedSpectralProjection_eq_functionalKernelProjection X hF]
  exact Submodule.starProjection_eq_self_iff

theorem rankOneProjection_le_closedSpectralProjection_iff
    (X : OperatorBoundedProduct H) {F : Set ℝ} (hF : F.Nonempty)
    (i : ι) (p : ℙ ℂ (H i)) :
    p.rankOneProjection ≤ closedSpectralProjection X F i ↔
      cfc (fun t => Metric.infDist t F) (X i) p.unitRepresentative = 0 := by
  rw [closedSpectralProjection_eq_functionalKernelProjection X hF]
  exact rankOneProjection_le_functionalKernelProjection_iff _ X i p

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
