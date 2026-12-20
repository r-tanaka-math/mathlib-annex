/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorBoundedProduct
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.RankOneProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Actual kernel projections in a bounded operator product

The coordinate kernel is norm closed, so its ordinary Hilbert orthogonal
projection gives a bounded projection family. The index can be empty and
the Hilbert fibers can be zero. No replacement order or topology is used.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal LinearAlgebra.Projectivization

namespace MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct

universe u v
variable {ι : Type u} {H : ι → Type v}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

local instance kernelHasOrthogonalProjection (X : OperatorBoundedProduct H) (i : ι) :
    (X i).ker.HasOrthogonalProjection := by
  letI : CompleteSpace (X i).ker := (X i).isClosed_ker.completeSpace_coe
  infer_instance

/-- The bounded family of actual orthogonal projections onto coordinate kernels. -/
def kernelProjection (X : OperatorBoundedProduct H) : OperatorBoundedProduct H :=
  ⟨fun i => (X i).ker.starProjection, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    exact (X i).ker.starProjection_norm_le⟩⟩

@[simp]
theorem kernelProjection_apply (X : OperatorBoundedProduct H) (i : ι) :
    kernelProjection X i = (X i).ker.starProjection := rfl

theorem isStarProjection_kernelProjection (X : OperatorBoundedProduct H) :
    IsStarProjection (kernelProjection X) := by
  constructor
  · apply lp.ext
    funext i
    exact (isStarProjection_starProjection (U := (X i).ker)).isIdempotentElem.eq
  · apply lp.ext
    funext i
    exact (isStarProjection_starProjection (U := (X i).ker)).isSelfAdjoint.star_eq

@[simp]
theorem range_kernelProjection_apply (X : OperatorBoundedProduct H) (i : ι) :
    (kernelProjection X i).range = (X i).ker := Submodule.range_starProjection _

theorem kernelProjection_apply_eq_self_iff (X : OperatorBoundedProduct H)
    (i : ι) (xi : H i) : kernelProjection X i xi = xi ↔ X i xi = 0 :=
  Submodule.starProjection_eq_self_iff

theorem mul_kernelProjection (X : OperatorBoundedProduct H) :
    X * kernelProjection X = 0 := by
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  exact (X i).ker.starProjection_apply_mem xi

/-- The zero family has the actual identity kernel projection, even at an
empty index or a zero Hilbert fiber. -/
@[simp]
theorem kernelProjection_zero : kernelProjection (0 : OperatorBoundedProduct H) = identity H := by
  apply lp.ext
  funext i
  apply ContinuousLinearMap.ext
  intro xi
  exact (kernelProjection_apply_eq_self_iff 0 i xi).mpr rfl

theorem kernelProjection_eq_identity_iff (X : OperatorBoundedProduct H) :
    kernelProjection X = identity H ↔ X = 0 := by
  constructor
  · intro h
    have hz := mul_kernelProjection X
    rwa [h, mul_identity] at hz
  · rintro rfl
    exact kernelProjection_zero

/-- The lower-ray test is literal vanishing on the same chosen unit vector. -/
theorem rankOneProjection_le_kernelProjection_iff (X : OperatorBoundedProduct H)
    (i : ι) (p : ℙ ℂ (H i)) :
    p.rankOneProjection ≤ kernelProjection X i ↔ X i p.unitRepresentative = 0 := by
  rw [p.rankOneProjection_le_iff_unitRepresentative_mem
    (kernelProjection X i) ((isStarProjection_kernelProjection X).map (coordinateEvaluation i)),
    range_kernelProjection_apply]
  rfl

theorem projection_le_kernelProjection_iff (X P : OperatorBoundedProduct H)
    (hP : IsStarProjection P) :
    (∀ i, P i ≤ kernelProjection X i) ↔ X * P = 0 := by
  constructor
  · intro h
    apply lp.ext
    funext i
    apply ContinuousLinearMap.ext
    intro xi
    have hr := (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      (hP.map (coordinateEvaluation i))
      ((isStarProjection_kernelProjection X).map (coordinateEvaluation i))).mp (h i)
    change (P i).range ≤ (kernelProjection X i).range at hr
    rw [range_kernelProjection_apply] at hr
    exact hr ⟨xi, rfl⟩
  · intro h i
    apply (ContinuousLinearMap.IsStarProjection.le_iff_range_le_range
      (hP.map (coordinateEvaluation i))
      ((isStarProjection_kernelProjection X).map (coordinateEvaluation i))).mpr
    change (P i).range ≤ (kernelProjection X i).range
    rw [range_kernelProjection_apply]
    rintro xi ⟨eta, rfl⟩
    exact congrArg (fun Z : OperatorBoundedProduct H => Z i eta) h

end MathlibAnnex.Analysis.CStarAlgebra.OperatorBoundedProduct
