/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.KernelApproximation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Commutation with the actual kernel projection

The existing continuous-calculus kernel approximants commute with every
operator commuting with their self-adjoint source. Their actual strong
limit therefore commutes with that same operator.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace ContinuousLinearMap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance commutationKernelComplete (T : H →L[ℂ] H) : CompleteSpace T.ker :=
  T.isClosed_ker.completeSpace_coe

theorem commute_ker_starProjection
    (T S : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTS : Commute T S) :
    Commute T.ker.starProjection S := by
  apply ContinuousLinearMap.ext
  intro xi
  have hc := stronglyConverges_kernelApproximation T hT
  have hl := hc (S xi)
  have hr := (S.continuous.tendsto (T.ker.starProjection xi)).comp (hc xi)
  apply tendsto_nhds_unique hl
  apply hr.congr'
  apply Filter.Eventually.of_forall
  intro n
  exact (congrArg (fun R : H →L[ℂ] H => R xi)
    (hTS.cfc_real (kernelApproximationFunction n)).eq).symm

/-- Orthogonality of the actual operator products gives inclusion of
the open support of the first operator in the kernel of the second. -/
theorem one_sub_ker_starProjection_le_ker_starProjection
    (T S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hTS : T * S = 0) :
    1 - T.ker.starProjection ≤ S.ker.starProjection := by
  have hPT : T.ker.starProjection * S = S := by
    apply ContinuousLinearMap.ext
    intro xi
    apply Submodule.starProjection_eq_self_iff.mpr
    exact congrArg (fun R : H →L[ℂ] H => R xi) hTS
  have hSP : S * T.ker.starProjection = S := by
    simpa only [star_mul, hS.star_eq, (isStarProjection_starProjection
      (U := T.ker)).isSelfAdjoint.star_eq] using congrArg star hPT
  have hz : S * (1 - T.ker.starProjection) = 0 := by
    rw [mul_sub, mul_one, hSP, sub_self]
  apply (ContinuousLinearMap.coe_le_coe_iff).mp
  apply (LinearMap.IsSymmetricProjection.le_iff_range_le_range
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection (T := 1 - T.ker.starProjection)).mp
      (isStarProjection_starProjection (U := T.ker)).one_sub)
    ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection (T := S.ker.starProjection)).mp
      (isStarProjection_starProjection (U := S.ker)))).mpr
  rw [Submodule.range_starProjection]
  rintro xi ⟨eta, rfl⟩
  exact congrArg (fun R : H →L[ℂ] H => R eta) hz

end ContinuousLinearMap
