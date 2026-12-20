/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.FacialStructure.UnitCoefficient
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.CoefficientProjective
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.ExtremeKernel
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.FilterSeparation
import MathlibAnnex.Analysis.Normed.GeometricStructure.FaceKernel
import MathlibAnnex.Analysis.Normed.GeometricStructure.FilterSpaceEquiv
import MathlibAnnex.Analysis.Normed.Module.DualKernelFinite

set_option autoImplicit false

noncomputable section

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The right polar of a coefficient maximal filter is the actual kernel of
that same continuous matrix coefficient. -/
theorem birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : H) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    NormedSpace.birkhoffJamesKernel ℂ
      (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A) =
        ((matrixCoefficient pi xi eta).ker : Set A) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  obtain ⟨a, ha, -⟩ :=
    exists_norm_eq_one_matrixCoefficient_eq_one_of_isIrreducible pi hpi xi eta hxi heta
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let : Nontrivial A := ⟨⟨a, 0, ha0⟩⟩
  have hf : ‖matrixCoefficient pi xi eta‖ ≤ 1 := by
    simpa only [hxi, heta, one_mul] using norm_matrixCoefficient_le pi xi eta
  have hext := matrixCoefficient_mem_extremePoints_dual_closedBall_of_isIrreducible
    pi hpi xi eta hxi heta
  have hface :=
    MathlibAnnex.Analysis.CStarAlgebra.isMaximalFace_unitBallSupportFace_of_mem_extremePoints_dual_closedBall
      hext
  rw [coe_coefficientMaximalBirkhoffJamesFilter,
    NormedSpace.birkhoffJamesKernel_absoluteNormAttainmentSet ℂ hf,
    NormedSpace.birkhoffJamesKernel_eq_supportKernelUnion ℂ
      hface.nonempty hface.convex hface.subset_sphere]
  exact MathlibAnnex.Analysis.CStarAlgebra.supportKernelUnion_unitBallSupportFace_eq_ker hext

/-- Two coefficient maximal filters in one irreducible representation are equal
exactly when both their source lines and their target lines are equal. -/
theorem coefficientMaximalBirkhoffJamesFilter_eq_iff_span_eq_and_span_eq
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta zeta theta : H)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta =
        coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta ↔
      Submodule.span ℂ {xi} = Submodule.span ℂ {zeta} ∧
        Submodule.span ℂ {eta} = Submodule.span ℂ {theta} := by
  have hxi0 : xi ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
  have heta0 : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta]; exact one_ne_zero)
  have hzeta0 : zeta ≠ 0 := norm_ne_zero_iff.mp (by rw [hzeta]; exact one_ne_zero)
  have htheta0 : theta ≠ 0 := norm_ne_zero_iff.mp (by rw [htheta]; exact one_ne_zero)
  obtain ⟨a, ha, -⟩ :=
    exists_norm_eq_one_matrixCoefficient_eq_one_of_isIrreducible pi hpi xi eta hxi heta
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let : Nontrivial A := ⟨⟨a, 0, ha0⟩⟩
  have hker := ker_matrixCoefficient_eq_iff_span_eq_and_span_eq pi hpi
    (x₁ := xi) (x₂ := zeta) (y₁ := eta) (y₂ := theta)
    hxi0 hzeta0 heta0 htheta0
  constructor
  · intro h
    apply hker.mp
    apply SetLike.coe_injective
    have hright := congrArg
      (fun U : NormedSpace.MaximalBirkhoffJamesFilter ℂ A =>
        NormedSpace.birkhoffJamesKernel ℂ (U : Set A)) h
    simpa only [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter] using hright
  · intro h
    apply NormedSpace.MaximalBirkhoffJamesFilter.toGeometricStructureSpace_injective ℂ A
    apply Subtype.ext
    change NormedSpace.birkhoffJamesKernel ℂ
        (coefficientMaximalBirkhoffJamesFilter pi hpi xi eta hxi heta : Set A) =
      NormedSpace.birkhoffJamesKernel ℂ
        (coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta : Set A)
    rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter,
      birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
    exact congrArg (fun K : Submodule ℂ A => (K : Set A)) (hker.mpr h)

/-- The raw join closure of a finite range of coefficient maximal filters is
described by the linear span of the same coefficients, including an empty range. -/
theorem mem_joinClosure_range_coefficientMaximalBirkhoffJamesFilter_iff_mem_span
    {A : Type u} [NonUnitalCStarAlgebra A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type w} [Finite ι]
    (pi : NonUnitalCStarRepresentation A H) (hpi : pi.IsIrreducible)
    (xi eta : ι → H) (zeta theta : H)
    (hxi : ∀ i, ‖xi i‖ = 1) (heta : ∀ i, ‖eta i‖ = 1)
    (hzeta : ‖zeta‖ = 1) (htheta : ‖theta‖ = 1) :
    coefficientMaximalBirkhoffJamesFilter pi hpi zeta theta hzeta htheta ∈
        NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ A
          (Set.range fun i =>
            coefficientMaximalBirkhoffJamesFilter pi hpi (xi i) (eta i) (hxi i) (heta i)) ↔
      matrixCoefficient pi zeta theta ∈
        Submodule.span ℂ (Set.range fun i => matrixCoefficient pi (xi i) (eta i)) := by
  obtain ⟨a, ha, -⟩ :=
    exists_norm_eq_one_matrixCoefficient_eq_one_of_isIrreducible
      pi hpi zeta theta hzeta htheta
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let : Nontrivial A := ⟨⟨a, 0, ha0⟩⟩
  rw [NormedSpace.MaximalBirkhoffJamesFilter.mem_joinClosure_iff_iInter_kernel_subset,
    Set.biInter_range]
  simp_rw [birkhoffJamesKernel_coefficientMaximalBirkhoffJamesFilter]
  rw [← Submodule.coe_iInf]
  exact ContinuousLinearMap.iInf_ker_le_ker_iff_mem_span
    (fun i => matrixCoefficient pi (xi i) (eta i)) (matrixCoefficient pi zeta theta)

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
