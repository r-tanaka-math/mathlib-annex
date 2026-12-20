/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.M2AnalyticBoost

/-!
# The maximal-filter boost in the usual affine projective charts

Every inverse product chart is constructed from actual rays `[1:z]` or
`[z:1]`, then inserted into the established whole maximal-filter equivalence.
The native sphere chart expression is proved to be the expression of the same
maximal-filter map in these projective charts. Thus neither a new abstract h
nor an independently chosen inverse occurs in the analytic endpoint.
-/

set_option autoImplicit false
noncomputable section
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator

open Projectivization
open Projectivization.BlochSphere

def filterAffineChartInverse (charts : Bool × Bool) (z : ℂ × ℂ) :
    NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2) :=
  coordinateEquiv 2
    ((if charts.1 then coaffineRay z.1 else affineRay z.1),
     (if charts.2 then coaffineRay z.2 else affineRay z.2))

def filterAffineCoordinates (charts : Bool × Bool)
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) : ℂ × ℂ :=
  ((nativeProjectiveChart charts.1) (filterNativeSphereEquiv U).1,
   (nativeProjectiveChart charts.2) (filterNativeSphereEquiv U).2)

theorem filterNativeSphereEquiv_filterAffineChartInverse (charts : Bool × Bool) (z : ℂ × ℂ) :
    filterNativeSphereEquiv (filterAffineChartInverse charts z) =
      nativeProductChartInverse charts z := by
  rcases charts with ⟨b, c⟩
  cases b <;> cases c <;>
    simp [filterAffineChartInverse, filterNativeSphereEquiv,
      blochPairEquiv, nativePairEquiv,
      nativeProductChartInverse, nativeProjectiveChart_false_symm,
      nativeProjectiveChart_true_symm, blochEquiv]

/-- Equality of chart expressions with the prescribed actual maximal-filter map. -/
theorem boostChartExpression_eq_filterAffineCoordinates (t : ℝ)
    (sourceCharts targetCharts : Bool × Bool) (z : ℂ × ℂ) :
    boostChartExpression t sourceCharts targetCharts z =
      filterAffineCoordinates targetCharts
        (boostFilterEquiv t (filterAffineChartInverse sourceCharts z)) := by
  simp only [filterAffineCoordinates, filterNativeSphereEquiv_boost,
    filterNativeSphereEquiv_filterAffineChartInverse, nativeBoostDiffeomorph_apply,
    boostChartExpression]

theorem inverseBoostChartExpression_eq_filterAffineCoordinates (t : ℝ)
    (sourceCharts targetCharts : Bool × Bool) (z : ℂ × ℂ) :
    boostChartExpression (-t) sourceCharts targetCharts z =
      filterAffineCoordinates targetCharts
        ((boostFilterEquiv t).symm (filterAffineChartInverse sourceCharts z)) := by
  rw [boostFilterEquiv_symm_apply]
  exact boostChartExpression_eq_filterAffineCoordinates (-t) sourceCharts targetCharts z

/-- Every actual maximal filter lies in a usual affine product patch. -/
theorem exists_filterAffineChart_source
    (U : NormedSpace.MaximalBirkhoffJamesFilter ℂ (Algebra 2)) :
    ∃ charts : Bool × Bool,
      (filterNativeSphereEquiv U).1 ∈ (nativeProjectiveChart charts.1).source ∧
      (filterNativeSphereEquiv U).2 ∈ (nativeProjectiveChart charts.2).source := by
  obtain ⟨b, hb⟩ := exists_mem_nativeProjectiveChart_source (filterNativeSphereEquiv U).1
  obtain ⟨c, hc⟩ := exists_mem_nativeProjectiveChart_source (filterNativeSphereEquiv U).2
  exact ⟨(b, c), hb, hc⟩

theorem contDiffOn_actualBoost_affineCharts (t : ℝ)
    (sourceCharts targetCharts : Bool × Bool) :
    ContDiffOn ℝ ω
      (fun z : ℂ × ℂ => filterAffineCoordinates targetCharts
        (boostFilterEquiv t (filterAffineChartInverse sourceCharts z)))
      (boostChartDomain t sourceCharts targetCharts) := by
  simpa only [← boostChartExpression_eq_filterAffineCoordinates] using
    contDiffOn_boostChartExpression t sourceCharts targetCharts

theorem contDiffOn_actualInverseBoost_affineCharts (t : ℝ)
    (sourceCharts targetCharts : Bool × Bool) :
    ContDiffOn ℝ ω
      (fun z : ℂ × ℂ => filterAffineCoordinates targetCharts
        ((boostFilterEquiv t).symm (filterAffineChartInverse sourceCharts z)))
      (boostChartDomain (-t) sourceCharts targetCharts) := by
  simpa only [← inverseBoostChartExpression_eq_filterAffineCoordinates] using
    contDiffOn_inverseBoostChartExpression t sourceCharts targetCharts

/-- The analytic independence statement in the usual two affine CP1 charts.
All four source and target product patches, the actual inverse, and all raw
closure subsets are quantified in the same endpoint. -/
theorem analytic_boost_affine_raw_closure_independence {t : ℝ} (ht : t ≠ 0) :
    ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.meetClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      ¬ ClosureOperator.IsClosureEquiv
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (NormedSpace.MaximalBirkhoffJamesFilter.joinClosure ℂ (Algebra 2))
        (boostFilterEquiv t) ∧
      ∀ sourceCharts targetCharts : Bool × Bool,
        ContDiffOn ℝ ω
          (fun z : ℂ × ℂ => filterAffineCoordinates targetCharts
            (boostFilterEquiv t (filterAffineChartInverse sourceCharts z)))
          (boostChartDomain t sourceCharts targetCharts) ∧
        ContDiffOn ℝ ω
          (fun z : ℂ × ℂ => filterAffineCoordinates targetCharts
            ((boostFilterEquiv t).symm (filterAffineChartInverse sourceCharts z)))
          (boostChartDomain (-t) sourceCharts targetCharts) :=
  ⟨isClosureEquiv_meetClosure_boostFilterEquiv t,
    not_isClosureEquiv_joinClosure_boostFilterEquiv ht,
    fun b c => ⟨contDiffOn_actualBoost_affineCharts t b c,
      contDiffOn_actualInverseBoost_affineCharts t b c⟩⟩

end MathlibAnnex.Analysis.CStarAlgebra.FiniteOperator
