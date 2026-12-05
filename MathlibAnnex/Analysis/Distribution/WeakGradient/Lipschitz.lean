import MathlibAnnex.Analysis.Distribution.WeakGradient
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Vanishing classical derivatives of Lipschitz functions

The integration-by-parts theorem is applied to a compactly supported scalar
test function. A finite basis then gives the divergence identity in an arbitrary
finite-dimensional real normed space. No inner product or choice of Haar
normalization is required.

Source candidate against the fixed Annex / mathlib pins. Elaboration, build,
compiled dependency audit, and compiled statement comparison have not been run.
-/

open scoped NNReal

noncomputable section

open Set MeasureTheory
open scoped Topology BigOperators

namespace MathlibAnnex

section ScalarTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A continuous multiplier times one derivative of a compact C¹ function is
integrable. Compactness is applied to the derivative's actual support. -/
theorem integrable_mul_fderiv_apply_of_hasCompactSupport
    {u φ : E → ℝ} (hu : Continuous u) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : E) :
    Integrable (fun x => u x * fderiv ℝ φ x v) μ := by
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun x => u x * fderiv ℝ φ x v) :=
    hu.mul (hfd.clm_apply continuous_const)
  have hs : Function.support (fun x => u x * fderiv ℝ φ x v) ⊆ tsupport φ := by
    intro x hx
    by_contra hxs
    have hzero : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxs
    exact hx (by simp [hzero])
  have hc : HasCompactSupport (fun x => u x * fderiv ℝ φ x v) := by
    change IsCompact (tsupport (fun x => u x * fderiv ℝ φ x v))
    exact hφc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hs (isClosed_tsupport _))
  exact hcont.integrable_of_hasCompactSupport hc

/-- A Lipschitz scalar function whose derivative vanishes almost everywhere on
`U` annihilates each compact C¹ scalar test derivative supported inside `U`.
The integral is over the whole space; the support condition supplies the
domain localization. -/
theorem integral_mul_fderiv_eq_zero_of_ae_fderiv_eq_zero
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u)
    (hzero : ∀ᵐ x ∂μ.restrict U, fderiv ℝ u x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : Function.support φ ⊆ U) (v : E) :
    (∫ x, u x * fderiv ℝ φ x v ∂μ) = 0 := by
  obtain ⟨Lφ, hLφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    hφc hφ one_ne_zero
  have hzeroU : ∀ᵐ x ∂μ, x ∈ U → fderiv ℝ u x = 0 :=
    (ae_restrict_iff' hU.measurableSet).1 hzero
  have hleft : (∫ x, lineDeriv ℝ u x (-v) * φ x ∂μ) = 0 := by
    have hAE : (fun x => lineDeriv ℝ u x (-v) * φ x) =ᵐ[μ] 0 := by
      filter_upwards [hu.ae_differentiableAt (μ := μ), hzeroU] with x hdiff hxzero
      by_cases hxU : x ∈ U
      · rw [hdiff.lineDeriv_eq_fderiv, hxzero hxU]
        simp
      · have hφx : φ x = 0 := by
          by_contra hx
          exact hxU (hφU hx)
        simp [hφx]
    rw [integral_congr_ae hAE]
    simp
  have hparts := hu.integral_lineDeriv_mul_eq (μ := μ) hLφ hφc (-v)
  calc
    (∫ x, u x * fderiv ℝ φ x v ∂μ) =
        ∫ x, lineDeriv ℝ φ x (-(-v)) * u x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [neg_neg, (hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
          exact mul_comm _ _
    _ = ∫ x, lineDeriv ℝ u x (-v) * φ x ∂μ := hparts.symm
    _ = 0 := hleft

end ScalarTests

/-- The classical-to-weak bridge, for the specified Haar measure and arbitrary
finite-dimensional real normed carrier. The finite basis is internal. -/
theorem weakDivergenceZero_of_lipschitzWith_of_ae_fderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u)
    (hzero : ∀ᵐ x ∂μ.restrict U, fderiv ℝ u x = 0) :
    MathlibAnnex.WeakDivergenceZero μ U u := by
  classical
  intro W hWU
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  let p (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let g (i : Fin (Module.finrank ℝ E)) : E → ℝ := fun x => p i (W x)
  have hgdiff : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    (p i).contDiff.comp W.contDiff
  have hgsupport : ∀ i, Function.support (g i) ⊆ W.carrier := by
    intro i x hx
    apply W.support_subset
    intro hWx
    exact hx (by simp [g, hWx])
  have hgcompact : ∀ i, HasCompactSupport (g i) := by
    intro i
    change IsCompact (tsupport (g i))
    exact W.isCompact_carrier.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (hgsupport i) W.isCompact_carrier.isClosed)
  have hdiv : ∀ x, divergence W x =
      ∑ i : Fin (Module.finrank ℝ E), fderiv ℝ (g i) x (b i) := by
    intro x
    rw [divergence, LinearMap.trace_eq_matrix_trace ℝ b]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hchain : fderiv ℝ (g i) x = (p i).comp (fderiv ℝ W x) := by
      exact ((p i).hasFDerivAt.comp x
        (W.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hchain]
    rfl
  have hint : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => u x * fderiv ℝ (g i) x (b i)) μ := by
    intro i
    exact integrable_mul_fderiv_apply_of_hasCompactSupport
      hu.continuous (hgdiff i) (hgcompact i) (b i)
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      (∫ x, u x * fderiv ℝ (g i) x (b i) ∂μ) = 0 := by
    intro i
    exact integral_mul_fderiv_eq_zero_of_ae_fderiv_eq_zero
      hU hu hzero (hgdiff i) (hgcompact i) ((hgsupport i).trans hWU) (b i)
  have hindicator : U.indicator (fun x => u x * divergence W x) =
      (fun x => u x * divergence W x) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · have hxW : x ∉ W.carrier := fun h => hx (hWU h)
      simp [hx, W.divergence_eq_zero_of_not_mem_carrier hxW]
  rw [← integral_indicator hU.measurableSet, hindicator]
  simp_rw [hdiv, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_eq_zero fun i _ => hterm i

/-- Continuity and local integrability needed by the weak-gradient provider
are supplied by the same global Lipschitz hypothesis. -/
theorem exists_eqOn_const_of_lipschitzWith_of_ae_fderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    {u : E → ℝ} {L : ℝ≥0} (hu : LipschitzWith L u)
    (hzero : ∀ᵐ x ∂μ.restrict U, fderiv ℝ u x = 0) :
    ∃ c : ℝ, Set.EqOn u (fun _ => c) U := by
  have hweak := weakDivergenceZero_of_lipschitzWith_of_ae_fderiv_eq_zero hU hu hzero
  exact hweak.exists_eqOn hU hUc
    (hu.continuous.locallyIntegrable.locallyIntegrableOn U) hu.continuous.continuousOn

end MathlibAnnex
