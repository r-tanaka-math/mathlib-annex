import MathlibAnnex.Analysis.Normed.Plucker.ConvexBoundaryInvariance
import MathlibAnnex.Analysis.Normed.Plucker.WeightedSupport
import MathlibAnnex.MeasureTheory.Integral.ExtremePoint
import MathlibAnnex.Analysis.Calculus.FDeriv.Range
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Recovering the prescribed boundary values from an extreme average

The intermediate composition takes body equality, extension witnesses and
one-sign transfer as ordinary arguments. The concrete endpoint below now
instantiates these inputs with the received boundary-transfer source.
Elaboration, compilation and the compiled axiom audit remain NOT_RUN.

The signed raw representation and the transfer sign are separate. The chosen
`A` is passed to the extension witness, and that same `F` is used in the
average, derivative-range, image-range, and boundary computations.

On `range A` the pullback is the unique inverse of `A`; choosing its preimage
has the same values as any linear left inverse `π` applied to `F`.  No claim
that the derivative itself is constant is used.
-/

open scoped NNReal

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Topology

namespace MathlibAnnex.Plucker

/-- The extreme-average implication, with the same `F` on both sides and with
the original restricted volume measure in the conclusion. -/
theorem ae_maximalMinors_eq_smul_of_extreme_derivativeAverageOn
    {n k : ℕ} (M : EquivalentSeminorm (Fin n → ℝ))
    (C : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin k → ℝ))
    (A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    {β s : ℝ}
    (hα : 0 < (volume C).toReal) (hfinite : volume C ≠ ∞)
    (hderiv : ∀ᵐ x ∂volume.restrict C, M.IsContraction (fderiv ℝ F x))
    (hint : IntegrableOn (weightedDerivativeGenerator (volume C).toReal F) C volume)
    (hext : (s • Matrix.volumeScaledMaximalMinors β A) ∈
      (PluckerBody.weightedBody M (volume C).toReal k).extremePoints ℝ)
    (haverage : derivativeAverageOn C F = s • Matrix.volumeScaledMaximalMinors β A) :
    ∀ᵐ x ∂volume.restrict C,
      Matrix.maximalMinors (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap) =
        (s * (β / (volume C).toReal)) •
          Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap) := by
  have hfK : ∀ᵐ x ∂volume.restrict C,
      weightedDerivativeGenerator (volume C).toReal F x ∈
        PluckerBody.weightedBody M (volume C).toReal k := by
    filter_upwards [hderiv] with x hx
    exact PluckerBody.weightedGenerators_subset_weightedBody M _
      ⟨fderiv ℝ F x, hx, Or.inl rfl⟩
  have hext' : (⨍ x in C, weightedDerivativeGenerator (volume C).toReal F x ∂volume) ∈
      (PluckerBody.weightedBody M (volume C).toReal k).extremePoints ℝ := by
    change derivativeAverageOn C F ∈ _
    rw [haverage]
    exact hext
  have hae := MathlibAnnex.ae_eq_const_of_setAverage_mem_extremePoints hfinite
    (PluckerBody.isCompact_weightedBody M (volume C).toReal).isClosed
    (PluckerBody.convex_weightedBody M (volume C).toReal) hint hfK hext'
  filter_upwards [hae] with x hx
  change weightedDerivativeGenerator (volume C).toReal F x = derivativeAverageOn C F at hx
  rw [haverage] at hx
  change (volume C).toReal •
      Matrix.maximalMinors (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap) =
    s • (β • Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap)) at hx
  calc
    Matrix.maximalMinors (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap) =
        (volume C).toReal⁻¹ • ((volume C).toReal •
          Matrix.maximalMinors (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap)) := by
      rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    _ = (volume C).toReal⁻¹ •
        (s • (β • Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap))) := by rw [hx]
    _ = (s * (β / (volume C).toReal)) •
        Matrix.maximalMinors (LinearMap.toMatrix' A.toLinearMap) := by
      simp only [smul_smul, div_eq_mul_inv]
      congr 1
      ring

/-- Pull back the same extension through the unique inverse of its injective
target map.  Each selected preimage equals `π (F x)` for every linear left
inverse `π` of `A`. -/
theorem exists_almost_nonexpansive_lift_of_image_subset_range
    {n k : ℕ} (M N : EquivalentSeminorm (Fin n → ℝ))
    {C D : Set (Fin n → ℝ)} (hCc : IsCompact C)
    (δ : frontier C ≃ frontier D)
    (A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) (hA : Function.Injective A)
    (F : (Fin n → ℝ) → (Fin k → ℝ))
    {ε : ℝ} (hε1 : ε < 1)
    (hlower : ∀ y, (1 - ε) * N.p y ≤ ‖A y‖)
    (hF : ∀ x y, ‖F x - F y‖ ≤ M.p (x - y))
    (htrace : ∀ a : frontier C, F (a : Fin n → ℝ) = A (δ a : Fin n → ℝ))
    (hrange : F '' C ⊆ Set.range A) :
    ∃ h : C → (Fin n → ℝ),
      (∀ a : frontier C,
        h (Set.inclusion hCc.isClosed.frontier_subset a) = (δ a : Fin n → ℝ)) ∧
      (∀ x y : C, N.p (h x - h y) ≤
        (1 - ε)⁻¹ * M.p ((x : Fin n → ℝ) - (y : Fin n → ℝ))) := by
  classical
  have hpre : ∀ x : C, ∃ y : Fin n → ℝ, A y = F (x : Fin n → ℝ) := by
    intro x
    exact hrange ⟨(x : Fin n → ℝ), x.property, rfl⟩
  choose h hh using hpre
  refine ⟨h, ?_, ?_⟩
  · intro a
    apply hA
    rw [hh]
    exact htrace a
  · intro x y
    have hsame : A (h x - h y) = F (x : Fin n → ℝ) - F (y : Fin n → ℝ) := by
      rw [map_sub, hh, hh]
    have hbound : (1 - ε) * N.p (h x - h y) ≤
        M.p ((x : Fin n → ℝ) - (y : Fin n → ℝ)) := by
      calc
        (1 - ε) * N.p (h x - h y) ≤ ‖A (h x - h y)‖ := hlower _
        _ = ‖F (x : Fin n → ℝ) - F (y : Fin n → ℝ)‖ := congrArg norm hsame
        _ ≤ M.p ((x : Fin n → ℝ) - (y : Fin n → ℝ)) := hF _ _
    have hpos : 0 < 1 - ε := sub_pos.mpr hε1
    calc
      N.p (h x - h y) = (1 - ε)⁻¹ * ((1 - ε) * N.p (h x - h y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 - ε)⁻¹ * M.p ((x : Fin n → ℝ) - (y : Fin n → ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hpos).le

/-- Intermediate assembly with explicit mathematical inputs from the boundary
integral lane.  This is not the frozen concrete endpoint: its three last
hypotheses are supplied by the boundary-transfer sources in the concrete
endpoint below. -/
theorem exists_almost_nonexpansive_extension_of_body_eq_of_boundary_transfer
    {m : ℕ}
    (M N : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hBodies : ∀ k : ℕ,
      PluckerBody.weightedBody M (volume C).toReal ((m + 1) + k) =
        PluckerBody.weightedBody N (volume D).toReal ((m + 1) + k))
    (hExtension : ∀ (k : ℕ)
      (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin ((m + 1) + k) → ℝ)),
      N.IsContraction A →
      ∃ (F : (Fin (m + 1) → ℝ) → (Fin ((m + 1) + k) → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F ∧
        (∀ x y : Fin (m + 1) → ℝ, ‖F x - F y‖ ≤ M.p (x - y)) ∧
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) ∧
        (∀ᵐ x ∂volume.restrict C, M.IsContraction (fderiv ℝ F x)) ∧
        IntegrableOn (weightedDerivativeGenerator (volume C).toReal F) C volume ∧
        derivativeAverageOn C F ∈ PluckerBody.weightedBody M (volume C).toReal ((m + 1) + k))
    (hTransfer : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (k : ℕ)
        (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin ((m + 1) + k) → ℝ))
        (F : (Fin (m + 1) → ℝ) → (Fin ((m + 1) + k) → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F →
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) →
        derivativeAverageOn C F = s • Matrix.volumeScaledMaximalMinors (volume D).toReal A) :
    ∃ h : C → (Fin (m + 1) → ℝ),
      (∀ a : frontier C,
        h (Set.inclusion hCc.isClosed.frontier_subset a) = (δ a : Fin (m + 1) → ℝ)) ∧
      (∀ x y : C, N.p (h x - h y) ≤
        (1 - ε)⁻¹ * M.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ))) := by
  classical
  have hCpos : 0 < volume C :=
    (isOpen_interior.measure_pos volume ⟨0, hC0⟩).trans_le (measure_mono interior_subset)
  have hDpos : 0 < volume D :=
    (isOpen_interior.measure_pos volume ⟨0, hD0⟩).trans_le (measure_mono interior_subset)
  have hCfinite : volume C ≠ ∞ := hCc.measure_ne_top
  have hDfinite : volume D ≠ ∞ := hDc.measure_ne_top
  have hα : 0 < (volume C).toReal := ENNReal.toReal_pos hCpos.ne' hCfinite
  have hβ : 0 < (volume D).toReal := ENNReal.toReal_pos hDpos.ne' hDfinite
  obtain ⟨s, hs, htransfer⟩ := hTransfer
  obtain ⟨k, ℓ, z, τ, A, hzext, _hzM, _hzN, _hzmax, hτ, hzA, hA,
      hlower, hchart, hinj⟩ :=
    PluckerBody.exists_extreme_weighted_generator_almost_isometric M N hα hβ hε0 hε1 hBodies
  obtain ⟨F, LF, hFlip, hFnorm, htrace, hderiv, hint, _haverage_mem⟩ := hExtension k A hA
  have haverage := htransfer k A F LF hFlip htrace
  have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hsτ : s * τ = 1 ∨ s * τ = -1 := by
    rcases hs with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  have hext : (s • Matrix.volumeScaledMaximalMinors (volume D).toReal A) ∈
      (PluckerBody.weightedBody M (volume C).toReal ((m + 1) + k)).extremePoints ℝ := by
    have h := PluckerBody.smul_mem_extremePoints_weightedBody_of_eq_one_or_neg_one
      M (volume C).toReal hsτ hzext
    have heq : (s * τ) • z = s • Matrix.volumeScaledMaximalMinors (volume D).toReal A := by
      rw [hzA, smul_smul, mul_assoc, hτsq, mul_one]
    rwa [heq] at h
  have hminor := ae_maximalMinors_eq_smul_of_extreme_derivativeAverageOn
    M C F A hα hCfinite hderiv hint hext haverage
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hc : s * ((volume D).toReal / (volume C).toReal) ≠ 0 :=
    mul_ne_zero hs0 (div_ne_zero hβ.ne' hα.ne')
  have hrange : ∀ᵐ x ∂volume.restrict (interior C),
      Set.range (fderiv ℝ F x) ⊆ Set.range A := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hminor] with x hx
    have hchart' : Matrix.orientedMaximalMinor (LinearMap.toMatrix' A.toLinearMap)
        (Fin.castAdd k) ≠ 0 := hchart
    obtain ⟨L, _hfactor, _hdet, _hsourceChart, hr⟩ :=
      MathlibAnnex.ContinuousLinearMap.exists_linearEquiv_of_maximalMinors_eq_smul
        A (fderiv ℝ F x) hc hx (Fin.castAdd k) hchart'
    exact hr.subset
  have hboundary : Set.MapsTo F (frontier C) (Set.range A) := by
    intro a ha
    exact ⟨(δ ⟨a, ha⟩ : Fin (m + 1) → ℝ), (htrace ⟨a, ha⟩).symm⟩
  have himage := MathlibAnnex.image_subset_range_of_ae_fderiv_range_subset
    hCc hCv ⟨0, hC0⟩ hFlip A hinj hrange hboundary
  exact exists_almost_nonexpansive_lift_of_image_subset_range
    M N hCc δ A hinj F hε1 hlower hFnorm htrace himage

end MathlibAnnex.Plucker

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.Plucker.exists_almost_nonexpansive_extension
    {m : ℕ}
    (M N : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ x y : frontier C,
      N.p ((δ x : Fin (m + 1) → ℝ) - (δ y : Fin (m + 1) → ℝ)) =
        M.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ h : C → (Fin (m + 1) → ℝ),
      (∀ x : frontier C,
        h (Set.inclusion hCc.isClosed.frontier_subset x) = (δ x : Fin (m + 1) → ℝ)) ∧
      (∀ x y : C, N.p (h x - h y) ≤
        (1 - ε)⁻¹ * M.p ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ))) := by
  apply MathlibAnnex.Plucker.exists_almost_nonexpansive_extension_of_body_eq_of_boundary_transfer
    M N hCc hCv hC0 hDc hD0 δ hε0 hε1
  · intro k
    exact MathlibAnnex.PluckerBody.weightedBody_eq_of_frontier_isometry
      M N hCc hCv hC0 hDc hDv hD0 δ hδ ((m + 1) + k)
  · intro k A hA
    exact MathlibAnnex.Plucker.exists_extension_with_derivativeAverageOn_mem
      M N hCc hCv hC0 hDc hDv hD0 δ hδ A hA
  · obtain ⟨s, hs, htransfer⟩ :=
      MathlibAnnex.Plucker.exists_sign_derivativeAverageOn_eq_of_frontier_isometry
        M N hCc hCv hC0 hDc hDv hD0 δ hδ
    refine ⟨s, hs, ?_⟩
    intro k A F LF hF htrace
    exact htransfer ((m + 1) + k) A F LF hF htrace
