import MathlibAnnex.Analysis.Convex.PluckerBody.Weighted
import MathlibAnnex.Analysis.Normed.Module.EquivalentSeminorm.BodyTransport
/-
Released under Apache 2.0 license as described in the file LICENSE.

Source origin: the linear-composition and body-inclusion arguments adapt the
pinned Annex Plucker/RadialAverage.lean and Plucker/BodyInvariance.lean at
e2ef0930c9f036f67f2a9d831f4e74fc0af102ae. The existing domain-general
BilipschitzOrientation theorems are reused, not reproved.

Source candidate only. Elaboration, compilation and compiled-axiom audit: NOT_RUN.
-/
import MathlibAnnex.Analysis.Convex.Body.Radial
import MathlibAnnex.Analysis.Normed.Plucker.ConvexBoundaryAverage
import MathlibAnnex.MeasureTheory.Integral.MaximalMinorConvexBoundary
import MathlibAnnex.Analysis.Calculus.BilipschitzOrientation
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Fixed-sign transfer of prescribed convex-boundary data

The sign is chosen from one comparison homeomorphism before the target
dimension, linear map, or Lipschitz extension is introduced. The derivative
and measure always belong to the reference Pi carrier.

The model-coordinate identifications and closedness/sign stability of the
weighted bodies are explicit mathematical inputs of the final intermediate
theorems. Their unconditional providers belong to the separately owned C00
and B01 modules; neither is replaced by a provisional declaration here.
-/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace MathlibAnnex
namespace BilipschitzOrientation

/-- The determinant is nonzero almost everywhere on the source. Together with
the source sign theorem this removes the exceptional zero-Jacobian values. -/
theorem ae_det_fderiv_ne_zero {n : ℕ} (data : BiLipschitzOpenData n) :
    ∀ᵐ x ∂volume.restrict data.source, (fderiv ℝ data.f x).det ≠ 0 := by
  filter_upwards [data.lipschitzWith_f.ae_differentiableAt.filter_mono ae_restrict_le]
    with x hx
  exact det_fderiv_ne_zero data hx

/-- Pull a target almost-everywhere sign back through the actual inverse map.
The proof uses the Lipschitz inverse's null-image property. -/
theorem domainJacobianSign_ae_eq_of_targetJacobianSign_ae_eq {n : ℕ}
    (data : BiLipschitzOpenData n) {s : ℝ}
    (hs : ∀ᵐ y ∂volume.restrict data.target, targetJacobianSign data y = s) :
    ∀ᵐ x ∂volume.restrict data.source, domainJacobianSign data x = s := by
  let E : Set (Fin n → ℝ) :=
    {y | y ∈ data.target ∧ targetJacobianSign data y ≠ s}
  have hE : volume E = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(ae_restrict_iff' data.isOpen_target.measurableSet).mp hs] with y hy
    intro hyE
    exact hyE.2 (hy hyE.1)
  have hG : volume (data.g '' E) = 0 :=
    volume_image_eq_zero_of_lipschitzWith data.lipschitzWith_g hE
  apply (ae_restrict_iff' data.isOpen_source.measurableSet).mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG] with x hx
  intro hxs
  by_contra hne
  apply hx
  refine ⟨data.f x, ?_, data.left_inv hxs⟩
  change data.f x ∈ data.target ∧ targetJacobianSign data (data.f x) ≠ s
  refine ⟨data.mapsTo_f hxs, ?_⟩
  simpa only [targetJacobianSign, data.left_inv hxs] using hne

/-- The same sign controls the source almost-everywhere orientation and the
total Jacobian integral. It is chosen independently of all later linear maps. -/
theorem exists_sign_ae_eq_and_integral_det_fderiv_eq {n : ℕ}
    (data : BiLipschitzOpenData n) (hpre : IsPreconnected data.target)
    (hpos : 0 < volume data.target) (hfinite : volume data.target ≠ ∞) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ᵐ x ∂volume.restrict data.source, domainJacobianSign data x = s) ∧
      (∫ x in data.source, (fderiv ℝ data.f x).det ∂volume) =
        s * (volume data.target).toReal := by
  obtain ⟨s, hs⟩ := targetJacobianSign_ae_const data hpre
  have hpm := targetJacobianSign_const_is_pm_one data hs hpos
  change ∀ᵐ y ∂volume.restrict data.target, targetJacobianSign data y = s at hs
  refine ⟨s, hpm, domainJacobianSign_ae_eq_of_targetJacobianSign_ae_eq data hs, ?_⟩
  have htransfer := signed_area_transfer data (φ := fun _ => (1 : ℝ)) (by
    simpa using integrableOn_const (μ := volume) (C := (1 : ℝ)) hfinite)
  calc
    (∫ x in data.source, (fderiv ℝ data.f x).det ∂volume) =
        ∫ y in data.target, targetJacobianSign data y ∂volume := by
      simpa only [one_mul] using htransfer
    _ = ∫ y in data.target, s ∂volume := integral_congr_ae hs
    _ = s * (volume data.target).toReal := by
      rw [MeasureTheory.setIntegral_const]
      change (volume data.target).toReal * s = s * (volume data.target).toReal
      exact mul_comm _ _

end BilipschitzOrientation
namespace Plucker

/-- The ordinary chain rule gives multiplication by the square Jacobian for
each selected maximal minor, also in source dimension zero. -/
theorem maximalMinorIntegrand_comp_linear_apply {n N : ℕ}
    (A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (q : Matrix.MaximalMinorIndex n (Fin N)) (hH : DifferentiableAt ℝ H x) :
    NullLagrangian.maximalMinorIntegrand q (fun z => A (H z)) x =
      Matrix.maximalMinor (LinearMap.toMatrix' A.toLinearMap) q *
        (fderiv ℝ H x).det := by
  have hcomp : fderiv ℝ (fun z => A (H z)) x = A.comp (fderiv ℝ H x) :=
    (A.hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  simp only [NullLagrangian.maximalMinorIntegrand,
    ContinuousLinearMap.det_selectedSquare]
  rw [hcomp]
  change Matrix.maximalMinor
    (LinearMap.toMatrix' (A.toLinearMap.comp (fderiv ℝ H x).toLinearMap)) q = _
  simp only [LinearMap.toMatrix'_comp, Matrix.maximalMinor_mul,
    LinearMap.det_toMatrix', ContinuousLinearMap.det]

/-- The pointwise composition formula preserves an arbitrary explicit weight. -/
theorem weightedDerivativeGenerator_comp_linear_apply {n N : ℕ} (w : ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (q : Matrix.MaximalMinorIndex n (Fin N)) (hH : DifferentiableAt ℝ H x) :
    weightedDerivativeGenerator w (fun z => A (H z)) x q =
      w * Matrix.maximalMinor (LinearMap.toMatrix' A.toLinearMap) q *
        (fderiv ℝ H x).det := by
  have h := maximalMinorIntegrand_comp_linear_apply A H x q hH
  simp only [NullLagrangian.maximalMinorIntegrand,
    ContinuousLinearMap.det_selectedSquare] at h
  change w * Matrix.maximalMinor
    (LinearMap.toMatrix' (fderiv ℝ (fun z => A (H z)) x).toLinearMap) q = _
  rw [h]
  ring

/-- Evaluation of the volume-normalized average recovers the original scalar
minor integral on the same compact body. -/
theorem derivativeAverageOn_apply_eq_integral_maximalMinor {n N : ℕ}
    {C : Set (Fin n → ℝ)} (hCc : IsCompact C) (hCi : (interior C).Nonempty)
    {F : (Fin n → ℝ) → (Fin N → ℝ)} {LF : ℝ≥0} (hF : LipschitzWith LF F)
    (q : Matrix.MaximalMinorIndex n (Fin N)) :
    derivativeAverageOn C F q =
      ∫ x in C, NullLagrangian.maximalMinorIntegrand q F x ∂volume := by
  have hint := integrableOn_maximalMinors_fderiv_of_lipschitzWith hF hCc
  rw [derivativeAverageOn_eq_integral_maximalMinors C F
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior volume hCi)
    hCc.measure_ne_top hint]
  rw [MeasureTheory.eval_integral (fun t => hint.eval t) q]
  simp only [Matrix.maximalMinors, NullLagrangian.maximalMinorIntegrand,
    ContinuousLinearMap.det_selectedSquare]

/-- Boundary-trace invariance for the complete weighted derivative average. -/
theorem derivativeAverageOn_eq_of_convex_frontier_eq {m N : ℕ}
    {C : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hCi : (interior C).Nonempty)
    {F G : (Fin (m + 1) → ℝ) → (Fin N → ℝ)} {LF LG : ℝ≥0}
    (hF : LipschitzWith LF F) (hG : LipschitzWith LG G)
    (htrace : ∀ x ∈ frontier C, F x = G x) :
    derivativeAverageOn C F = derivativeAverageOn C G := by
  ext q
  rw [derivativeAverageOn_apply_eq_integral_maximalMinor hCc hCi hF q,
    derivativeAverageOn_apply_eq_integral_maximalMinor hCc hCi hG q]
  exact NullLagrangian.integral_maximalMinor_eq_of_convex_frontier_eq
    hCc hCv hCi hF hG htrace q

/-- Linear composition separates each maximal minor from the signed Jacobian
integral of one globally Lipschitz inner map. No contraction is assumed. -/
theorem derivativeAverageOn_comp_linear_apply {n N : ℕ}
    {C : Set (Fin n → ℝ)} (hCc : IsCompact C) (hCi : (interior C).Nonempty)
    (A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) {LH : ℝ≥0} (hH : LipschitzWith LH H)
    (q : Matrix.MaximalMinorIndex n (Fin N)) :
    derivativeAverageOn C (fun z => A (H z)) q =
      Matrix.maximalMinor (LinearMap.toMatrix' A.toLinearMap) q *
        ∫ x in C, (fderiv ℝ H x).det ∂volume := by
  change derivativeAverageOn C (A ∘ H) q = _
  rw [derivativeAverageOn_apply_eq_integral_maximalMinor hCc hCi (A.lipschitz.comp hH) q]
  have hae : ∀ᵐ x ∂volume.restrict C,
      NullLagrangian.maximalMinorIntegrand q (fun z => A (H z)) x =
        Matrix.maximalMinor (LinearMap.toMatrix' A.toLinearMap) q *
          (fderiv ℝ H x).det := by
    filter_upwards [hH.ae_differentiableAt.filter_mono ae_restrict_le] with x hx
    exact maximalMinorIntegrand_comp_linear_apply A H x q hx
  calc
    (∫ x in C, NullLagrangian.maximalMinorIntegrand q (fun z => A (H z)) x ∂volume) =
        ∫ x in C, Matrix.maximalMinor (LinearMap.toMatrix' A.toLinearMap) q *
          (fderiv ℝ H x).det ∂volume := integral_congr_ae hae
    _ = _ := integral_const_mul _ _

private def bilipschitzOpenDataOfHomeomorph {n : ℕ}
    {C D : Set (Fin n → ℝ)} (H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    {LH LG : ℝ≥0} (hH : LipschitzWith LH H) (hG : LipschitzWith LG H.symm)
    (himage : H '' interior C = interior D) :
    BilipschitzOrientation.BiLipschitzOpenData n where
  source := interior C
  target := interior D
  isOpen_source := isOpen_interior
  isOpen_target := isOpen_interior
  f := H
  g := H.symm
  mapsTo_f := by
    intro x hx
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  mapsTo_g := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [H.symm_apply_apply] using hx
  left_inv := by intro x _; exact H.symm_apply_apply x
  right_inv := by intro x _; exact H.apply_symm_apply x
  fConstant := LH
  lipschitzWith_f := hH
  gConstant := LG
  lipschitzWith_g := hG
  lower := ((LG : ℝ) + 1)⁻¹
  lower_pos := inv_pos.mpr (by positivity)
  anti := by
    intro x y
    have hinv : ‖x - y‖ ≤ (LG : ℝ) * ‖H x - H y‖ := by
      simpa only [dist_eq_norm, H.symm_apply_apply] using hG.dist_le_mul (H x) (H y)
    calc
      ((LG : ℝ) + 1)⁻¹ * ‖x - y‖ = ‖x - y‖ / ((LG : ℝ) + 1) := by ring
      _ ≤ ‖H x - H y‖ := (div_le_iff₀ (by positivity)).mpr (by
        nlinarith [norm_nonneg (H x - H y)])

/-- A single global bi-Lipschitz comparison extending the prescribed boundary
map supplies one sign for every output dimension and every Lipschitz extension.
This intermediate theorem takes the actual comparison map as an explicit input. -/
theorem exists_sign_derivativeAverageOn_eq_of_bilipschitz_frontier_extension
    {m : ℕ} {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hDi : (interior D).Nonempty)
    (δ : frontier C ≃ frontier D)
    (H : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ))
    {LH LG : ℝ≥0} (hH : LipschitzWith LH H) (hG : LipschitzWith LG H.symm)
    (himage : H '' interior C = interior D)
    (hboundary : ∀ u : frontier C, H (u : Fin (m + 1) → ℝ) =
      (δ u : Fin (m + 1) → ℝ)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (N : ℕ)
        (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
        (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F →
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) →
        derivativeAverageOn C F =
          s • Matrix.volumeScaledMaximalMinors (volume D).toReal A := by
  let data := bilipschitzOpenDataOfHomeomorph H hH hG himage
  have hpos : 0 < volume data.target := isOpen_interior.measure_pos volume hDi
  have hfinite : volume data.target ≠ ∞ :=
    ne_top_of_le_ne_top hDc.measure_ne_top (measure_mono interior_subset)
  obtain ⟨s, hpm, _hsourceSign, hs⟩ :=
    BilipschitzOrientation.exists_sign_ae_eq_and_integral_det_fderiv_eq
      data hDv.interior.isPreconnected hpos hfinite
  have hvolD : volume (interior D) = volume D := by
    have h := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) => μ univ)
      (NullLagrangian.volume_restrict_interior_eq_of_convex hDv)
    simpa only [Measure.restrict_apply_univ] using h
  have hsC : (∫ x in C, (fderiv ℝ H x).det ∂volume) = s * (volume D).toReal := by
    change (∫ x in interior C, (fderiv ℝ H x).det ∂volume) =
      s * (volume (interior D)).toReal at hs
    rw [NullLagrangian.volume_restrict_interior_eq_of_convex hCv, hvolD] at hs
    exact hs
  refine ⟨s, hpm, ?_⟩
  intro N A F LF hF htrace
  have htrace' : ∀ x ∈ frontier C, F x = A (H x) := by
    intro x hx
    calc
      F x = A (δ ⟨x, hx⟩ : Fin (m + 1) → ℝ) := htrace ⟨x, hx⟩
      _ = A (H x) := congrArg A (hboundary ⟨x, hx⟩).symm
  rw [derivativeAverageOn_eq_of_convex_frontier_eq hCc hCv hCi hF
    (A.lipschitz.comp hH) htrace']
  ext q
  change derivativeAverageOn C (fun z => A (H z)) q = _
  rw [derivativeAverageOn_comp_linear_apply hCc hCi A H hH q, hsC]
  simp only [Matrix.volumeScaledMaximalMinors, Matrix.maximalMinors,
    Pi.smul_apply, smul_eq_mul]
  ring

private def frontierImageEquiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (C : Set E) : frontier C ≃ frontier (e '' C) where
  toFun u := ⟨e (u : E), by
    change e (u : E) ∈ frontier (e.toHomeomorph '' C)
    rw [← e.toHomeomorph.image_frontier C]
    exact ⟨u, u.property, rfl⟩⟩
  invFun u := ⟨e.symm (u : G), by
    have hu : (u : G) ∈ frontier (e.toHomeomorph '' C) := u.property
    rw [← e.toHomeomorph.image_frontier C] at hu
    obtain ⟨x, hx, hxu⟩ := hu
    change e x = (u : G) at hxu
    rw [← hxu, e.symm_apply_apply]
    exact hx⟩
  left_inv := by
    intro u
    apply Subtype.ext
    exact e.symm_apply_apply (u : E)
  right_inv := by
    intro u
    apply Subtype.ext
    exact e.apply_symm_apply (u : G)

/-- Coordinate closure of fixed-sign transfer. The only extra inputs are the
two reference-to-model continuous linear equivalences and their literal
carrier formulas. The genuine radial comparison is obtained from the general
convex-body provider; no reference-norm isometry is imposed on `δ`.

This intermediate theorem keeps the model equivalences explicit. Concrete
wrappers below use the received body-transport provider. -/
theorem exists_sign_derivativeAverageOn_eq_of_frontier_isometry_of_model_equiv
    {m : ℕ}
    (MX MY : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)))
    (eX : (Fin (m + 1) → ℝ) ≃L[ℝ] EquivalentSeminorm.Space MX)
    (eY : (Fin (m + 1) → ℝ) ≃L[ℝ] EquivalentSeminorm.Space MY)
    (heX : ∀ x : Fin (m + 1) → ℝ, eX x = (show EquivalentSeminorm.Space MX from x))
    (heY : ∀ x : Fin (m + 1) → ℝ, eY x = (show EquivalentSeminorm.Space MY from x)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (N : ℕ)
        (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
        (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F →
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) →
        derivativeAverageOn C F =
          s • Matrix.volumeScaledMaximalMinors (volume D).toReal A := by
  letI : FiniteDimensional ℝ (EquivalentSeminorm.Space MX) :=
    FiniteDimensional.of_injective eX.symm.toLinearMap eX.symm.injective
  letI : FiniteDimensional ℝ (EquivalentSeminorm.Space MY) :=
    FiniteDimensional.of_injective eY.symm.toLinearMap eY.symm.injective
  letI : Nontrivial (EquivalentSeminorm.Space MX) :=
    inferInstanceAs (Nontrivial (Fin (m + 1) → ℝ))
  letI : Nontrivial (EquivalentSeminorm.Space MY) :=
    inferInstanceAs (Nontrivial (Fin (m + 1) → ℝ))
  let CX : Set (EquivalentSeminorm.Space MX) := eX '' C
  let DY : Set (EquivalentSeminorm.Space MY) := eY '' D
  have hCXc : IsCompact CX := hCc.image eX.continuous
  have hDYc : IsCompact DY := hDc.image eY.continuous
  have hCXv : Convex ℝ CX := by
    rintro x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hCv hx hy ha hb hab, ?_⟩
    simp only [map_add, map_smul]
  have hDYv : Convex ℝ DY := by
    rintro x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hDv hx hy ha hb hab, ?_⟩
    simp only [map_add, map_smul]
  have hCX0 : (0 : EquivalentSeminorm.Space MX) ∈ interior CX := by
    change 0 ∈ interior (eX.toHomeomorph '' C)
    rw [← eX.toHomeomorph.image_interior C]
    exact ⟨0, hC0, map_zero eX⟩
  have hDY0 : (0 : EquivalentSeminorm.Space MY) ∈ interior DY := by
    change 0 ∈ interior (eY.toHomeomorph '' D)
    rw [← eY.toHomeomorph.image_interior D]
    exact ⟨0, hD0, map_zero eY⟩
  let cX : frontier C ≃ frontier CX := frontierImageEquiv eX C
  let cY : frontier D ≃ frontier DY := frontierImageEquiv eY D
  have hcX (u : frontier C) : (cX u : EquivalentSeminorm.Space MX) =
      eX (u : Fin (m + 1) → ℝ) := rfl
  have hcY (u : frontier D) : (cY u : EquivalentSeminorm.Space MY) =
      eY (u : Fin (m + 1) → ℝ) := rfl
  have hcXsymm (u : frontier CX) : eX (cX.symm u : Fin (m + 1) → ℝ) =
      (u : EquivalentSeminorm.Space MX) := by
    simpa only [hcX] using congrArg
      (fun v : frontier CX => (v : EquivalentSeminorm.Space MX)) (cX.apply_symm_apply u)
  have hdistX (x y : Fin (m + 1) → ℝ) : dist (eX x) (eX y) = MX.p (x - y) := by
    rw [heX x, heX y]
    exact EquivalentSeminorm.dist_space_eq MX _ _
  have hdistY (x y : Fin (m + 1) → ℝ) : dist (eY x) (eY y) = MY.p (x - y) := by
    rw [heY x, heY y]
    exact EquivalentSeminorm.dist_space_eq MY _ _
  let Δ : frontier CX ≃ᵢ frontier DY := {
    toEquiv := cX.symm.trans (δ.trans cY)
    isometry_toFun := by
      apply isometry_iff_dist_eq.mpr
      intro u v
      change dist (cY (δ (cX.symm u))) (cY (δ (cX.symm v))) = dist u v
      calc
        dist (cY (δ (cX.symm u))) (cY (δ (cX.symm v))) =
            MY.p ((δ (cX.symm u) : Fin (m + 1) → ℝ) -
              (δ (cX.symm v) : Fin (m + 1) → ℝ)) := by
          rw [Subtype.dist_eq, hcY, hcY, hdistY]
        _ = MX.p ((cX.symm u : Fin (m + 1) → ℝ) -
            (cX.symm v : Fin (m + 1) → ℝ)) := hδ _ _
        _ = dist (eX (cX.symm u : Fin (m + 1) → ℝ))
            (eX (cX.symm v : Fin (m + 1) → ℝ)) := (hdistX _ _).symm
        _ = dist u v := by rw [hcXsymm, hcXsymm]; rfl }
  obtain ⟨K, LK, LInv, c, hLK, hLInv, _hc, _hanti, _hzero,
      hboundary, hbody, _hinterior, _hfrontier⟩ :=
    ConvexBoundary.exists_bilipschitz_extension_frontier_of_zero_mem_interior
      hCXc hCXv hCX0 hDYc hDYv hDY0 Δ
  let H : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ) :=
    eX.toHomeomorph.trans (K.trans eY.symm.toHomeomorph)
  have hH : LipschitzWith _ H :=
    (eY.symm : EquivalentSeminorm.Space MY →L[ℝ] (Fin (m + 1) → ℝ)).lipschitz.comp
      (hLK.comp (eX : (Fin (m + 1) → ℝ) →L[ℝ] EquivalentSeminorm.Space MX).lipschitz)
  have hG : LipschitzWith _ H.symm :=
    (eX.symm : EquivalentSeminorm.Space MX →L[ℝ] (Fin (m + 1) → ℝ)).lipschitz.comp
      (hLInv.comp (eY : (Fin (m + 1) → ℝ) →L[ℝ] EquivalentSeminorm.Space MY).lipschitz)
  have hHC : H '' C = D := by
    calc
      H '' C = eY.symm '' (K '' (eX '' C)) := by
        change (fun x => eY.symm (K (eX x))) '' C = _
        simp only [Set.image_image, Function.comp_def]
      _ = eY.symm '' DY := by rw [hbody]
      _ = D := eY.symm_image_image D
  have hHI : H '' interior C = interior D := by
    rw [H.image_interior C, hHC]
  have hboundaryH : ∀ u : frontier C,
      H (u : Fin (m + 1) → ℝ) = (δ u : Fin (m + 1) → ℝ) := by
    intro u
    have hd : (Δ (cX u) : EquivalentSeminorm.Space MY) =
        eY (δ u : Fin (m + 1) → ℝ) := by
      change (cY (δ (cX.symm (cX u))) : EquivalentSeminorm.Space MY) = _
      rw [cX.symm_apply_apply, hcY]
    change eY.symm (K (eX (u : Fin (m + 1) → ℝ))) = (δ u : Fin (m + 1) → ℝ)
    rw [← hcX u, hboundary (cX u), hd, eY.symm_apply_apply]
  exact exists_sign_derivativeAverageOn_eq_of_bilipschitz_frontier_extension
    hCc hCv ⟨0, hC0⟩ hDc hDv ⟨0, hD0⟩ δ H hH hG hHI hboundaryH

end Plucker

namespace PluckerBody

/-- One fixed-sign transfer and the actual same-map extension witness imply
inclusion of the whole target weighted body. Closedness and sign stability
are ordinary explicit inputs from the separately owned weighted-body theory. -/
theorem weightedBody_subset_of_frontier_transfer
    {m : ℕ}
    (MX MY : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)))
    (N : ℕ)
    (hclosed : IsClosed (weightedBody MX (volume C).toReal N))
    (hneg : ∀ z : Matrix.MaximalMinorIndex (m + 1) (Fin N) → ℝ,
      z ∈ weightedBody MX (volume C).toReal N →
        -z ∈ weightedBody MX (volume C).toReal N)
    {s : ℝ} (hpm : s = 1 ∨ s = -1)
    (htransfer :
      ∀ (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
        (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F →
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) →
        Plucker.derivativeAverageOn C F =
          s • Matrix.volumeScaledMaximalMinors (volume D).toReal A) :
    weightedBody MY (volume D).toReal N ⊆ weightedBody MX (volume C).toReal N := by
  have hraw : weightedGenerators MY (volume D).toReal N ⊆
      weightedBody MX (volume C).toReal N := by
    rintro z ⟨A, hA, hz⟩
    obtain ⟨F, LF, hFLip, _hinc, htrace, _hderiv, _hint, hmem⟩ :=
      Plucker.exists_extension_with_derivativeAverageOn_mem_of_isClosed
        MX MY hCc hCv hC0 hDc hDv hD0 δ hδ A hA hclosed
    have hsigned : s • Matrix.volumeScaledMaximalMinors (volume D).toReal A ∈
        weightedBody MX (volume C).toReal N :=
      (htransfer A F LF hFLip htrace) ▸ hmem
    have hpositive : Matrix.volumeScaledMaximalMinors (volume D).toReal A ∈
        weightedBody MX (volume C).toReal N := by
      rcases hpm with rfl | rfl
      · simpa only [one_smul] using hsigned
      · have hminus : -Matrix.volumeScaledMaximalMinors (volume D).toReal A ∈
            weightedBody MX (volume C).toReal N := by
          simpa only [neg_one_smul] using hsigned
        simpa only [neg_neg] using hneg _ hminus
    rcases hz with rfl | rfl
    · exact hpositive
    · exact hneg _ hpositive
  exact convexHull_min hraw (convex_convexHull ℝ _)

/-- Coordinate body equality assembled from the genuine radial comparison,
both fixed-sign transfers, and the same-map extension witness in each
direction. Only the C00 model identifications and the B01 closedness/sign
stability facts remain explicit; no other geometric certificate is assumed. -/
theorem weightedBody_eq_of_frontier_isometry_of_model_equiv
    {m : ℕ}
    (MX MY : EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)))
    (eX : (Fin (m + 1) → ℝ) ≃L[ℝ] EquivalentSeminorm.Space MX)
    (eY : (Fin (m + 1) → ℝ) ≃L[ℝ] EquivalentSeminorm.Space MY)
    (heX : ∀ x : Fin (m + 1) → ℝ, eX x = (show EquivalentSeminorm.Space MX from x))
    (heY : ∀ x : Fin (m + 1) → ℝ, eY x = (show EquivalentSeminorm.Space MY from x))
    (N : ℕ)
    (hclosedX : IsClosed (weightedBody MX (volume C).toReal N))
    (hclosedY : IsClosed (weightedBody MY (volume D).toReal N))
    (hnegX : ∀ z : Matrix.MaximalMinorIndex (m + 1) (Fin N) → ℝ,
      z ∈ weightedBody MX (volume C).toReal N →
        -z ∈ weightedBody MX (volume C).toReal N)
    (hnegY : ∀ z : Matrix.MaximalMinorIndex (m + 1) (Fin N) → ℝ,
      z ∈ weightedBody MY (volume D).toReal N →
        -z ∈ weightedBody MY (volume D).toReal N) :
    weightedBody MX (volume C).toReal N = weightedBody MY (volume D).toReal N := by
  have hδinv : ∀ u v : frontier D,
      MX.p ((δ.symm u : Fin (m + 1) → ℝ) - (δ.symm v : Fin (m + 1) → ℝ)) =
        MY.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)) := by
    intro u v
    simpa only [δ.apply_symm_apply] using (hδ (δ.symm u) (δ.symm v)).symm
  obtain ⟨s, hpm, htransfer⟩ :=
    Plucker.exists_sign_derivativeAverageOn_eq_of_frontier_isometry_of_model_equiv
      MX MY hCc hCv hC0 hDc hDv hD0 δ hδ eX eY heX heY
  obtain ⟨t, htpm, hback⟩ :=
    Plucker.exists_sign_derivativeAverageOn_eq_of_frontier_isometry_of_model_equiv
      MY MX hDc hDv hD0 hCc hCv hC0 δ.symm hδinv eY eX heY heX
  apply Set.Subset.antisymm
  · exact weightedBody_subset_of_frontier_transfer MY MX
      hDc hDv hD0 hCc hCv hC0 δ.symm hδinv N hclosedY hnegY htpm (hback N)
  · exact weightedBody_subset_of_frontier_transfer MX MY
      hCc hCv hC0 hDc hDv hD0 δ hδ N hclosedX hnegX hpm (htransfer N)

end PluckerBody
end MathlibAnnex

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.Plucker.exists_sign_derivativeAverageOn_eq_of_frontier_isometry
    {m : ℕ}
    (MX MY : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ))) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (N : ℕ)
        (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
        (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
        LipschitzWith LF F →
        (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
          A (δ u : Fin (m + 1) → ℝ)) →
        MathlibAnnex.Plucker.derivativeAverageOn C F =
          s • MathlibAnnex.Matrix.volumeScaledMaximalMinors (volume D).toReal A := by
  exact MathlibAnnex.Plucker.exists_sign_derivativeAverageOn_eq_of_frontier_isometry_of_model_equiv
    MX MY hCc hCv hC0 hDc hDv hD0 δ hδ
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv MX)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv MY)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv_apply MX)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv_apply MY)

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.PluckerBody.weightedBody_eq_of_frontier_isometry
    {m : ℕ}
    (MX MY : MathlibAnnex.EquivalentSeminorm (Fin (m + 1) → ℝ))
    {C D : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : Fin (m + 1) → ℝ) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Fin (m + 1) → ℝ) ∈ interior D)
    (δ : frontier C ≃ frontier D)
    (hδ : ∀ u v : frontier C,
      MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) =
        MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)))
    (N : ℕ) :
    MathlibAnnex.PluckerBody.weightedBody MX (volume C).toReal N =
      MathlibAnnex.PluckerBody.weightedBody MY (volume D).toReal N := by
  exact MathlibAnnex.PluckerBody.weightedBody_eq_of_frontier_isometry_of_model_equiv
    MX MY hCc hCv hC0 hDc hDv hD0 δ hδ
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv MX)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv MY)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv_apply MX)
    (MathlibAnnex.EquivalentSeminorm.toSpaceContinuousLinearEquiv_apply MY) N
    (MathlibAnnex.PluckerBody.isCompact_weightedBody (k := N) MX (volume C).toReal).isClosed
    (MathlibAnnex.PluckerBody.isCompact_weightedBody (k := N) MY (volume D).toReal).isClosed
    (fun z hz => MathlibAnnex.PluckerBody.weightedBody_neg MX (volume C).toReal hz)
    (fun z hz => MathlibAnnex.PluckerBody.weightedBody_neg MY (volume D).toReal hz)
