import MathlibAnnex.Analysis.Convex.PluckerBody.Weighted
import MathlibAnnex.Analysis.Normed.Plucker.Weighted
import MathlibAnnex.Analysis.Calculus.FDeriv.SeminormBound
import MathlibAnnex.Analysis.Normed.Module.EquivalentSeminorm.Transport
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Weighted derivative averages on compact sets

The reference Pi norm, derivative and volume are retained throughout. McShane
extension uses the metric of `EquivalentSeminorm.Space` on an arbitrary subset;
no identification of the two topologies or of their frontier operations occurs.

The closedness of the weighted contraction body is an explicit hypothesis in
the intermediate extension theorem. The concrete theorem below now consumes
the received compactness provider in the separate weighted-body module.

Source origin: the proofs of compact integrability and model-metric extension
adapt the pinned Annex `Plucker/Average.lean` and `Plucker/BoundaryExtension.lean`.
The shared definitions are imported without modification.
-/

open scoped NNReal

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Topology

namespace MathlibAnnex.Matrix

/-- Continuity of maximal minors with an arbitrary independent scalar weight. -/
theorem continuous_volumeScaledMaximalMinors {n N : ℕ} (w : ℝ) :
    Continuous (volumeScaledMaximalMinors w :
      ((Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) → (MaximalMinorIndex n (Fin N) → ℝ)) := by
  have hmatrix : Continuous (fun A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) =>
      LinearMap.toMatrix' A.toLinearMap) := by
    apply continuous_matrix
    intro i j
    change Continuous fun A : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) => A (Pi.single j 1) i
    fun_prop
  exact ((continuous_maximalMinors (n := n) (ι := Fin N)).comp hmatrix).const_smul w

end MathlibAnnex.Matrix

namespace MathlibAnnex.Plucker

/-- Positive finite coordinate volume, with no relation to a norm unit ball. -/
theorem volume_toReal_pos_of_isCompact_of_interior_nonempty {n : ℕ}
    {C : Set (Fin n → ℝ)} (hCc : IsCompact C) (hCi : (interior C).Nonempty) :
    0 < (volume C).toReal := by
  exact ENNReal.toReal_pos
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior volume hCi).ne'
    hCc.measure_ne_top

/-- Normalization of the restricted coordinate volume is a probability measure. -/
theorem isProbabilityMeasure_normalized_volume {n : ℕ} (C : Set (Fin n → ℝ))
    (hpos : 0 < volume C) (hfinite : volume C ≠ ∞) :
    IsProbabilityMeasure ((volume C)⁻¹ • volume.restrict C) := by
  constructor
  simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite

/-- Normalization preserves precisely the almost-everywhere predicates on the body. -/
theorem ae_normalized_volume_iff {n : ℕ} (C : Set (Fin n → ℝ))
    (hpos : 0 < volume C) (hfinite : volume C ≠ ∞)
    (P : (Fin n → ℝ) → Prop) :
    (∀ᵐ x ∂((volume C)⁻¹ • volume.restrict C), P x) ↔
      ∀ᵐ x ∂volume.restrict C, P x := by
  have hinv : (volume C)⁻¹ ≠ 0 := by
    intro h
    have hmul := ENNReal.inv_mul_cancel hpos.ne' hfinite
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  exact Measure.ae_ennreal_smul_measure_iff hinv

/-- The set average is literally integration against normalized restricted volume. -/
theorem derivativeAverageOn_eq_integral_normalized_volume {n N : ℕ}
    (C : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin N → ℝ)) :
    derivativeAverageOn C F =
      ∫ x, weightedDerivativeGenerator (volume C).toReal F x
        ∂((volume C)⁻¹ • volume.restrict C) := by
  exact setAverage_eq' volume (weightedDerivativeGenerator (volume C).toReal F) C

/-- Integrability on the body also gives integrability for the normalized measure. -/
theorem integrable_weightedDerivativeGenerator_normalized_volume {n N : ℕ}
    {C : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin N → ℝ)}
    (hint : IntegrableOn (weightedDerivativeGenerator (volume C).toReal F) C volume) :
    Integrable (weightedDerivativeGenerator (volume C).toReal F)
      ((volume C)⁻¹ • volume.restrict C) := by
  simpa only [Measure.restrict_apply_univ] using hint.to_average

/-- A contractive derivative produces the positive signed raw generator. -/
theorem weightedDerivativeGenerator_mem_weightedGenerators {n N : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (w : ℝ)
    (F : (Fin n → ℝ) → (Fin N → ℝ)) {x : Fin n → ℝ}
    (hx : M.IsContraction (fderiv ℝ F x)) :
    weightedDerivativeGenerator w F x ∈ PluckerBody.weightedGenerators M w N := by
  exact ⟨fderiv ℝ F x, hx, Or.inl rfl⟩

/-- Lipschitz derivatives have integrable independently weighted maximal minors
on every compact subset, including source dimension zero. -/
theorem integrableOn_weightedDerivativeGenerator_compact {n N : ℕ} (w : ℝ)
    {f : (Fin n → ℝ) → (Fin N → ℝ)}
    (hf : ∃ L : ℝ≥0, LipschitzWith L f)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    IntegrableOn (weightedDerivativeGenerator w f) K volume := by
  rcases hf with ⟨L, hL⟩
  let B : Set ((Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) := Metric.closedBall 0 (L : ℝ)
  have hB : IsCompact B := by
    simpa [B] using
      (isCompact_closedBall (0 : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) (L : ℝ))
  have hP : IsCompact (Matrix.volumeScaledMaximalMinors w '' B) :=
    hB.image (Matrix.continuous_volumeScaledMaximalMinors w)
  have hmeas : StronglyMeasurable (weightedDerivativeGenerator w f) :=
    ((Matrix.continuous_volumeScaledMaximalMinors w).measurable.comp
      (measurable_fderiv ℝ f)).stronglyMeasurable
  have hmem : ∀ᵐ x ∂volume.restrict K,
      weightedDerivativeGenerator w f x ∈ Matrix.volumeScaledMaximalMinors w '' B :=
    Filter.Eventually.of_forall fun x => by
      refine ⟨fderiv ℝ f x, ?_, rfl⟩
      change fderiv ℝ f x ∈ Metric.closedBall 0 (L : ℝ)
      rw [Metric.mem_closedBall]
      simpa only [dist_zero_right] using norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x)
  rcases hP.isBounded.subset_closedBall
      (0 : Matrix.MaximalMinorIndex n (Fin N) → ℝ) with ⟨b, hb⟩
  have hnorm : ∀ᵐ x ∂volume.restrict K, ‖weightedDerivativeGenerator w f x‖ ≤ max b 0 := by
    filter_upwards [hmem] with x hx
    have hxb : ‖weightedDerivativeGenerator w f x‖ ≤ b := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb hx
    exact hxb.trans (le_max_left _ _)
  exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hK.measure_ne_top)
    hmeas.aestronglyMeasurable (max b 0) hnorm

/-- The unweighted vector of maximal minors is integrable on any compact body. -/
theorem integrableOn_maximalMinors_fderiv_of_lipschitzWith {n N : ℕ}
    {f : (Fin n → ℝ) → (Fin N → ℝ)} {L : ℝ≥0} (hf : LipschitzWith L f)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    IntegrableOn (fun x => Matrix.maximalMinors
      (LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap)) K volume := by
  have hi := integrableOn_weightedDerivativeGenerator_compact (1 : ℝ) ⟨L, hf⟩ hK
  apply hi.congr_fun (fun x _ => ?_) hK.measurableSet
  simp only [weightedDerivativeGenerator, Matrix.volumeScaledMaximalMinors, one_smul]

/-- Cancellation of the independent volume weight with the set-average normalization. -/
theorem derivativeAverageOn_eq_integral_maximalMinors
    {n N : ℕ} (C : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin N → ℝ))
    (hpos : 0 < volume C) (hfinite : volume C ≠ ∞)
    (hint : IntegrableOn (fun x => MathlibAnnex.Matrix.maximalMinors
      (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap)) C volume) :
    MathlibAnnex.Plucker.derivativeAverageOn C F =
      ∫ x in C, MathlibAnnex.Matrix.maximalMinors
        (LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap) ∂volume := by
  have hreal : (volume C).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfinite).ne'
  unfold derivativeAverageOn weightedDerivativeGenerator Matrix.volumeScaledMaximalMinors
  rw [setAverage_eq, measureReal_def, integral_smul, smul_smul,
    inv_mul_cancel₀ hreal, one_smul]

/-- Average membership with the exact closedness input supplied by the weighted-body provider. -/
theorem derivativeAverageOn_mem_weightedBody_of_isClosed {n N : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) {C : Set (Fin n → ℝ)}
    (hpos : 0 < volume C) (hfinite : volume C ≠ ∞)
    (hclosed : IsClosed (PluckerBody.weightedBody M (volume C).toReal N))
    {F : (Fin n → ℝ) → (Fin N → ℝ)}
    (hcontract : ∀ᵐ x ∂volume.restrict C, M.IsContraction (fderiv ℝ F x))
    (hint : IntegrableOn (weightedDerivativeGenerator (volume C).toReal F) C volume) :
    derivativeAverageOn C F ∈ PluckerBody.weightedBody M (volume C).toReal N := by
  apply (convex_convexHull ℝ
    (PluckerBody.weightedGenerators M (volume C).toReal N)).set_average_mem
    hclosed hpos.ne' hfinite
  · filter_upwards [hcontract] with x hx
    exact subset_convexHull ℝ _
      (weightedDerivativeGenerator_mem_weightedGenerators M (volume C).toReal F hx)
  · exact hint

/-- Extension from any reference subset, performed with the model metric.
No topology or frontier on the model carrier is identified with the reference one. -/
theorem exists_seminorm_lipschitz_extension {n N : ℕ}
    (M : EquivalentSeminorm (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    (g : S → (Fin N → ℝ))
    (hg : ∀ u v : S, ‖g u - g v‖ ≤ M.p ((u : Fin n → ℝ) - (v : Fin n → ℝ))) :
    ∃ (F : (Fin n → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
      LipschitzWith LF F ∧
      (∀ x y : Fin n → ℝ, ‖F x - F y‖ ≤ M.p (x - y)) ∧
      (∀ u : S, F (u : Fin n → ℝ) = g u) := by
  classical
  let S' : Set (EquivalentSeminorm.Space M) :=
    {x | (show Fin n → ℝ from x) ∈ S}
  let g' : EquivalentSeminorm.Space M → (Fin N → ℝ) :=
    fun x => if hx : (show Fin n → ℝ from x) ∈ S then g ⟨_, hx⟩ else 0
  have hg' : LipschitzOnWith 1 g' S' := by
    refine LipschitzOnWith.mk_one ?_
    intro x hx y hy
    have hx' : (show Fin n → ℝ from x) ∈ S := hx
    have hy' : (show Fin n → ℝ from y) ∈ S := hy
    calc
      dist (g' x) (g' y) =
          ‖g ⟨(show Fin n → ℝ from x), hx'⟩ -
            g ⟨(show Fin n → ℝ from y), hy'⟩‖ := by
        simp only [g', dif_pos hx', dif_pos hy', dist_eq_norm]
      _ ≤ M.p ((show Fin n → ℝ from x) - (show Fin n → ℝ from y)) :=
        hg _ _
      _ = dist x y := (M.dist_space_eq x y).symm
  obtain ⟨G, hG, hGeq⟩ := hg'.extend_pi
  let F : (Fin n → ℝ) → (Fin N → ℝ) := fun x => G (show EquivalentSeminorm.Space M from x)
  have hinc : ∀ x y : Fin n → ℝ, ‖F x - F y‖ ≤ M.p (x - y) := by
    intro x y
    have h := hG.dist_le_mul
      (show EquivalentSeminorm.Space M from x) (show EquivalentSeminorm.Space M from y)
    rw [EquivalentSeminorm.dist_space_eq (M := M)] at h
    simpa only [F, NNReal.coe_one, one_mul, dist_eq_norm] using h
  have hLF : LipschitzWith ⟨M.upper, M.upper_pos.le⟩ F :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_eq_norm]
      change _ ≤ M.upper * ‖x - y‖
      exact (hinc x y).trans (M.le_upper (x - y))
  refine ⟨F, ⟨M.upper, M.upper_pos.le⟩, hLF, hinc, ?_⟩
  intro u
  have hu : (show EquivalentSeminorm.Space M from u.val) ∈ S' := u.property
  simpa only [F, g', dif_pos u.property] using (hGeq hu).symm

/-- One extension retains all analytic fields; only weighted-body closedness is external. -/
theorem exists_extension_with_derivativeAverageOn_mem_of_isClosed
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
    {N : ℕ} (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
    (hA : MY.IsContraction A)
    (hclosed : IsClosed (PluckerBody.weightedBody MX (volume C).toReal N)) :
    ∃ (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
      LipschitzWith LF F ∧
      (∀ x y : Fin (m + 1) → ℝ, ‖F x - F y‖ ≤ MX.p (x - y)) ∧
      (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
        A (δ u : Fin (m + 1) → ℝ)) ∧
      (∀ᵐ x ∂volume.restrict C, MX.IsContraction (fderiv ℝ F x)) ∧
      IntegrableOn (MathlibAnnex.Plucker.weightedDerivativeGenerator (volume C).toReal F)
        C volume ∧
      MathlibAnnex.Plucker.derivativeAverageOn C F ∈
        MathlibAnnex.PluckerBody.weightedBody MX (volume C).toReal N := by
  let g : frontier C → (Fin N → ℝ) := fun u => A (δ u : Fin (m + 1) → ℝ)
  have hg : ∀ u v : frontier C, ‖g u - g v‖ ≤
      MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)) := by
    intro u v
    calc
      ‖g u - g v‖ = ‖A ((δ u : Fin (m + 1) → ℝ) -
          (δ v : Fin (m + 1) → ℝ))‖ := by rw [map_sub]
      _ ≤ MY.p ((δ u : Fin (m + 1) → ℝ) - (δ v : Fin (m + 1) → ℝ)) := hA _
      _ = MX.p ((u : Fin (m + 1) → ℝ) - (v : Fin (m + 1) → ℝ)) := hδ u v
  obtain ⟨F, LF, hF, hinc, htrace⟩ := exists_seminorm_lipschitz_extension MX (frontier C) g hg
  have hcontract : ∀ᵐ x ∂volume.restrict C, MX.IsContraction (fderiv ℝ F x) :=
    FDeriv.ae_norm_apply_le_seminorm_of_lipschitz MX.p
      ⟨MX.upper, MX.upper_pos.le⟩ MX.le_upper hinc C
  have hint : IntegrableOn (weightedDerivativeGenerator (volume C).toReal F) C volume :=
    integrableOn_weightedDerivativeGenerator_compact _ ⟨LF, hF⟩ hCc
  have hpos : 0 < volume C :=
    MeasureTheory.Measure.measure_pos_of_nonempty_interior volume ⟨0, hC0⟩
  refine ⟨F, LF, hF, hinc, htrace, hcontract, hint, ?_⟩
  exact derivativeAverageOn_mem_weightedBody_of_isClosed MX hpos hCc.measure_ne_top
    hclosed hcontract hint

end MathlibAnnex.Plucker

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.Plucker.exists_extension_with_derivativeAverageOn_mem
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
    {N : ℕ} (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin N → ℝ))
    (hA : MY.IsContraction A) :
    ∃ (F : (Fin (m + 1) → ℝ) → (Fin N → ℝ)) (LF : ℝ≥0),
      LipschitzWith LF F ∧
      (∀ x y : Fin (m + 1) → ℝ, ‖F x - F y‖ ≤ MX.p (x - y)) ∧
      (∀ u : frontier C, F (u : Fin (m + 1) → ℝ) =
        A (δ u : Fin (m + 1) → ℝ)) ∧
      (∀ᵐ x ∂volume.restrict C, MX.IsContraction (fderiv ℝ F x)) ∧
      IntegrableOn (MathlibAnnex.Plucker.weightedDerivativeGenerator (volume C).toReal F)
        C volume ∧
      MathlibAnnex.Plucker.derivativeAverageOn C F ∈
        MathlibAnnex.PluckerBody.weightedBody MX (volume C).toReal N := by
  exact MathlibAnnex.Plucker.exists_extension_with_derivativeAverageOn_mem_of_isClosed
    MX MY hCc hCv hC0 hDc hDv hD0 δ hδ A hA
    (MathlibAnnex.PluckerBody.isCompact_weightedBody (k := N) MX (volume C).toReal).isClosed
