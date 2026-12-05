import MathlibAnnex.Analysis.Normed.Affine.IsometryExtension.ConvexBoundary
/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka, OpenAI
-/
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Haar-normalized volume under a specified affine isometry

The source theorem below takes an actual affine isometry equivalence and its
actual body-image equality as ordinary arguments. It does not assume that the
two independently chosen Haar measures are preserved by that equivalence.

The linear part pushes the source Haar measure to a target Haar measure. Haar
uniqueness supplies the same positive scalar for the body and the unit ball;
translation invariance removes the affine translation from the body image.

The concrete corollary below obtains this affine isometry from the received
convex-boundary theorem source. Elaboration and compilation of the present
source candidate have not been run.
-/

open scoped NNReal

open Set Metric MeasureTheory
open scoped ENNReal Topology

universe u v

/-- A compact set with nonempty ambient interior has finite positive Haar
measure, and its real-valued measure is positive. Convexity is unnecessary. -/
theorem MathlibAnnex.ConvexBoundary.measure_pos_ne_top_of_isCompact
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {C : Set X} (hCc : IsCompact C) (hCi : (interior C).Nonempty) :
    0 < μ C ∧ μ C ≠ ∞ ∧ 0 < (μ C).toReal := by
  have hpos : 0 < μ C := Measure.measure_pos_of_nonempty_interior μ hCi
  have hfinite : μ C ≠ ∞ := hCc.measure_ne_top
  exact ⟨hpos, hfinite, ENNReal.toReal_pos hpos.ne' hfinite⟩

/-- Independent Haar measures give the same body-to-unit-ball volume ratio
under a specified affine isometry equivalence carrying the body onto its
target. This theorem is independent of boundary-rigidity providers. -/
theorem MathlibAnnex.AffineIsometryEquiv.measure_div_measure_closedBall_eq_of_image_eq
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (T : X ≃ᵃⁱ[ℝ] Y)
    (μX : Measure X) (μY : Measure Y)
    [Measure.IsAddHaarMeasure μX] [Measure.IsAddHaarMeasure μY]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCi : (interior C).Nonempty)
    (himage : T '' C = D) :
    (μX C).toReal / (μX (closedBall (0 : X) 1)).toReal =
      (μY D).toReal / (μY (closedBall (0 : Y) 1)).toReal := by
  classical
  let U : X ≃ₗᵢ[ℝ] Y := T.linearIsometryEquiv
  let ν : Measure Y := μX.map U.toContinuousLinearEquiv
  letI : Measure.IsAddHaarMeasure ν := by
    change Measure.IsAddHaarMeasure (μX.map U.toContinuousLinearEquiv)
    infer_instance
  let c : ℝ≥0 := Measure.addHaarScalarFactor ν μY
  have hcNN : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μY
  have hc : 0 < (c : ℝ) := by exact_mod_cast hcNN
  have hν : ν = c • μY := Measure.isAddLeftInvariant_eq_smul ν μY
  have hscale (A : Set Y) : (ν A).toReal = (c : ℝ) * (μY A).toReal := by
    rw [hν]
    change ((c : ℝ≥0∞) * μY A).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hT (x : X) : T x = U x + T 0 := by
    simpa only [vadd_eq_add, add_zero] using T.map_vadd (0 : X) x
  have hUCmeas : MeasurableSet (U '' C) := (hCc.image U.continuous).measurableSet
  have hpushC : ν (U '' C) = μX C := by
    change (μX.map (U : X → Y)) (U '' C) = μX C
    rw [Measure.map_apply U.continuous.measurable hUCmeas]
    change μX (U ⁻¹' (U '' C)) = μX C
    rw [Set.preimage_image_eq C U.injective]
  have htranslate : (fun y : Y => T 0 + y) ⁻¹' D = U '' C := by
    ext y
    constructor
    · intro hy
      have hyD : T 0 + y ∈ D := hy
      rw [← himage] at hyD
      obtain ⟨x, hx, hxy⟩ := hyD
      refine ⟨x, hx, ?_⟩
      rw [hT x] at hxy
      have h := congrArg (fun z : Y => z - T 0) hxy
      simpa only [add_sub_cancel_left, add_sub_cancel_right] using h
    · rintro ⟨x, hx, rfl⟩
      change T 0 + U x ∈ D
      rw [add_comm, ← hT x, ← himage]
      exact ⟨x, hx, rfl⟩
  have hmeasureUC : μY (U '' C) = μY D := by
    rw [← htranslate]
    exact measure_preimage_add μY (T 0) D
  have hnum : (μX C).toReal = (c : ℝ) * (μY D).toReal := by
    calc
      (μX C).toReal = (ν (U '' C)).toReal := congrArg ENNReal.toReal hpushC.symm
      _ = (c : ℝ) * (μY (U '' C)).toReal := hscale _
      _ = (c : ℝ) * (μY D).toReal := by rw [hmeasureUC]
  have hpushB : ν (closedBall (0 : Y) 1) = μX (closedBall (0 : X) 1) := by
    change (μX.map (U : X → Y)) (closedBall (0 : Y) 1) = _
    rw [Measure.map_apply U.continuous.measurable isClosed_closedBall.measurableSet]
    change μX (U ⁻¹' closedBall (0 : Y) 1) = _
    rw [U.preimage_closedBall, map_zero]
  have hden : (μX (closedBall (0 : X) 1)).toReal =
      (c : ℝ) * (μY (closedBall (0 : Y) 1)).toReal := by
    calc
      (μX (closedBall (0 : X) 1)).toReal =
          (ν (closedBall (0 : Y) 1)).toReal := congrArg ENNReal.toReal hpushB.symm
      _ = (c : ℝ) * (μY (closedBall (0 : Y) 1)).toReal := hscale _
  -- Both numerators and both denominators are actually finite and positive.
  have hDc : IsCompact D := by
    rw [← himage]
    exact hCc.image T.continuous
  have hDi : (interior D).Nonempty := by
    rw [← himage]
    change (interior (T.toHomeomorph '' C)).Nonempty
    rw [← T.toHomeomorph.image_interior C]
    exact hCi.image T
  have hCmeasure :=
    MathlibAnnex.ConvexBoundary.measure_pos_ne_top_of_isCompact μX hCc hCi
  have hDmeasure :=
    MathlibAnnex.ConvexBoundary.measure_pos_ne_top_of_isCompact μY hDc hDi
  have hXBpos : 0 < μX (closedBall (0 : X) 1) :=
    Metric.measure_closedBall_pos μX (0 : X) (by norm_num)
  have hXBfinite : μX (closedBall (0 : X) 1) ≠ ∞ :=
    (isCompact_closedBall (0 : X) 1).measure_ne_top
  have hXBreal : 0 < (μX (closedBall (0 : X) 1)).toReal :=
    ENNReal.toReal_pos hXBpos.ne' hXBfinite
  have hYBpos : 0 < μY (closedBall (0 : Y) 1) :=
    Metric.measure_closedBall_pos μY (0 : Y) (by norm_num)
  have hYBfinite : μY (closedBall (0 : Y) 1) ≠ ∞ :=
    (isCompact_closedBall (0 : Y) 1).measure_ne_top
  have hYBreal : 0 < (μY (closedBall (0 : Y) 1)).toReal :=
    ENNReal.toReal_pos hYBpos.ne' hYBfinite
  have hXratio : 0 < (μX C).toReal / (μX (closedBall (0 : X) 1)).toReal :=
    div_pos hCmeasure.2.2 hXBreal
  have hYratio : 0 < (μY D).toReal / (μY (closedBall (0 : Y) 1)).toReal :=
    div_pos hDmeasure.2.2 hYBreal
  rw [hnum, hden]
  field_simp [hc.ne', hYBreal.ne'] <;> ring

/-! Concrete source composition after controller receipt of all W01 lanes.
Elaboration, compilation and compiled axiom audit remain NOT_RUN. -/

theorem MathlibAnnex.IsometryEquiv.measure_div_measure_closedBall_eq_of_convex_frontier
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μX : MeasureTheory.Measure X) (μY : MeasureTheory.Measure Y)
    [MeasureTheory.Measure.IsAddHaarMeasure μX]
    [MeasureTheory.Measure.IsAddHaarMeasure μY]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (Δ : frontier C ≃ᵢ frontier D) :
    (μX C).toReal / (μX (Metric.closedBall (0 : X) 1)).toReal =
      (μY D).toReal / (μY (Metric.closedBall (0 : Y) 1)).toReal := by
  obtain ⟨T, hTboundary, hTimage, hTunique⟩ :=
    MathlibAnnex.IsometryEquiv.exists_affine_extension_of_convex_frontier
      hCc hCv hCi hDc hDv hDi Δ
  exact MathlibAnnex.AffineIsometryEquiv.measure_div_measure_closedBall_eq_of_image_eq
    T μX μY hCc hCi hTimage
