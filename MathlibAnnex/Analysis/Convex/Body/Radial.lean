import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Radial comparison of convex boundaries

The gauge is used only with nonnegative scalar homogeneity. The convex sets need
not be symmetric, and no gauge is installed as a seminorm. The map constructed
below is the radial map in the manuscript; it extends the specified boundary
isometry pointwise. Its inverse is the same construction for the inverse map.

Source provenance: new proof for the convex-boundary generalization. The layout
of the inverse and Hausdorff-dimension arguments follows the public Annex sphere
radial comparison (v0.6.2, Apache-2.0); all gauge and metric APIs are from the
pinned mathlib. This file is an uncompiled source candidate.
-/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped Topology ENNReal NNReal

universe u v

namespace MathlibAnnex.ConvexBoundary
variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {C : Set X} {D : Set Y}

/-- A compact set containing a neighbourhood of zero has strictly positive gauge
away from zero. No symmetry is used. -/
theorem gauge_pos_of_ne_zero (hCc : IsCompact C)
    (hC0 : (0 : X) ∈ interior C) {x : X} (hx : x ≠ 0) :
    0 < gauge C x := by
  obtain ⟨R, hR, hRC⟩ := hCc.isBounded.exists_pos_norm_le
  have hsub : C ⊆ Metric.closedBall (0 : X) R := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRC z hz
  have hg := le_gauge_of_subset_closedBall
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hC0)) hR.le hsub (x := x)
  exact (div_pos (norm_pos_iff.mpr hx) hR).trans_le hg

/-- Normalize a nonzero point by the gauge, landing on the actual convex boundary. -/
def gaugeNormalize (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (x : X) (hx : x ≠ 0) : frontier C :=
  ⟨(gauge C x)⁻¹ • x, by
    apply (gauge_eq_one_iff_mem_frontier hCv
      (mem_interior_iff_mem_nhds.mp hC0)).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (gauge_nonneg x)), smul_eq_mul]
    exact inv_mul_cancel₀ (gauge_pos_of_ne_zero hCc hC0 hx).ne'⟩

@[simp] theorem coe_gaugeNormalize (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (x : X) (hx : x ≠ 0) :
    (gaugeNormalize hCc hCv hC0 x hx : X) = (gauge C x)⁻¹ • x := rfl

/-- Radial coordinates reconstruct the original nonzero point. -/
theorem gauge_smul_gaugeNormalize (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (x : X) (hx : x ≠ 0) :
    gauge C x • (gaugeNormalize hCc hCv hC0 x hx : X) = x := by
  rw [coe_gaugeNormalize, smul_smul,
    mul_inv_cancel₀ (gauge_pos_of_ne_zero hCc hC0 hx).ne', one_smul]

/-- Every boundary point has gauge one. -/
theorem gauge_frontier (hCv : Convex ℝ C) (hC0 : (0 : X) ∈ interior C)
    (a : frontier C) : gauge C (a : X) = 1 :=
  (gauge_eq_one_iff_mem_frontier hCv (mem_interior_iff_mem_nhds.mp hC0)).mpr a.property

/-- The origin is excluded from the boundary by the interior hypothesis. -/
theorem frontier_ne_zero (hCv : Convex ℝ C) (hC0 : (0 : X) ∈ interior C)
    (a : frontier C) : (a : X) ≠ 0 := by
  intro ha
  have h := gauge_frontier hCv hC0 a
  rw [ha, gauge_zero] at h
  exact zero_ne_one h

@[simp] theorem gaugeNormalize_frontier (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (a : frontier C) :
    gaugeNormalize hCc hCv hC0 (a : X) (frontier_ne_zero hCv hC0 a) = a := by
  apply Subtype.ext
  simp only [coe_gaugeNormalize, gauge_frontier hCv hC0 a, inv_one, one_smul]

/-- The homogeneous extension of the specified boundary isometry. -/
def radialExtension (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (Δ : frontier C ≃ᵢ frontier D) (x : X) : Y := by
  classical
  exact if hx : x = 0 then 0 else
    gauge C x • (Δ (gaugeNormalize hCc hCv hC0 x hx) : Y)

@[simp] theorem radialExtension_zero (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (Δ : frontier C ≃ᵢ frontier D) :
    radialExtension hCc hCv hC0 Δ 0 = 0 := by
  simp [radialExtension]

theorem radialExtension_of_ne_zero (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (Δ : frontier C ≃ᵢ frontier D)
    {x : X} (hx : x ≠ 0) :
    radialExtension hCc hCv hC0 Δ x =
      gauge C x • (Δ (gaugeNormalize hCc hCv hC0 x hx) : Y) := by
  simp [radialExtension, hx]

/-- The radial extension agrees pointwise with the same boundary isometry. -/
@[simp] theorem radialExtension_frontier (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (Δ : frontier C ≃ᵢ frontier D)
    (a : frontier C) : radialExtension hCc hCv hC0 Δ (a : X) = (Δ a : Y) := by
  rw [radialExtension_of_ne_zero hCc hCv hC0 Δ (frontier_ne_zero hCv hC0 a),
    gaugeNormalize_frontier, gauge_frontier hCv hC0 a, one_smul]

/-- The target gauge of the radial image is the source gauge. -/
@[simp] theorem gauge_radialExtension (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDv : Convex ℝ D)
    (hD0 : (0 : Y) ∈ interior D) (Δ : frontier C ≃ᵢ frontier D) (x : X) :
    gauge D (radialExtension hCc hCv hC0 Δ x) = gauge C x := by
  by_cases hx : x = 0
  · subst x
    simp
  · rw [radialExtension_of_ne_zero hCc hCv hC0 Δ hx,
      gauge_smul_of_nonneg (gauge_nonneg x), smul_eq_mul,
      gauge_frontier hDv hD0, mul_one]

/-- The extensions associated with inverse boundary isometries are global inverses. -/
theorem radialExtension_leftInverse (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Y) ∈ interior D) (Δ : frontier C ≃ᵢ frontier D) :
    LeftInverse (radialExtension hDc hDv hD0 Δ.symm)
      (radialExtension hCc hCv hC0 Δ) := by
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  have hg : 0 < gauge C x := gauge_pos_of_ne_zero hCc hC0 hx
  have hHx : radialExtension hCc hCv hC0 Δ x ≠ 0 := by
    intro hzero
    have hh := gauge_radialExtension hCc hCv hC0 hDv hD0 Δ x
    rw [hzero, gauge_zero] at hh
    exact hg.ne' hh.symm
  have hdir :
      gaugeNormalize hDc hDv hD0 (radialExtension hCc hCv hC0 Δ x) hHx =
        Δ (gaugeNormalize hCc hCv hC0 x hx) := by
    apply Subtype.ext
    rw [coe_gaugeNormalize, gauge_radialExtension hCc hCv hC0 hDv hD0 Δ x,
      radialExtension_of_ne_zero hCc hCv hC0 Δ hx, smul_smul,
      inv_mul_cancel₀ hg.ne', one_smul]
  rw [radialExtension_of_ne_zero hDc hDv hD0 Δ.symm hHx,
    gauge_radialExtension hCc hCv hC0 hDv hD0 Δ x, hdir, Δ.symm_apply_apply]
  exact gauge_smul_gaugeNormalize hCc hCv hC0 x hx

private theorem norm_sub_boundary_image (Δ : frontier C ≃ᵢ frontier D)
    (a b : frontier C) : ‖(Δ a : Y) - (Δ b : Y)‖ = ‖(a : X) - (b : X)‖ := by
  have hy : dist (Δ a : Y) (Δ b : Y) = dist a b := by
    simpa only [Function.comp_apply] using
      (((isometry_subtype_coe : Isometry ((↑) : frontier D → Y)).comp Δ.isometry).dist_eq a b)
  have hx : dist (a : X) (b : X) = dist a b :=
    (isometry_subtype_coe : Isometry ((↑) : frontier C → X)).dist_eq a b
  simpa only [dist_eq_norm] using hy.trans hx.symm

private theorem radialExtension_norm_le (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D)
    (Δ : frontier C ≃ᵢ frontier D) {S : ℝ}
    (hS : 0 ≤ S) (hSD : ∀ y ∈ D, ‖y‖ ≤ S)
    {K : ℝ≥0} (hK : LipschitzWith K (gauge C)) (x : X) :
    ‖radialExtension hCc hCv hC0 Δ x‖ ≤ S * (K : ℝ) * ‖x‖ := by
  have hbound : gauge C x ≤ (K : ℝ) * ‖x‖ := by
    have hh := hK.dist_le_mul x 0
    simpa only [gauge_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (gauge_nonneg x)] using hh
  by_cases hx : x = 0
  · subst x
    simp
  · rw [radialExtension_of_ne_zero hCc hCv hC0 Δ hx, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (gauge_nonneg x)]
    have hb := hSD _ (hDc.isClosed.frontier_subset
      (Δ (gaugeNormalize hCc hCv hC0 x hx)).property)
    calc
      gauge C x * ‖(Δ (gaugeNormalize hCc hCv hC0 x hx) : Y)‖ ≤
          gauge C x * S := mul_le_mul_of_nonneg_left hb (gauge_nonneg x)
      _ ≤ ((K : ℝ) * ‖x‖) * S := mul_le_mul_of_nonneg_right hbound hS
      _ = S * (K : ℝ) * ‖x‖ := by ring

/-- A quantitative gauge-radial estimate from a gauge Lipschitz constant and two
outer radii. The proof does not require an ordering of the two radial parameters. -/
theorem radialExtension_dist_le (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D)
    (Δ : frontier C ≃ᵢ frontier D) {R S : ℝ}
    (hR : 0 ≤ R) (hRC : ∀ x ∈ C, ‖x‖ ≤ R)
    (hS : 0 ≤ S) (hSD : ∀ y ∈ D, ‖y‖ ≤ S)
    {K : ℝ≥0} (hK : LipschitzWith K (gauge C)) (x y : X) :
    ‖radialExtension hCc hCv hC0 Δ x - radialExtension hCc hCv hC0 Δ y‖ ≤
      (1 + (R + S) * (K : ℝ)) * ‖x - y‖ := by
  by_cases hx : x = 0
  · subst x
    have hlarge : S * (K : ℝ) * ‖y‖ ≤
        (1 + (R + S) * (K : ℝ)) * ‖y‖ := by
      nlinarith [norm_nonneg y,
        mul_nonneg hR (mul_nonneg K.coe_nonneg (norm_nonneg y))]
    simpa only [radialExtension_zero, zero_sub, norm_neg] using
      (radialExtension_norm_le hCc hCv hC0 hDc Δ hS hSD hK y).trans hlarge
  by_cases hy : y = 0
  · subst y
    have hlarge : S * (K : ℝ) * ‖x‖ ≤
        (1 + (R + S) * (K : ℝ)) * ‖x‖ := by
      nlinarith [norm_nonneg x,
        mul_nonneg hR (mul_nonneg K.coe_nonneg (norm_nonneg x))]
    simpa only [radialExtension_zero, sub_zero] using
      (radialExtension_norm_le hCc hCv hC0 hDc Δ hS hSD hK x).trans hlarge
  let u : frontier C := gaugeNormalize hCc hCv hC0 x hx
  let v : frontier C := gaugeNormalize hCc hCv hC0 y hy
  have hux : gauge C x • (u : X) = x := gauge_smul_gaugeNormalize hCc hCv hC0 x hx
  have hvy : gauge C y • (v : X) = y := gauge_smul_gaugeNormalize hCc hCv hC0 y hy
  have hRv : ‖(v : X)‖ ≤ R := hRC _ (hCc.isClosed.frontier_subset v.property)
  have hSv : ‖(Δ v : Y)‖ ≤ S := hSD _ (hDc.isClosed.frontier_subset (Δ v).property)
  have hdiff : |gauge C x - gauge C y| ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hK.dist_le_mul x y
  have hsplitX : gauge C x • ((u : X) - (v : X)) =
      (x - y) - (gauge C x - gauge C y) • (v : X) := by
    calc
      gauge C x • ((u : X) - (v : X)) =
          (gauge C x • (u : X) - gauge C y • (v : X)) -
            (gauge C x - gauge C y) • (v : X) := by module
      _ = (x - y) - (gauge C x - gauge C y) • (v : X) := by rw [hux, hvy]
  have hang : gauge C x * ‖(u : X) - (v : X)‖ ≤
      ‖x - y‖ + |gauge C x - gauge C y| * R := by
    calc
      gauge C x * ‖(u : X) - (v : X)‖ =
          ‖gauge C x • ((u : X) - (v : X))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gauge_nonneg x)]
      _ = ‖(x - y) - (gauge C x - gauge C y) • (v : X)‖ := by rw [hsplitX]
      _ ≤ ‖x - y‖ + ‖(gauge C x - gauge C y) • (v : X)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + |gauge C x - gauge C y| * ‖(v : X)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ + |gauge C x - gauge C y| * R := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left hRv (abs_nonneg _)) _
  have hsplitY : gauge C x • (Δ u : Y) - gauge C y • (Δ v : Y) =
      gauge C x • ((Δ u : Y) - (Δ v : Y)) +
        (gauge C x - gauge C y) • (Δ v : Y) := by module
  rw [radialExtension_of_ne_zero hCc hCv hC0 Δ hx,
    radialExtension_of_ne_zero hCc hCv hC0 Δ hy]
  change ‖gauge C x • (Δ u : Y) - gauge C y • (Δ v : Y)‖ ≤ _
  calc
    ‖gauge C x • (Δ u : Y) - gauge C y • (Δ v : Y)‖ ≤
        ‖gauge C x • ((Δ u : Y) - (Δ v : Y))‖ +
          ‖(gauge C x - gauge C y) • (Δ v : Y)‖ := by
      rw [hsplitY]
      exact norm_add_le _ _
    _ = gauge C x * ‖(u : X) - (v : X)‖ +
        |gauge C x - gauge C y| * ‖(Δ v : Y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gauge_nonneg x),
        norm_sub_boundary_image Δ, norm_smul, Real.norm_eq_abs]
    _ ≤ (‖x - y‖ + |gauge C x - gauge C y| * R) +
        |gauge C x - gauge C y| * S :=
      add_le_add hang (mul_le_mul_of_nonneg_left hSv (abs_nonneg _))
    _ = ‖x - y‖ + (R + S) * |gauge C x - gauge C y| := by ring
    _ ≤ ‖x - y‖ + (R + S) * ((K : ℝ) * ‖x - y‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiff (add_nonneg hR hS)) _
    _ = (1 + (R + S) * (K : ℝ)) * ‖x - y‖ := by ring

/-- The gauge radial extension is globally Lipschitz. -/
theorem exists_lipschitzWith_radialExtension (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ L : ℝ≥0, LipschitzWith L (radialExtension hCc hCv hC0 Δ) := by
  obtain ⟨R, hR, hRC⟩ := hCc.isBounded.exists_pos_norm_le
  obtain ⟨S, hS, hSD⟩ := hDc.isBounded.exists_pos_norm_le
  obtain ⟨K, hK⟩ := hCv.lipschitz_gauge (mem_interior_iff_mem_nhds.mp hC0)
  let L : ℝ≥0 := ⟨1 + (R + S) * (K : ℝ), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [dist_eq_norm]
  change _ ≤ (1 + (R + S) * (K : ℝ)) * ‖x - y‖
  exact radialExtension_dist_le hCc hCv hC0 hDc Δ hR.le hRC hS.le hSD hK x y

/-- The genuine gauge-radial homeomorphism. -/
def radialExtensionHomeomorph (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Y) ∈ interior D) (Δ : frontier C ≃ᵢ frontier D) : X ≃ₜ Y where
  toFun := radialExtension hCc hCv hC0 Δ
  invFun := radialExtension hDc hDv hD0 Δ.symm
  left_inv := radialExtension_leftInverse hCc hCv hC0 hDc hDv hD0 Δ
  right_inv := radialExtension_leftInverse hDc hDv hD0 hCc hCv hC0 Δ.symm
  continuous_toFun := (exists_lipschitzWith_radialExtension hCc hCv hC0 hDc Δ).choose_spec.continuous
  continuous_invFun :=
    (exists_lipschitzWith_radialExtension hDc hDv hD0 hCc Δ.symm).choose_spec.continuous

/-- The radial homeomorphism maps the entire specified body onto the target body. -/
theorem radialExtensionHomeomorph_image (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hC0 : (0 : X) ∈ interior C) (hDc : IsCompact D) (hDv : Convex ℝ D)
    (hD0 : (0 : Y) ∈ interior D) (Δ : frontier C ≃ᵢ frontier D) :
    radialExtensionHomeomorph hCc hCv hC0 hDc hDv hD0 Δ '' C = D := by
  let H := radialExtensionHomeomorph hCc hCv hC0 hDc hDv hD0 Δ
  have hClevel (x : X) : gauge C x ≤ 1 ↔ x ∈ C := by
    simpa only [hCc.isClosed.closure_eq] using
      gauge_le_one_iff_mem_closure hCv (mem_interior_iff_mem_nhds.mp hC0) (x := x)
  have hDlevel (y : Y) : gauge D y ≤ 1 ↔ y ∈ D := by
    simpa only [hDc.isClosed.closure_eq] using
      gauge_le_one_iff_mem_closure hDv (mem_interior_iff_mem_nhds.mp hD0) (x := y)
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    apply (hDlevel _).mp
    change gauge D (radialExtension hCc hCv hC0 Δ x) ≤ 1
    rw [gauge_radialExtension hCc hCv hC0 hDv hD0 Δ]
    exact (hClevel x).mpr hx
  · intro y hy
    refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
    apply (hClevel _).mp
    change gauge C (radialExtension hDc hDv hD0 Δ.symm y) ≤ 1
    rw [gauge_radialExtension hDc hDv hD0 hCv hC0 Δ.symm]
    exact (hDlevel y).mpr hy

end MathlibAnnex.ConvexBoundary

open MathlibAnnex.ConvexBoundary

theorem MathlibAnnex.ConvexBoundary.exists_bilipschitz_extension_frontier_of_zero_mem_interior
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hC0 : (0 : X) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hD0 : (0 : Y) ∈ interior D)
    (Δ : frontier C ≃ᵢ frontier D) :
    ∃ (H : X ≃ₜ Y) (LH LG : ℝ≥0) (c : ℝ),
      LipschitzWith LH H ∧ LipschitzWith LG H.symm ∧ 0 < c ∧
      (∀ x y : X, c * ‖x - y‖ ≤ ‖H x - H y‖) ∧
      H 0 = 0 ∧
      (∀ a : frontier C, H (a : X) = (Δ a : Y)) ∧
      H '' C = D ∧ H '' interior C = interior D ∧
      H '' frontier C = frontier D := by
  let H : X ≃ₜ Y := radialExtensionHomeomorph hCc hCv hC0 hDc hDv hD0 Δ
  obtain ⟨LH, hLH⟩ := exists_lipschitzWith_radialExtension hCc hCv hC0 hDc Δ
  obtain ⟨LG, hLG⟩ := exists_lipschitzWith_radialExtension hDc hDv hD0 hCc Δ.symm
  have hforward : LipschitzWith LH H := hLH
  have hinverse : LipschitzWith LG H.symm := hLG
  let c : ℝ := ((LG : ℝ) + 1)⁻¹
  have hden : 0 < (LG : ℝ) + 1 := by positivity
  have hc : 0 < c := inv_pos.mpr hden
  have hlower (x y : X) : c * ‖x - y‖ ≤ ‖H x - H y‖ := by
    have hbound : ‖x - y‖ ≤ (LG : ℝ) * ‖H x - H y‖ := by
      simpa only [dist_eq_norm, H.symm_apply_apply] using
        hinverse.dist_le_mul (H x) (H y)
    change ((LG : ℝ) + 1)⁻¹ * ‖x - y‖ ≤ ‖H x - H y‖
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hden).mpr
    nlinarith [norm_nonneg (H x - H y)]
  have hbody : H '' C = D := radialExtensionHomeomorph_image hCc hCv hC0 hDc hDv hD0 Δ
  refine ⟨H, LH, LG, c, hforward, hinverse, hc, hlower, ?_, ?_, hbody, ?_, ?_⟩
  · exact radialExtension_zero hCc hCv hC0 Δ
  · exact radialExtension_frontier hCc hCv hC0 Δ
  · rw [H.image_interior, hbody]
  · rw [H.image_frontier, hbody]

theorem MathlibAnnex.ConvexBoundary.finrank_eq_of_isometryEquiv_frontier_of_zero_mem_interior
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial X] [Nontrivial Y]
    {C : Set X} {D : Set Y}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hC0 : (0 : X) ∈ interior C)
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hD0 : (0 : Y) ∈ interior D)
    (Δ : frontier C ≃ᵢ frontier D) :
    Module.finrank ℝ X = Module.finrank ℝ Y := by
  obtain ⟨H, LH, LG, c, hH, hG, hc, hlower, hzero, htrace, hbody, hint, hfrontier⟩ :=
    MathlibAnnex.ConvexBoundary.exists_bilipschitz_extension_frontier_of_zero_mem_interior
      hCc hCv hC0 hDc hDv hD0 Δ
  have hYX : _root_.dimH (Set.univ : Set Y) ≤ _root_.dimH (Set.univ : Set X) := by
    have hh := hH.dimH_range_le
    rw [Set.range_eq_univ.mpr H.surjective] at hh
    exact hh
  have hXY : _root_.dimH (Set.univ : Set X) ≤ _root_.dimH (Set.univ : Set Y) := by
    have hh := hG.dimH_range_le
    rw [Set.range_eq_univ.mpr H.symm.surjective] at hh
    exact hh
  have hh := le_antisymm hXY hYX
  rw [Real.dimH_univ_eq_finrank X, Real.dimH_univ_eq_finrank Y] at hh
  exact_mod_cast hh
