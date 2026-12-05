/-
Released under Apache 2.0 license as described in the file LICENSE.

Source origin: the patching argument is adapted from
MathlibAnnex/MeasureTheory/Integral/MaximalMinorBoundary.lean at
e2ef0930c9f036f67f2a9d831f4e74fc0af102ae. This new module replaces the
seminorm-ball domain by a compact convex set and uses only public providers.
The compact-perturbation, Piola and mollification proofs are reused unchanged.

Source candidate only. Elaboration, compilation and compiled declaration audit: NOT_RUN.
-/
import MathlibAnnex.MeasureTheory.Integral.MaximalMinor
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Maximal-minor integrals with prescribed convex-boundary values

Zero extension preserves the Lipschitz constant when the original function
vanishes on the frontier. A nearest-frontier point supplies precisely the
distance bound used by the segment-crossing argument in the manuscript.
The nullity of a convex frontier then localizes the existing whole-space
compact-perturbation identity to the original compact convex set.
-/

noncomputable section
set_option autoImplicit false

open Set Function MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace MathlibAnnex
namespace NullLagrangian

/-- A point inside a set and a point outside it have a frontier point
whose distance from the first point is no larger than their distance.
Only the distance assertion is needed for zero extension. -/
theorem exists_mem_frontier_dist_le_of_mem_notMem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} {x y : E}
    (hx : x ∈ C) (hy : y ∉ C) :
    ∃ z ∈ frontier C, dist x z ≤ dist x y := by
  have hC : C ≠ univ := by
    intro h
    apply hy
    rw [h]
    trivial
  obtain ⟨z, hz, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hC
  refine ⟨z, hz, ?_⟩
  rw [← hdist]
  exact Metric.infDist_le_dist_of_mem (show y ∈ Cᶜ from hy)

/-- Zero extension across a frontier on which a Lipschitz map vanishes
preserves its Lipschitz constant. No symmetry of the set is used. -/
theorem lipschitzWith_indicator_of_eq_zero_on_frontier
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z]
    {C : Set E} {u : E → Z} {L : ℝ≥0}
    (hu : LipschitzWith L u)
    (hzero : ∀ x ∈ frontier C, u x = 0) :
    LipschitzWith L (C.indicator u) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simpa [hx, hy] using hu.dist_le_mul x y
  · obtain ⟨z, hz, hxz⟩ := exists_mem_frontier_dist_le_of_mem_notMem hx hy
    calc
      dist (C.indicator u x) (C.indicator u y) = dist (u x) (u z) := by
        simp [hx, hy, hzero z hz]
      _ ≤ (L : ℝ) * dist x z := hu.dist_le_mul x z
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_left hxz L.2
  · obtain ⟨z, hz, hyz⟩ := exists_mem_frontier_dist_le_of_mem_notMem hy hx
    have hzy : dist z y ≤ dist x y := by
      simpa only [dist_comm] using hyz
    calc
      dist (C.indicator u x) (C.indicator u y) = dist (u z) (u y) := by
        simp [hx, hy, hzero z hz]
      _ ≤ (L : ℝ) * dist z y := hu.dist_le_mul z y
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_left hzy L.2
  · simpa [hx, hy] using mul_nonneg L.2 (dist_nonneg : 0 ≤ dist x y)

/-- Zero extension over a compact set has compact support. -/
theorem hasCompactSupport_indicator_of_isCompact
    {E Z : Type*} [TopologicalSpace E] [T2Space E] [Zero Z]
    {C : Set E} (hCc : IsCompact C) (u : E → Z) :
    HasCompactSupport (C.indicator u) := by
  classical
  exact HasCompactSupport.intro hCc fun x hx => by simp [hx]

/-- The topological support of zero extension is contained in its closed
extension set. -/
theorem tsupport_indicator_subset_of_isClosed
    {E Z : Type*} [TopologicalSpace E] [Zero Z]
    {C : Set E} (hCc : IsClosed C) (u : E → Z) :
    tsupport (C.indicator u) ⊆ C := by
  classical
  change closure (Function.support (C.indicator u)) ⊆ C
  apply closure_minimal ?_ hCc
  intro x hx
  by_contra hnot
  exact hx (by simp [hnot])

/-- A convex set and its interior carry the same restricted coordinate
volume. This also covers the zero-dimensional coordinate space. -/
theorem volume_restrict_interior_eq_of_convex
    {n : ℕ} {C : Set (Fin n → ℝ)} (hCv : Convex ℝ C) :
    volume.restrict (interior C) = volume.restrict C := by
  have hfrontier : ∀ᵐ x ∂volume, x ∉ frontier C := by
    apply ae_iff.mpr
    rw [show {x | ¬ x ∉ frontier C} = frontier C by ext x; simp]
    exact hCv.addHaar_frontier volume
  apply Measure.restrict_congr_set
  filter_upwards [hfrontier] with x hx
  apply propext
  constructor
  · exact fun hxi => interior_subset hxi
  · exact fun hxC => (mem_interior_iff_notMem_frontier hxC).mpr hx

/-- Almost every point of a convex set, for its restricted coordinate volume,
lies in the interior. -/
theorem ae_mem_interior_restrict_of_convex
    {n : ℕ} {C : Set (Fin n → ℝ)} (hCv : Convex ℝ C) :
    ∀ᵐ x ∂volume.restrict C, x ∈ interior C := by
  rw [← volume_restrict_interior_eq_of_convex hCv]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- Pointwise agreement on the frontier of a compact convex body implies
equality of every maximal-minor integral over that same body. -/
theorem integral_maximalMinor_eq_of_convex_frontier_eq
    {m N : ℕ} {C : Set (Fin (m + 1) → ℝ)}
    (hCc : IsCompact C) (hCv : Convex ℝ C) (hCi : (interior C).Nonempty)
    {F G : (Fin (m + 1) → ℝ) → (Fin N → ℝ)}
    {LF LG : ℝ≥0} (hF : LipschitzWith LF F) (hG : LipschitzWith LG G)
    (htrace : ∀ x ∈ frontier C, F x = G x)
    (s : Matrix.MaximalMinorIndex (m + 1) (Fin N)) :
    (∫ x in C, maximalMinorIntegrand s F x ∂volume) =
      ∫ x in C, maximalMinorIntegrand s G x ∂volume := by
  classical
  let u : (Fin (m + 1) → ℝ) → (Fin N → ℝ) :=
    C.indicator (fun x => F x - G x)
  let H : (Fin (m + 1) → ℝ) → (Fin N → ℝ) := fun x => G x + u x
  have hu : LipschitzWith (LF + LG) u := by
    apply lipschitzWith_indicator_of_eq_zero_on_frontier (hF.sub hG)
    intro x hx
    exact sub_eq_zero.mpr (htrace x hx)
  have huc : HasCompactSupport u :=
    hasCompactSupport_indicator_of_isCompact hCc (fun x => F x - G x)
  have hsupp : tsupport u ⊆ C :=
    tsupport_indicator_subset_of_isClosed hCc.isClosed (fun x => F x - G x)
  have hglobal :
      (∫ x, maximalMinorIntegrand s H x - maximalMinorIntegrand s G x ∂volume) = 0 := by
    exact integral_maximalMinor_fderiv_add_sub_eq_zero_of_lipschitzWith s hG hu huc
  have hlocalized :
      (∫ x in C, maximalMinorIntegrand s H x - maximalMinorIntegrand s G x ∂volume) = 0 := by
    exact (integral_topMinor_difference_eq_setIntegral
      (g := G) (u := u) (K := C) s hsupp).symm.trans hglobal
  have hinside :
      (fun x => maximalMinorIntegrand s H x - maximalMinorIntegrand s G x)
        =ᵐ[volume.restrict C]
      (fun x => maximalMinorIntegrand s F x - maximalMinorIntegrand s G x) := by
    filter_upwards [ae_mem_interior_restrict_of_convex hCv] with x hx
    have hlocal : H =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      have hyC : y ∈ C := interior_subset hy
      simp [H, u, hyC]
    have hderiv : fderiv ℝ H x = fderiv ℝ F x := hlocal.fderiv_eq
    simp only [maximalMinorIntegrand, hderiv]
  have hdiff :
      (∫ x in C, maximalMinorIntegrand s F x - maximalMinorIntegrand s G x ∂volume) = 0 := by
    rw [← integral_congr_ae hinside]
    exact hlocalized
  have hFi := integrableOn_maximalMinor_fderiv_of_lipschitzWith s hF hCc
  have hGi := integrableOn_maximalMinor_fderiv_of_lipschitzWith s hG hCc
  rw [integral_sub hFi hGi] at hdiff
  exact sub_eq_zero.mp hdiff

end NullLagrangian
end MathlibAnnex
