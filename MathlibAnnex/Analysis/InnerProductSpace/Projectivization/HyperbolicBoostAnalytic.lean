/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.InnerProductSpace.Projectivization.HyperbolicBoost
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Analytic ambient extensions of the normalized Bloch-sphere boost

The unnormalized action is jointly real analytic in the parameter and vector.
The positive denominator gives an analytic extension near every actual pair of
sphere points. This is an analytic statement proved through Mathlib's norm
calculus, not inferred from the existence of an algebraic equivalence.
Transport to the projective manifold and to the full maximal-filter carrier
is a separate adapter.
-/

set_option autoImplicit false
open scoped ContDiff
noncomputable section

namespace Projectivization.BlochSphere

theorem boostVector_eq_add_axis (t : ℝ) (p : AmbientSpace × AmbientSpace) :
    boostVector t p = p +
      (((Real.cosh t - 1) * p.1 0 + Real.sinh t * p.2 0) •
        ((axis 0).toEuclidean, (0 : AmbientSpace))) +
      ((Real.sinh t * p.1 0 + (Real.cosh t - 1) * p.2 0) •
        ((0 : AmbientSpace), (axis 0).toEuclidean)) := by
  ext i <;> fin_cases i <;> simp [boostVector, axis, toEuclidean] <;> ring

theorem contDiff_boostVector :
    ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) => boostVector z.1 z.2) := by
  have hx : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) => z.2.1 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hy : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) => z.2.2 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hc : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) => Real.cosh z.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hs : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) => Real.sinh z.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hfirst : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) =>
      ((Real.cosh z.1 - 1) * z.2.1 0 + Real.sinh z.1 * z.2.2 0) •
        ((axis 0).toEuclidean, (0 : AmbientSpace))) :=
    (((hc.sub contDiff_const).mul hx).add (hs.mul hy)).smul_const _
  have hsecond : ContDiff ℝ ω (fun z : ℝ × (AmbientSpace × AmbientSpace) =>
      (Real.sinh z.1 * z.2.1 0 + (Real.cosh z.1 - 1) * z.2.2 0) •
        ((0 : AmbientSpace), (axis 0).toEuclidean)) :=
    ((hs.mul hx).add ((hc.sub contDiff_const).mul hy)).smul_const _
  have h := (contDiff_snd.add hfirst).add hsecond
  convert h using 1
  funext z
  exact boostVector_eq_add_axis z.1 z.2

/-- An ambient extension; only its nonzero-denominator neighborhood is used. -/
def normalizedBoostVector (z : ℝ × (AmbientSpace × AmbientSpace)) :
    AmbientSpace × AmbientSpace :=
  ‖(boostVector z.1 z.2).1‖⁻¹ • boostVector z.1 z.2

theorem analyticAt_normalizedBoostVector (t : ℝ) (p : AmbientSpace × AmbientSpace)
    (hp : (boostVector t p).1 ≠ 0) :
    AnalyticAt ℝ normalizedBoostVector (t, p) := by
  have hn : ContDiffAt ℝ ω
      (fun z : ℝ × (AmbientSpace × AmbientSpace) => ‖(boostVector z.1 z.2).1‖) (t, p) :=
    contDiff_boostVector.fst.contDiffAt.norm ℝ hp
  exact ((hn.inv (norm_ne_zero_iff.mpr hp)).smul
    contDiff_boostVector.contDiffAt).analyticAt

theorem analyticAt_normalizedBoostVector_sphere (t : ℝ) (p : BlochSphere × BlochSphere) :
    AnalyticAt ℝ normalizedBoostVector (t, (pairSphereEquiv p).toVector) := by
  apply analyticAt_normalizedBoostVector
  apply norm_ne_zero_iff.mp
  exact (boostDenominator_pos t p).ne'

/-- The actual boost is the restriction of the same analytic ambient formula. -/
theorem boostEquiv_eq_analytic_extension (t : ℝ) (p : BlochSphere × BlochSphere) :
    (pairSphereEquiv (boostEquiv t p)).toVector =
      normalizedBoostVector (t, (pairSphereEquiv p).toVector) :=
  boostEquiv_toVector t p

theorem boostEquiv_symm_eq_analytic_extension (t : ℝ) (p : BlochSphere × BlochSphere) :
    (pairSphereEquiv ((boostEquiv t).symm p)).toVector =
      normalizedBoostVector (-t, (pairSphereEquiv p).toVector) := by
  rw [boostEquiv_symm_apply, boostEquiv_eq_analytic_extension]

end Projectivization.BlochSphere
