/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Monotone weak convergence to an original algebra element

A positive decreasing net in a C-star algebra which converges weakly to zero
converges in norm. The index is an arbitrary nonempty directed preorder.
The proof separates zero from the convex upward union of the net if no
small norm element exists. It does not confuse weak convergence against
all bounded functionals with ultraweak convergence in one representation.

The final variants consume the actual weak-star canonical inclusion into
the Banach bidual. Thus the limit is required to be the specified original
algebra element, not merely an unrelated bidual supremum.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology

namespace CStarAlgebra

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- Positivity and antitonicity turn weak convergence to zero against the
whole dual into norm convergence. Neither a sequence nor a countable cofinal
set is used. -/
theorem tendsto_zero_of_antitone_of_nonneg_of_forall_dual_tendsto
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (hweak : ∀ f : A →L[ℂ] ℂ, Tendsto (fun i => f (x i)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  let C : Set A := {y | ∃ i : ι, x i ≤ y}
  have hconv : Convex ℝ C := by
    intro y hy z hz s t hs ht hst
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hz
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, ?_⟩
    calc
      x k = (s + t) • x k := by rw [hst, one_smul]
      _ = s • x k + t • x k := add_smul _ _ _
      _ ≤ s • y + t • z := add_le_add
        (smul_le_smul_of_nonneg_left ((hx hik).trans hi) hs)
        (smul_le_smul_of_nonneg_left ((hx hjk).trans hj) ht)
  have hclosure : (0 : A) ∈ closure C := by
    by_contra hz
    obtain ⟨f, r, hf, hr⟩ := RCLike.geometric_hahn_banach_closed_point
      (𝕜 := ℂ) hconv.closure isClosed_closure hz
    have hreal : Tendsto (fun i => (f (x i)).re) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using!
        Complex.continuous_re.continuousAt.tendsto.comp (hweak f)
    have hle : (0 : ℝ) ≤ r := le_of_tendsto hreal
      (Eventually.of_forall fun i => (hf (x i) (subset_closure ⟨i, le_rfl⟩)).le)
    have hr' : r < 0 := by simpa only [map_zero, Complex.zero_re] using hr
    exact (not_le_of_gt hr') hle
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp hclosure ε hε
  obtain ⟨i, hi⟩ := hy
  have hsmall : ‖x i‖ < ε := by
    apply lt_of_le_of_lt (norm_le_norm_of_le_of_nonneg hi (hpos i))
    simpa only [dist_zero_left, dist_zero_right] using hyε
  refine eventually_atTop.2 ⟨i, fun j hij => ?_⟩
  simpa only [dist_zero_right] using
    lt_of_le_of_lt (norm_le_norm_of_le_of_nonneg (hx hij) (hpos j)) hsmall

/-- The increasing form, with the same original algebra element as its
upper bound and its weak limit. -/
theorem tendsto_of_monotone_of_le_of_forall_dual_tendsto
    (x : ι → A) (a : A) (hx : Monotone x) (hle : ∀ i, x i ≤ a)
    (hweak : ∀ f : A →L[ℂ] ℂ, Tendsto (fun i => f (x i)) atTop (𝓝 (f a))) :
    Tendsto x atTop (𝓝 a) := by
  have hzero : Tendsto (fun i => a - x i) atTop (𝓝 0) := by
    apply tendsto_zero_of_antitone_of_nonneg_of_forall_dual_tendsto
      (fun i => a - x i)
    · exact fun i j hij => sub_le_sub_left (hx hij) a
    · exact fun i => sub_nonneg.mpr (hle i)
    · intro f
      simpa only [map_sub, sub_self] using
        ((tendsto_const_nhds (x := f a)).sub (hweak f))
  have h : Tendsto (fun i => a - (a - x i)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub hzero
  simpa only [sub_zero, sub_sub_cancel] using h

/-- The decreasing form at a specified original-algebra lower bound. -/
theorem tendsto_of_antitone_of_ge_of_forall_dual_tendsto
    (x : ι → A) (a : A) (hx : Antitone x) (hle : ∀ i, a ≤ x i)
    (hweak : ∀ f : A →L[ℂ] ℂ, Tendsto (fun i => f (x i)) atTop (𝓝 (f a))) :
    Tendsto x atTop (𝓝 a) := by
  have hzero : Tendsto (fun i => x i - a) atTop (𝓝 0) := by
    apply tendsto_zero_of_antitone_of_nonneg_of_forall_dual_tendsto
      (fun i => x i - a)
    · exact fun i j hij => sub_le_sub_right (hx hij) a
    · exact fun i => sub_nonneg.mpr (hle i)
    · intro f
      simpa only [map_sub, sub_self] using
        ((hweak f).sub (tendsto_const_nhds (x := f a)))
  have h : Tendsto (fun i => (x i - a) + a) atTop (𝓝 (0 + a)) :=
    hzero.add tendsto_const_nhds
  simpa only [zero_add, sub_add_cancel] using h

/-- A positive antitone net whose canonical bidual images converge weak-star
to zero converges in the original norm. -/
theorem tendsto_zero_of_antitone_of_nonneg_of_weakStarCanonical
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (hweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_zero_of_antitone_of_nonneg_of_forall_dual_tendsto x hx hpos
  intro f
  exact (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hweak) f

/-- An increasing net converging weak-star to the same original upper
bound converges in norm. This is not a theorem about an arbitrary bidual
limit. -/
theorem tendsto_of_monotone_of_le_of_weakStarCanonical
    (x : ι → A) (a : A) (hx : Monotone x) (hle : ∀ i, x i ≤ a)
    (hweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a)))) :
    Tendsto x atTop (𝓝 a) := by
  apply tendsto_of_monotone_of_le_of_forall_dual_tendsto x a hx hle
  intro f
  exact (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hweak) f

/-- The quantitative version of monotone weak convergence. A positive
antitone net may have a limit only in the bidual; nevertheless its tail
norms are bounded by every strict upper bound for the norm of that actual
bidual limit. This does not assert that the limit lies in the original
algebra. -/
theorem eventually_norm_lt_of_antitone_of_nonneg_of_forall_dual_tendsto
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hweak : ∀ f : A →L[ℂ] ℂ,
      Tendsto (fun i => f (x i)) atTop (𝓝 (F f)))
    {r : ℝ} (hr : ‖F‖ < r) :
    ∀ᶠ i in atTop, ‖x i‖ < r := by
  have hr0 : 0 < r := (norm_nonneg F).trans_lt hr
  let C : Set A := {y | ∃ i : ι, x i ≤ y}
  have hconv : Convex ℝ C := by
    intro y hy z hz s t hs ht hst
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hz
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, ?_⟩
    calc
      x k = (s + t) • x k := by rw [hst, one_smul]
      _ = s • x k + t • x k := add_smul _ _ _
      _ ≤ s • y + t • z := add_le_add
        (smul_le_smul_of_nonneg_left ((hx hik).trans hi) hs)
        (smul_le_smul_of_nonneg_left ((hx hjk).trans hj) ht)
  have hsmall : ∃ i : ι, ‖x i‖ < r := by
    by_contra hnone
    have hdisj : Disjoint (Metric.ball (0 : A) r) C := by
      rw [Set.disjoint_left]
      intro y hy hyC
      obtain ⟨i, hi⟩ := hyC
      apply hnone
      refine ⟨i, lt_of_le_of_lt
        (norm_le_norm_of_le_of_nonneg hi (hpos i)) ?_⟩
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    obtain ⟨f, u, hball, hC⟩ :=
      _root_.geometric_hahn_banach_open
        (convex_ball (0 : A) r) Metric.isOpen_ball hconv hdisj
    have hu : 0 < u := by
      simpa only [map_zero] using hball 0 (Metric.mem_ball_self hr0)
    let s : ℝ := (‖F‖ + r) / 2
    have hFs : ‖F‖ < s := by dsimp [s]; linarith
    have hsr : s < r := by dsimp [s]; linarith
    have hs0 : 0 < s := (norm_nonneg F).trans_lt hFs
    have hfnorm : ‖f‖ ≤ u / s := by
      apply ContinuousLinearMap.opNorm_bound_of_ball_bound hs0 u f
      intro a ha
      have ha' : a ∈ Metric.ball (0 : A) r := by
        simpa only [Metric.mem_ball, dist_zero_right] using
          lt_of_le_of_lt
            (by simpa only [Metric.mem_closedBall, dist_zero_right] using ha) hsr
      have hneg : -a ∈ Metric.ball (0 : A) r := by
        simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using ha'
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h := hball (-a) hneg
        rw [map_neg] at h
        linarith
      · exact (hball a ha').le
    let g : A →L[ℂ] ℂ := f.extendRCLike
    have hreal : Tendsto (fun i => f (x i)) atTop (𝓝 (F g).re) := by
      simpa only [g, Function.comp_def, show ∀ z : ℂ, z.re = RCLike.re z from fun _ => rfl,
        StrongDual.re_extendRCLike_apply] using!
        Complex.continuous_re.continuousAt.tendsto.comp (hweak g)
    have huF : u ≤ (F g).re := ge_of_tendsto hreal
      (Eventually.of_forall fun i => hC (x i) ⟨i, le_rfl⟩)
    have hbound : (F g).re ≤ ‖F‖ * (u / s) := by
      calc
        (F g).re ≤ ‖F g‖ := Complex.re_le_norm _
        _ ≤ ‖F‖ * ‖g‖ := F.le_opNorm g
        _ = ‖F‖ * ‖f‖ := by simp only [g, StrongDual.norm_extendRCLike]
        _ ≤ ‖F‖ * (u / s) := mul_le_mul_of_nonneg_left hfnorm (norm_nonneg F)
    have hlt : ‖F‖ * (u / s) < u := by
      rw [← mul_div_assoc, div_lt_iff₀ hs0]
      nlinarith
    exact (not_lt_of_ge huF) (hbound.trans_lt hlt)
  obtain ⟨i, hi⟩ := hsmall
  filter_upwards [eventually_ge_atTop i] with j hij
  exact lt_of_le_of_lt (norm_le_norm_of_le_of_nonneg (hx hij) (hpos j)) hi

/-- Quantitative monotone convergence stated with the actual canonical
weak-star inclusion. The target may be an arbitrary bidual element. -/
theorem eventually_norm_lt_of_antitone_of_nonneg_of_weakStarCanonical
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hweak : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual F)))
    {r : ℝ} (hr : ‖F‖ < r) :
    ∀ᶠ i in atTop, ‖x i‖ < r := by
  apply eventually_norm_lt_of_antitone_of_nonneg_of_forall_dual_tendsto
    x hx hpos F (fun f => ?_) hr
  exact (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hweak) f

end CStarAlgebra
