/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.VonNeumannAlgebra.MonotoneConvergence
import MathlibAnnex.Analysis.VonNeumannAlgebra.OperatorTopology

/-!
# Weak limits and directed ranges of positive operator nets

These statements concern the existing weak operator topology. The weak
limit first bounds the monotone net in the actual Loewner order. The
existing monotone convergence theorem is then applied to a directed
range. Only the proved cofinal map into that range is used; equality
between its pushed-forward `atTop` and the range filter is not assumed.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology
open scoped InnerProduct

namespace ContinuousLinearMap

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Eventual positivity is closed under actual weak operator convergence. -/
theorem nonneg_of_tendsto_wot {ι : Type v} {l : Filter ι} [l.NeBot]
    {f : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hlim : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i)) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T)))
    (hpos : ∀ᶠ i in l, 0 ≤ f i) : 0 ≤ T := by
  have hc := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hlim
  refine nonneg_iff_isPositive.mpr ⟨?_, ?_⟩
  · intro x y
    have hleft : Tendsto (fun i => inner ℂ (f i x) y) l
        (𝓝 (inner ℂ (T x) y)) := by
      simpa only [Complex.star_def, inner_conj_symm] using! (hc x y).star
    apply tendsto_nhds_unique_of_eventuallyEq hleft (hc y x)
    filter_upwards [hpos] with i hi
    exact (nonneg_iff_isPositive.mp hi).inner_left_eq_inner_right x y
  · intro x
    have hreal : Tendsto (fun i => (inner ℂ (f i x) x).re) l
        (𝓝 (inner ℂ (T x) x).re) := by
      have hleft : Tendsto (fun i => inner ℂ (f i x) x) l
          (𝓝 (inner ℂ (T x) x)) := by
        simpa only [Complex.star_def, inner_conj_symm] using! (hc x x).star
      exact Complex.continuous_re.continuousAt.tendsto.comp hleft
    exact ge_of_tendsto hreal (hpos.mono fun i hi =>
      (nonneg_iff_isPositive.mp hi).re_inner_nonneg_left x)

/-- A weakly convergent increasing operator net has its weak limit as its
actual least upper bound. No boundedness hypothesis is inserted. -/
theorem isLUB_of_tendsto_wot_of_monotone {ι : Type v}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hmono : Monotone f)
    (hlim : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T))) : IsLUB (Set.range f) T := by
  constructor
  · rintro _ ⟨i, rfl⟩
    apply sub_nonneg.mp
    apply nonneg_of_tendsto_wot (hlim.sub tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop i] with j hij
    exact sub_nonneg.mpr (hmono hij)
  · intro U hU
    apply sub_nonneg.mp
    apply nonneg_of_tendsto_wot (tendsto_const_nhds.sub hlim)
    exact Eventually.of_forall fun i => sub_nonneg.mpr (hU (mem_range_self i))

/-- A positive increasing net with a weak operator limit converges strongly
to that same operator. The necessary order bound is proved from its limit. -/
theorem stronglyConverges_of_monotone_of_tendsto_wot {ι : Type v}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hmono : Monotone f) (hpos : ∀ i, 0 ≤ f i)
    (hlim : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T))) : StronglyConverges f atTop T := by
  have hT := isLUB_of_tendsto_wot_of_monotone hmono hlim
  obtain ⟨U, _, hU, hstrong⟩ :=
    exists_isLUB_stronglyConverges_of_monotone_of_bddAbove f hmono hpos ⟨T, hT.1⟩
  exact hU.unique hT ▸ hstrong

/-- A monotone family on a directed range has the same strong limit as a
cofinal positive monotone parametrization, even across independent universes. -/
theorem stronglyConverges_of_cofinal_of_tendsto_wot
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {κ : Type w} [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    (g : κ → H →L[ℂ] H) (hg : Monotone g) (hpos : ∀ k, 0 ≤ g k)
    (r : ι → κ) (hr : Monotone r) (hsurj : Function.Surjective r)
    {T : H →L[ℂ] H}
    (hlim : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (g (r i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T))) : StronglyConverges g atTop T := by
  have hcofinal : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    obtain ⟨i, rfl⟩ := hsurj k
    filter_upwards [eventually_ge_atTop i] with j hij
    exact hr hij
  have hupper := (isLUB_of_tendsto_wot_of_monotone (hg.comp hr) hlim).1
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ := hsurj k
    exact hupper ⟨i, rfl⟩
  obtain ⟨U, _, _, hstrong⟩ :=
    exists_isLUB_stronglyConverges_of_monotone_of_bddAbove g hg hpos hbdd
  have hU : U = T := by
    apply ContinuousLinearMapWOT.ofCLM_injective
    exact tendsto_nhds_unique (hstrong.tendsto_wot.comp hcofinal) hlim
  exact hU ▸ hstrong

end ContinuousLinearMap
