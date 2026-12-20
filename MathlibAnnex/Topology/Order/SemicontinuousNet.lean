/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Semicontinuity of monotone limits on a set

The directed index type is arbitrary. The statement is pointwise on the
displayed set and requires no compactness, countability or uniform convergence.
-/

set_option autoImplicit false

open Set Filter Topology

universe u v

variable {X : Type u} [TopologicalSpace X]
variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- A pointwise limit of a monotone net of continuous functions is lower
semicontinuous on the same set. -/
theorem lowerSemicontinuousOn_of_monotone_tendsto
    {s : Set X} {f : X → ℝ} (g : ι → X → ℝ)
    (hg : ∀ i, ContinuousOn (g i) s)
    (hmono : ∀ x ∈ s, Monotone (fun i => g i x))
    (hlim : ∀ x ∈ s, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    LowerSemicontinuousOn f s := by
  intro x hx r hr
  obtain ⟨i, hi⟩ := ((hlim x hx).eventually (eventually_gt_nhds hr)).exists
  have hbelow (y : X) (hy : y ∈ s) : g i y ≤ f y := by
    exact ge_of_tendsto (hlim y hy)
      (eventually_atTop.2 ⟨i, fun j hij => hmono y hy hij⟩)
  have hlocal : ∀ᶠ y in 𝓝[s] x, r < g i y :=
    (hg i x hx).eventually (eventually_gt_nhds hi)
  filter_upwards [hlocal, self_mem_nhdsWithin] with y hy hys
  exact hy.trans_le (hbelow y hys)

/-- The order-dual form of monotone-net semicontinuity. -/
theorem upperSemicontinuousOn_of_antitone_tendsto
    {s : Set X} {f : X → ℝ} (g : ι → X → ℝ)
    (hg : ∀ i, ContinuousOn (g i) s)
    (hanti : ∀ x ∈ s, Antitone (fun i => g i x))
    (hlim : ∀ x ∈ s, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    UpperSemicontinuousOn f s := by
  intro x hx r hr
  obtain ⟨i, hi⟩ := ((hlim x hx).eventually (eventually_lt_nhds hr)).exists
  have habove (y : X) (hy : y ∈ s) : f y ≤ g i y := by
    exact le_of_tendsto (hlim y hy)
      (eventually_atTop.2 ⟨i, fun j hij => hanti y hy hij⟩)
  have hlocal : ∀ᶠ y in 𝓝[s] x, g i y < r :=
    (hg i x hx).eventually (eventually_lt_nhds hi)
  filter_upwards [hlocal, self_mem_nhdsWithin] with y hy hys
  exact (habove y hys).trans_lt hy
