/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuous linear functionals on compact sets

The functional need not be continuous for the topology of the domain.
Upper semicontinuity on the displayed compact set is sufficient for a
maximum at an extreme point. This is the affine case of the maximum
principle; no representation by measures is used.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Convex

namespace LinearMap

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {s : Set E}

/-- The maximizing set of a real linear functional is an extreme subset,
without a continuity assumption on the functional. -/
theorem isExtreme_setOf_isMaxOn (f : E →ₗ[ℝ] ℝ) :
    IsExtreme ℝ s {x ∈ s | IsMaxOn f s x} := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro x hx y hy z hz hseg
  refine ⟨hx, ?_⟩
  obtain ⟨r, t, hr, ht, hrt, hconv⟩ := hseg
  have heq : r * f x + t * f y = f z := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg f hconv
  have hxz : f x ≤ f z := hz.2 hx
  have hyz : f y ≤ f z := hz.2 hy
  have hzx : f z ≤ f x := by
    by_contra! h
    have hp : 0 < r * (f z - f x) := mul_pos hr (sub_pos.mpr h)
    have hq : 0 ≤ t * (f z - f y) := mul_nonneg ht.le (sub_nonneg.mpr hyz)
    nlinarith [congrArg (fun u : ℝ => u * f z) hrt]
  intro w hw
  exact (hz.2 hw).trans hzx

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
variable [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- A possibly discontinuous real linear functional that is upper
semicontinuous on a nonempty compact set attains its maximum at an
extreme point of that same set. -/
theorem exists_mem_extremePoints_isMaxOn_of_upperSemicontinuousOn
    (f : E →ₗ[ℝ] ℝ) (hs : IsCompact s) (hne : s.Nonempty)
    (hf : UpperSemicontinuousOn f s) :
    ∃ x ∈ s.extremePoints ℝ, IsMaxOn f s x := by
  obtain ⟨z, hz, hmax⟩ := hf.exists_isMaxOn hne hs
  let t : Set E := {x ∈ s | IsMaxOn f s x}
  have ht : t = s ∩ f ⁻¹' Ici (f z) := by
    ext x
    constructor
    · rintro ⟨hx, hxmax⟩
      exact ⟨hx, hxmax hz⟩
    · rintro ⟨hx, hzx⟩
      exact ⟨hx, fun {y} hy => show f y ≤ f x from (show f y ≤ f z from hmax hy).trans (show f z ≤ f x from hzx)⟩
  have hcompact : IsCompact t := by
    rw [ht]
    exact hf.isCompact_inter_preimage_Ici hs (f z)
  obtain ⟨x, hx⟩ := hcompact.extremePoints_nonempty ⟨z, hz, hmax⟩
  exact ⟨x, f.isExtreme_setOf_isMaxOn.extremePoints_subset_extremePoints hx, hx.1.2⟩

/-- An upper bound at every extreme point is an upper bound on the
compact set for an upper semicontinuous real linear functional. -/
theorem le_of_forall_mem_extremePoints_of_upperSemicontinuousOn
    (f : E →ₗ[ℝ] ℝ) (hs : IsCompact s)
    (hf : UpperSemicontinuousOn f s) {c : ℝ}
    (hc : ∀ x ∈ s.extremePoints ℝ, f x ≤ c) :
    ∀ x ∈ s, f x ≤ c := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ :=
    f.exists_mem_extremePoints_isMaxOn_of_upperSemicontinuousOn hs ⟨x, hx⟩ hf
  exact (hmax hx).trans (hc y hy)

end LinearMap
