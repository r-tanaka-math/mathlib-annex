/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka
-/
import MathlibAnnex.Analysis.Convex.CompactHull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Extreme points in a common supporting face

This module transports the existing compact-convex-hull theorem for finite Pi
spaces to an arbitrary finite-dimensional real normed space. It then takes an
extreme point of the exposed maximizing face and retains both raw memberships.
The latter use `extremePoints_convexHull_subset`, so no closure is inserted into
the convex hull or the conclusion.

Source candidate only: elaboration and compilation have not been run.
-/

noncomputable section

open Set Module
open scoped Topology

/-- The convex hull of a compact subset of a finite-dimensional real normed
space is compact. The finite Pi result is the existing Annex provider. -/
theorem MathlibAnnex.isCompact_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Set E} (hRc : IsCompact R) :
    IsCompact (convexHull ℝ R) := by
  classical
  letI : Fintype (Basis.ofVectorSpaceIndex ℝ E) := Fintype.ofFinite _
  let e : E ≃L[ℝ] (Basis.ofVectorSpaceIndex ℝ E → ℝ) :=
    (Basis.ofVectorSpace ℝ E).equivFun.toContinuousLinearEquiv
  have himage : convexHull ℝ R = e.symm '' convexHull ℝ (e '' R) := by
    apply Set.Subset.antisymm
    · have hc : Convex ℝ (e.symm '' convexHull ℝ (e '' R)) := by
        rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ a b ha hb hab
        refine ⟨a • u + b • v, (convex_convexHull ℝ (e '' R)) hu hv ha hb hab, ?_⟩
        simp only [map_add, map_smul]
      apply convexHull_min ?_ hc
      intro x hx
      exact ⟨e x, subset_convexHull ℝ _ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    · have hc : Convex ℝ (e.symm ⁻¹' convexHull ℝ R) := by
        intro x hx y hy a b ha hb hab
        change e.symm (a • x + b • y) ∈ convexHull ℝ R
        simpa only [map_add, map_smul] using
          (convex_convexHull ℝ R) hx hy ha hb hab
      have hs : convexHull ℝ (e '' R) ⊆ e.symm ⁻¹' convexHull ℝ R := by
        apply convexHull_min ?_ hc
        rintro y ⟨x, hx, rfl⟩
        change e.symm (e x) ∈ convexHull ℝ R
        simpa only [e.symm_apply_apply] using subset_convexHull ℝ R hx
      rintro x ⟨y, hy, rfl⟩
      exact hs hy
  rw [himage]
  exact (MathlibAnnex.isCompact_convexHull_pi (e '' R)
    (hRc.image e.continuous)).image e.symm.continuous

/-- A supporting face of a compact convex hull contains an extreme point of
the whole hull. When two raw sets generate the same hull, that same point
belongs to both raw sets. -/
theorem MathlibAnnex.exists_mem_extremePoints_inter_of_convexHull_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R S : Set E}
    (hRc : IsCompact R) (hRn : R.Nonempty)
    (hSc : IsCompact S) (hSn : S.Nonempty)
    (hHull : convexHull ℝ R = convexHull ℝ S) (ℓ : E →L[ℝ] ℝ) :
    ∃ z : E,
      z ∈ (convexHull ℝ R).extremePoints ℝ ∧
      z ∈ R ∧ z ∈ S ∧
      ∀ y ∈ convexHull ℝ R, ℓ y ≤ ℓ z := by
  classical
  let K : Set E := convexHull ℝ R
  have hKc : IsCompact K := MathlibAnnex.isCompact_convexHull hRc
  have hKn : K.Nonempty := hRn.mono (subset_convexHull ℝ R)
  obtain ⟨x, hx, hmax⟩ :=
    hKc.exists_isMaxOn hKn ℓ.continuous.continuousOn
  let F : Set E := {z ∈ K | ∀ y ∈ K, ℓ y ≤ ℓ z}
  have hF : IsExposed ℝ K F := fun _ => ⟨ℓ, rfl⟩
  have hFn : F.Nonempty := ⟨x, hx, hmax⟩
  obtain ⟨z, hz⟩ := (hF.isCompact hKc).extremePoints_nonempty hFn
  have hzK : z ∈ K.extremePoints ℝ :=
    hF.isExtreme.extremePoints_subset_extremePoints hz
  have hzR : z ∈ R := extremePoints_convexHull_subset hzK
  have hzS : z ∈ S := by
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    rw [← hHull]
    exact hzK
  exact ⟨z, hzK, hzR, hzS, hz.1.2⟩
