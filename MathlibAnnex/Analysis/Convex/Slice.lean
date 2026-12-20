/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §§1.1 and 8.2, steps 1–2. No upstream Lean proof is
ported here. See the repository LICENSE for Apache-2.0 terms.
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Functional slices and finite barycenters

The slice is cut near the supremum of a real continuous linear functional.
The mass estimate uses membership of the points in the support only. Thus
points with zero coefficient can lie outside the set.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace MathlibAnnex.Convex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional slice of a set. The intended domain consists of nonempty bounded
sets and positive widths. The functional may be zero. -/
def slice (D : Set X) (g : X →L[ℝ] ℝ) (ε : ℝ) : Set X :=
  {x | x ∈ D ∧ sSup (g '' D) - ε < g x}

/-- A set admits nonempty slices of arbitrarily small norm diameter. -/
def HasSmallSlices (D : Set X) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ g : X →L[ℝ] ℝ, ∃ ε : ℝ, 0 < ε ∧
    (slice D g ε).Nonempty ∧ Metric.diam (slice D g ε) < η

variable {D : Set X}

/-- A bounded set has bounded functional slices. -/
theorem isBounded_slice (hb : Bornology.IsBounded D) (g : X →L[ℝ] ℝ) (ε : ℝ) :
    Bornology.IsBounded (slice D g ε) :=
  hb.subset fun _ hx => hx.1

/-- The functional supremum defining a slice is taken over a set bounded above. -/
theorem bddAbove_image_of_isBounded (hb : Bornology.IsBounded D) (g : X →L[ℝ] ℝ) :
    BddAbove (g '' D) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨‖g‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self (g x)).trans (g.le_opNorm_of_le (hR x hx))

/-- Positive width suffices for nonemptiness, also for the zero functional. -/
theorem slice_nonempty (hD : D.Nonempty) (hb : Bornology.IsBounded D)
    (g : X →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) : (slice D g ε).Nonempty := by
  have hgb : BddAbove (g '' D) := bddAbove_image_of_isBounded hb g
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    (lt_csSup_iff hgb (hD.image g)).mp (sub_lt_self (sSup (g '' D)) hε)
  exact ⟨x, hx, h⟩

/-- An upper bound for a continuous linear functional passes from generators
to their closed convex hull. -/
theorem le_on_closedConvexHull {A : Set X} {g : X →L[ℝ] ℝ} {a : ℝ}
    (ha : ∀ x ∈ A, g x ≤ a) : ∀ x ∈ closedConvexHull ℝ A, g x ≤ a := by
  have h : A ⊆ {x | g x ≤ a} := fun x hx => ha x hx
  exact fun _ hx => closedConvexHull_min h (convex_halfSpace_le g.toLinearMap.isLinear a)
    (isClosed_le g.continuous continuous_const) hx

/-- Passing to the closed convex hull of a nonempty bounded set preserves the
supremum of a continuous linear functional. -/
theorem sSup_image_closedConvexHull {A : Set X} (hA : A.Nonempty)
    (hb : Bornology.IsBounded A) (g : X →L[ℝ] ℝ) :
    sSup (g '' closedConvexHull ℝ A) = sSup (g '' A) := by
  have hgb : BddAbove (g '' A) := bddAbove_image_of_isBounded hb g
  have hup : sSup (g '' A) ∈ upperBounds (g '' closedConvexHull ℝ A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact le_on_closedConvexHull (fun y hy => le_csSup hgb ⟨y, hy, rfl⟩) x hx
  have hsub : g '' A ⊆ g '' closedConvexHull ℝ A :=
    Set.image_mono subset_closedConvexHull
  exact le_antisymm (csSup_le ((hA.image g).mono hsub) fun _ h => hup h)
    (csSup_le_csSup ⟨_, hup⟩ (hA.image g) hsub)

/-- Every nonempty slice of the closed convex hull contains a generator. -/
theorem exists_mem_slice_closedConvexHull {A : Set X} {g : X →L[ℝ] ℝ} {ε : ℝ}
    (h : (slice (closedConvexHull ℝ A) g ε).Nonempty) :
    ∃ x ∈ A, x ∈ slice (closedConvexHull ℝ A) g ε := by
  obtain ⟨u, hu, hgu⟩ := h
  by_contra hnone
  apply (not_le.mpr hgu)
  refine le_on_closedConvexHull ?_ u hu
  intro x hx
  exact le_of_not_gt fun hgt =>
    hnone ⟨x, hx, subset_closedConvexHull hx, hgt⟩

/-- The relative height of any point in the slice above the cutting hyperplane
is strictly positive. -/
theorem slice_ratio_pos {g : X →L[ℝ] ℝ} {ε : ℝ} {u : X}
    (hε : 0 < ε) (hu : u ∈ slice D g ε) :
    0 < (g u - (sSup (g '' D) - ε)) / ε :=
  div_pos (sub_pos.mpr hu.2) hε

/-- A barycenter in a slice forces at least its relative height in slice mass.
Only positive coefficients require membership in the ambient set. -/
theorem slice_mass_lower_bound {g : X →L[ℝ] ℝ} {ε : ℝ} {u : X} {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (hb : Bornology.IsBounded D) (hε : 0 < ε) (hu : u ∈ slice D g ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 < w i → x i ∈ D) (he : u = ∑ i ∈ s, w i • x i) :
    (g u - (sSup (g '' D) - ε)) / ε ≤
      ∑ i ∈ s.filter (fun i => x i ∈ slice D g ε), w i := by
  let a := sSup (g '' D) - ε
  have hgb : BddAbove (g '' D) := bddAbove_image_of_isBounded hb g
  have hD : D.Nonempty := ⟨u, hu.1⟩
  have hsup := isLUB_csSup (hD.image g) hgb
  have hterm (i : ι) (hi : i ∈ s) :
      w i * (g (x i) - a) ≤ (if x i ∈ slice D g ε then w i else 0) * ε := by
    rcases (hw i hi).eq_or_lt with hz | hp
    · simp [← hz]
    have hmem := hx i hi hp
    split
    · have hg : g (x i) ≤ sSup (g '' D) := hsup.1 ⟨x i, hmem, rfl⟩
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact sub_le_iff_le_add.mpr (by simpa [a] using hg)
    · rename_i hout
      have hg : g (x i) ≤ a := le_of_not_gt fun h => hout ⟨hmem, h⟩
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hg)
  apply (div_le_iff₀ hε).mpr
  calc
    g u - a = ∑ i ∈ s, w i * (g (x i) - a) := by
      rw [he, map_sum]
      simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i ∈ s, (if x i ∈ slice D g ε then w i else 0) * ε :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_filter]

end MathlibAnnex.Convex
