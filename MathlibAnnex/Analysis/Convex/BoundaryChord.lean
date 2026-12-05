/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka, OpenAI
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-!
# Boundary chords of compact convex bodies

The line-parameter argument below first treats an arbitrary compact set. The
parameters for which a nonconstant line belongs to the set form a compact set
of real numbers. Its first and last points belong to the frontier. For two
points of the body, the corresponding order along their source line makes
distance additive. Nonexpansiveness and preservation of the endpoint distance
therefore force preservation of the distance between the original two points.

No strict convexity of the target is used. The final convex-hull theorem uses
the same extremal line parameters. This file is an uncompiled source candidate.
-/

open Set

universe u v

namespace MathlibAnnex.ConvexBoundary

/-- The first and last parameters of a nonconstant line meeting a compact set
give boundary points. Every parameter belonging to the set lies between them.
Convexity is unnecessary for this assertion. -/
theorem exists_frontier_line_bounds
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hCc : IsCompact C) {x : X} (hx : x ∈ C)
    {v : X} (hv : v ≠ 0) :
    ∃ a b : ℝ,
      x + a • v ∈ frontier C ∧ x + b • v ∈ frontier C ∧
      a ≤ 0 ∧ 0 ≤ b ∧
      ∀ t : ℝ, x + t • v ∈ C → a ≤ t ∧ t ≤ b := by
  let γ : ℝ → X := fun t => x + t • v
  let s : Set ℝ := γ ⁻¹' C
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hs0 : (0 : ℝ) ∈ s := by simpa [s, γ] using hx
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨B, hB⟩ := (hCc.image continuous_norm).isBounded.bddAbove
  let R : ℝ := (B + ‖x‖) / ‖v‖
  have hbound : ∀ t ∈ s, |t| ≤ R := by
    intro t ht
    have htB : ‖γ t‖ ≤ B := hB ⟨γ t, ht, rfl⟩
    have htNorm : |t| * ‖v‖ ≤ B + ‖x‖ := calc
      |t| * ‖v‖ = ‖t • v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖γ t - x‖ := by congr 1; dsimp [γ]; module
      _ ≤ ‖γ t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ B + ‖x‖ := add_le_add_left htB _
    exact (le_div_iff₀ hvnorm).mpr htNorm
  have hscompact : IsCompact s :=
    isCompact_Icc.of_isClosed_subset (hCc.isClosed.preimage hγ)
      (fun t ht => abs_le.mp (hbound t ht))
  obtain ⟨a, ha, hamin⟩ :=
    hscompact.exists_isMinOn ⟨0, hs0⟩ continuous_id.continuousOn
  obtain ⟨b, hb, hbmax⟩ :=
    hscompact.exists_isMaxOn ⟨0, hs0⟩ continuous_id.continuousOn
  have hafrontier : γ a ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior (show γ a ∈ C from ha)).mpr
    intro haint
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hγ) a haint
    have hsmall : a - ε / 2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have heq : a - ε / 2 - a = -(ε / 2) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have hsmallC : a - ε / 2 ∈ s := interior_subset (s := C) (hball hsmall)
    have hle : a ≤ a - ε / 2 := hamin hsmallC
    linarith
  have hbfrontier : γ b ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior (show γ b ∈ C from hb)).mpr
    intro hbint
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hγ) b hbint
    have hsmall : b + ε / 2 ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have heq : b + ε / 2 - b = ε / 2 := by ring
      rw [heq, abs_of_nonneg (by positivity)]
      linarith
    have hsmallC : b + ε / 2 ∈ s := interior_subset (s := C) (hball hsmall)
    have hle : b + ε / 2 ≤ b := hbmax hsmallC
    linarith
  exact ⟨a, b, hafrontier, hbfrontier, hamin hs0, hbmax hs0,
    fun t ht => ⟨hamin ht, hbmax ht⟩⟩

/-- Distance on an oriented affine line is the scalar parameter difference
times the norm of its direction. -/
theorem dist_add_smul_of_le
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x v : X) {s t : ℝ} (hst : s ≤ t) :
    dist (x + s • v) (x + t • v) = (t - s) * ‖v‖ := by
  rw [dist_eq_norm]
  have heq : x + s • v - (x + t • v) = (s - t) • v := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hst)]
  ring

end MathlibAnnex.ConvexBoundary

theorem MathlibAnnex.ConvexBoundary.isometry_of_nonexpansive_of_frontier
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [Nontrivial X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty)
    (h : C → Y) (hh : LipschitzWith 1 h)
    (hboundary : ∀ a b : frontier C,
      dist (h (Set.inclusion hCc.isClosed.frontier_subset a))
        (h (Set.inclusion hCc.isClosed.frontier_subset b)) = dist a b) :
    Isometry h := by
  apply Isometry.of_dist_eq
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  have hxy' : (x : X) ≠ (y : X) := fun heq => hxy (Subtype.ext heq)
  let v : X := (y : X) - (x : X)
  let γ : ℝ → X := fun t => (x : X) + t • v
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy'.symm
  obtain ⟨a, b, ha, hb, ha0, hb0, hbounds⟩ :=
    MathlibAnnex.ConvexBoundary.exists_frontier_line_bounds hCc x.property hv
  have hzero : γ 0 = (x : X) := by simp [γ]
  have hone : γ 1 = (y : X) := by dsimp [γ, v]; module
  have hb1 : 1 ≤ b := (hbounds 1 (by change γ 1 ∈ C; rw [hone]; exact y.property)).2
  let aC : C := ⟨γ a, hCc.isClosed.frontier_subset ha⟩
  let bC : C := ⟨γ b, hCc.isClosed.frontier_subset hb⟩
  let aF : frontier C := ⟨γ a, ha⟩
  let bF : frontier C := ⟨γ b, hb⟩
  have hboundary' : dist (h aC) (h bC) = dist (γ a) (γ b) := by
    simpa [aC, bC, aF, bF, Subtype.dist_eq] using hboundary aF bF
  have hleft : dist (h aC) (h x) ≤ dist (γ a) (x : X) := by
    simpa [aC, Subtype.dist_eq] using hh.dist_le_mul aC x
  have hright : dist (h y) (h bC) ≤ dist (y : X) (γ b) := by
    simpa [bC, Subtype.dist_eq] using hh.dist_le_mul y bC
  have hmiddle : dist (h x) (h y) ≤ dist x y := by
    simpa using hh.dist_le_mul x y
  have htriangle : dist (h aC) (h bC) ≤
      dist (h aC) (h x) + dist (h x) (h y) + dist (h y) (h bC) := calc
    dist (h aC) (h bC) ≤ dist (h aC) (h x) + dist (h x) (h bC) :=
      dist_triangle _ _ _
    _ ≤ dist (h aC) (h x) + (dist (h x) (h y) + dist (h y) (h bC)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ = dist (h aC) (h x) + dist (h x) (h y) + dist (h y) (h bC) := by ring
  have hline : ∀ s t : ℝ, s ≤ t → dist (γ s) (γ t) = (t - s) * ‖v‖ :=
    fun s t hst => MathlibAnnex.ConvexBoundary.dist_add_smul_of_le (x : X) v hst
  have hab := hline a b (le_trans ha0 hb0)
  have hax := hline a 0 ha0
  have hxyline := hline 0 1 (by norm_num)
  have hyb := hline 1 b hb1
  rw [hzero] at hax
  rw [hzero, hone] at hxyline
  rw [hone] at hyb
  have hadd : dist (γ a) (γ b) =
      dist (γ a) (x : X) + dist x y + dist (y : X) (γ b) := by
    change dist (γ a) (γ b) =
      dist (γ a) (x : X) + dist (x : X) (y : X) + dist (y : X) (γ b)
    rw [hab, hax, hxyline, hyb]
    ring
  exact le_antisymm hmiddle (by linarith)

theorem MathlibAnnex.ConvexBoundary.convexHull_frontier
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty) :
    convexHull ℝ (frontier C) = C := by
  apply Subset.antisymm
  · exact convexHull_min hCc.isClosed.frontier_subset hCv
  intro x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨a, b, ha, hb, ha0, hb0, hbounds⟩ :=
    MathlibAnnex.ConvexBoundary.exists_frontier_line_bounds hCc hx hv
  by_cases hab : a = b
  · have ha_zero : a = 0 := by linarith
    apply subset_convexHull ℝ (frontier C)
    simpa [ha_zero] using ha
  have hablt : a < b := by
    rcases eq_or_lt_of_le (le_trans ha0 hb0) with heq | hlt
    · exact (hab heq).elim
    · exact hlt
  have hden : 0 < b - a := sub_pos.mpr hablt
  have hsum : b / (b - a) + (-a) / (b - a) = 1 := by
    field_simp [ne_of_gt hden] <;> ring
  have hparameter : b / (b - a) * a + (-a) / (b - a) * b = 0 := by
    field_simp [ne_of_gt hden] <;> ring
  have hxseg : x ∈ segment ℝ (x + a • v) (x + b • v) := by
    refine ⟨b / (b - a), (-a) / (b - a), div_nonneg hb0 hden.le,
      div_nonneg (neg_nonneg.mpr ha0) hden.le, hsum, ?_⟩
    calc
      (b / (b - a)) • (x + a • v) + ((-a) / (b - a)) • (x + b • v) =
          (b / (b - a) + (-a) / (b - a)) • x +
            (b / (b - a) * a + (-a) / (b - a) * b) • v := by module
      _ = x := by rw [hsum, hparameter, one_smul, zero_smul, add_zero]
  exact (convex_convexHull ℝ (frontier C)).segment_subset
    (subset_convexHull ℝ (frontier C) ha) (subset_convexHull ℝ (frontier C) hb) hxseg

/-- A nontrivial compact convex body has at least one boundary point. -/
theorem MathlibAnnex.ConvexBoundary.frontier_nonempty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X]
    {C : Set X} (hCc : IsCompact C) (hCv : Convex ℝ C)
    (hCi : (interior C).Nonempty) :
    (frontier C).Nonempty := by
  classical
  by_contra hfrontier
  have heq : frontier C = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hfrontier ⟨x, hx⟩)
  have hCnonempty : C.Nonempty := hCi.mono interior_subset
  rw [← MathlibAnnex.ConvexBoundary.convexHull_frontier hCc hCv hCi, heq] at hCnonempty
  simpa using hCnonempty
