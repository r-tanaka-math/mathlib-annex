import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order

/-!
# Isometric self-maps of compact metric spaces

An omitted point has a ball disjoint from the compact image. Its forward
orbit is separated by the radius of that ball, contradicting sequential
compactness. The proof does not assume that the space is nonempty.

This is a source candidate for the pinned Annex baseline. Elaboration and
compilation have not been run in the source-construction lane.
-/

open Set Filter
open scoped Topology

universe u

/-- An isometric self-map of a compact metric space is surjective. -/
theorem MathlibAnnex.Isometry.surjective_of_compactSpace
    {K : Type u} [MetricSpace K] [CompactSpace K]
    {q : K → K} (hq : Isometry q) :
    Function.Surjective q := by
  classical
  intro x
  by_contra hx
  have hxrange : x ∉ Set.range q := hx
  have hclosed : IsClosed (Set.range q) :=
    (isCompact_range hq.continuous).isClosed
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hclosed.isOpen_compl x hxrange
  let orbit : ℕ → K := Nat.rec x (fun _ y => q y)
  have horbit_zero : orbit 0 = x := rfl
  have horbit_succ (n : ℕ) : orbit (n + 1) = q (orbit n) := rfl
  have horbit_range (n : ℕ) (hn : 0 < n) : orbit n ∈ Set.range q := by
    cases n with
    | zero => omega
    | succ n => exact ⟨orbit n, rfl⟩
  have hshift (m n : ℕ) :
      dist (orbit m) (orbit (m + n)) = dist x (orbit n) := by
    induction m with
    | zero => simp only [Nat.zero_add, horbit_zero]
    | succ m ih =>
        rw [Nat.succ_add]
        change dist (q (orbit m)) (q (orbit (m + n))) = dist x (orbit n)
        rw [hq.dist_eq, ih]
  have hseparated (m n : ℕ) (hmn : m < n) : ε ≤ dist (orbit m) (orbit n) := by
    have hpositive : 0 < n - m := by omega
    have hgap : ε ≤ dist x (orbit (n - m)) := by
      by_contra hlt
      have hmem : orbit (n - m) ∈ Metric.ball x ε := by
        simpa only [Metric.mem_ball, dist_comm] using (lt_of_not_ge hlt)
      exact (hball hmem) (horbit_range (n - m) hpositive)
    calc
      ε ≤ dist x (orbit (n - m)) := hgap
      _ = dist (orbit m) (orbit (m + (n - m))) := (hshift m (n - m)).symm
      _ = dist (orbit m) (orbit n) := by
        have hcancel : m + (n - m) = n := by omega
        rw [hcancel]
  obtain ⟨y, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq orbit
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  have hfirst : dist (orbit (φ N)) y < ε / 2 := hN N le_rfl
  have hsecond : dist y (orbit (φ (N + 1))) < ε / 2 := by
    simpa only [Function.comp_apply, dist_comm] using hN (N + 1) (Nat.le_succ N)
  have hsep := hseparated (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  have htriangle := dist_triangle (orbit (φ N)) y (orbit (φ (N + 1)))
  linarith
