/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
The decreasing sequence construction follows Lemma 1, p. 61, with
a different choice of weights and an additional invariance conclusion.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A single nonexpansive map for a decreasing sequence of retracts

A tail of mass `2 ^ (-n ^ 2)` makes the contribution after term `n`
negligible relative to the contribution from term `n` onwards.
The construction also preserves every common closed convex invariant set.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace BruckAverage

private def mass (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n ^ 2)

private theorem mass_pos (n : ℕ) : 0 < mass n :=
  pow_pos (by norm_num : (0 : ℝ) < 1/2) _

private theorem tendsto_half :
    Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem tendsto_mass : Tendsto mass atTop (𝓝 0) :=
  tendsto_half.comp (tendsto_atTop_mono (g := fun n : ℕ => n ^ 2)
    (fun n => Nat.le_self_pow two_ne_zero n) tendsto_id)

private def weight (n : ℕ) : ℝ := mass n - mass (n + 1)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  apply sub_nonneg.mpr
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (Nat.pow_le_pow_left (Nat.le_succ n) 2)

private theorem sum_weight (n : ℕ) :
    ∑ i ∈ range n, weight i = 1 - mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [sum_range_succ, ih, weight]; ring

private theorem hasSum_weight : HasSum weight 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg weight_nonneg _).2
  simp only [sum_weight]
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_mass

private theorem hasSum_initial (n : ℕ) (b : ℝ) :
    HasSum (fun i => if i < n then weight i * b else 0) ((1 - mass n) * b) := by
  rw [← sum_weight, sum_mul]
  have h : (∑ i ∈ range n, if i < n then weight i * b else 0) =
      ∑ i ∈ range n, weight i * b :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (mt mem_range.mpr hi)

private theorem hasSum_tail (n : ℕ) (b : ℝ) :
    HasSum (fun i => weight i * b - if i < n then weight i * b else 0) (mass n * b) := by
  rw [show mass n * b = 1 * b - (1 - mass n) * b by ring]
  exact (hasSum_weight.mul_right b).sub (hasSum_initial n b)

private theorem weighted_norm (i : ℕ) (x : X) :
    ‖weight i • x‖ = weight i * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg i)]

private theorem hasSum_const (x : X) :
    HasSum (fun i => weight i • x) x := by
  simpa using hasSum_weight.smul_const x

private theorem mem_of_hasSum {D : Set X} (hd : IsClosed D) (hv : Convex ℝ D)
    {y : ℕ → X} {z : X} (hm : ∀ n, y n ∈ D) (hz : HasSum (fun i => weight i • y i) z) :
    z ∈ D := by
  have ht := hz.tendsto_sum_nat.add (tendsto_mass.smul (tendsto_const_nhds (x := y 0)))
  rw [zero_smul, add_zero] at ht
  refine hd.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let w := fun i => if i < n then weight i else mass n
  let u := fun i => if i < n then y i else y 0
  have hp : ∀ i ∈ range (n + 1), 0 ≤ w i := fun i _ =>
    by unfold w; split; exact weight_nonneg _; exact (mass_pos _).le
  have hsum : ∑ i ∈ range (n + 1), w i = 1 := by
    rw [sum_range_succ, sum_congr (g := weight) rfl
      (fun i hi => ite_eq_left (mem_range.mp hi)), sum_weight]
    simp [w]
  have hmem : ∀ i ∈ range (n + 1), u i ∈ D := fun i _ =>
    by unfold u; split <;> exact hm _
  have h := hv.sum_mem hp hsum hmem
  rw [sum_range_succ, sum_congr (g := fun i => weight i • y i) rfl
      (fun i hi => by simp [w, u, mem_range.mp hi])] at h
  simpa [w, u] using h

private theorem dist_le_of_fixed {C : Set X} (r : ℕ → C → C)
    (hr : ∀ n, LipschitzWith 1 (r n))
    (hfix : ∀ n m, n ≤ m → ∀ x, r n (r m x) = r m x)
    (x : C) (hx : HasSum (fun i => weight i • (r i x : X)) (x : X))
    {b : ℝ} (hb : ∀ y z : C, dist y z ≤ b) (n : ℕ) :
    dist x (r n x) ≤ (1/2 : ℝ) ^ (2*n+1) * b := by
  let d := dist x (r n x)
  have he : d ≤ (1 - mass n) * d + mass (n+1) * b := by
    refine (hx.sub (hasSum_const (r n x : X))).norm_le_of_bounded
      ((hasSum_initial n d).add (hasSum_tail (n+1) b)) ?_ |>.trans' ?_
    · intro i
      rw [← smul_sub, weighted_norm, ← dist_eq_norm, ← Subtype.dist_eq]
      rcases lt_trichotomy i n with hi | hi | hi
      · rw [ite_eq_left hi, ite_eq_left (Nat.lt_succ_of_lt hi), sub_self, add_zero]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg i)
        simpa [hfix _ _ hi.le, d] using (hr i).dist_le_mul x (r n x)
      · subst i
        simp
      · rw [ite_eq_right (not_lt.mpr hi.le), ite_eq_right (not_lt.mpr hi), sub_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (hb _ _) (weight_nonneg i)
    · rw [← dist_eq_norm]
      exact le_rfl
  have hrec : mass (n+1) = mass n * (1/2 : ℝ) ^ (2*n+1) := by
    unfold mass
    rw [← pow_add, show (n+1)^2 = n^2 + (2*n+1) by ring]
  rw [hrec] at he
  apply le_of_mul_le_mul_left _ (mass_pos n)
  change mass n * d ≤ _
  linarith

private theorem fixed_of_hasSum {C : Set X} (hb : Bornology.IsBounded C)
    (r : ℕ → C → C) (hr : ∀ n, LipschitzWith 1 (r n))
    (hfix : ∀ n m, n ≤ m → ∀ x, r n (r m x) = r m x)
    (x : C) (hx : HasSum (fun i => weight i • (r i x : X)) (x : X)) (i : ℕ) : r i x = x := by
  obtain ⟨b, hb'⟩ := Metric.isBounded_iff.mp hb
  have ht : Tendsto (fun n => r n x) atTop (𝓝 x) := by
    have hpow := tendsto_half.comp (tendsto_atTop_mono
      (g := fun n : ℕ => 2*n+1) (fun n => by dsimp; omega) tendsto_id)
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_comm _ _).le.trans
        (dist_le_of_fixed r hr hfix x hx (fun y z => hb' y.prop z.prop) n))
    simpa only [zero_mul, Function.comp_apply] using hpow.mul_const b
  exact tendsto_nhds_unique ((hr i).continuous.continuousAt.tendsto.comp ht)
    (ht.congr' ((eventually_ge_atTop i).mono fun n hn => (hfix i n hn x).symm))

end BruckAverage

open BruckAverage

/-- A decreasing sequence of ranges of nonexpansive retractions admits a single
nonexpansive map whose fixed points are exactly the common fixed points.
The last clause keeps every common closed convex invariant set invariant. -/
theorem exists_average_of_antitone [CompleteSpace X] {C : Set X}
    (hc : IsClosed C) (hb : Bornology.IsBounded C) (hcv : Convex ℝ C)
    (r : ℕ → C → C) (hr : ∀ n, LipschitzWith 1 (r n))
    (hfix : ∀ n m, n ≤ m → ∀ x, r n (r m x) = r m x) :
    ∃ f : C → C, LipschitzWith 1 f ∧ (∀ x, f x = x ↔ ∀ n, r n x = x) ∧
      (∀ D : Set X, IsClosed D → Convex ℝ D →
        (∀ n, ∀ x : C, ↑x ∈ D → ↑(r n x) ∈ D) → ∀ x : C, ↑x ∈ D → ↑(f x) ∈ D) := by
  obtain ⟨b, hb'⟩ := hb.exists_norm_le
  have ht (x : C) : ∃ z : X, HasSum (fun i => weight i • (r i x : X)) z := by
    refine Summable.of_norm_bounded (hasSum_weight.mul_right b).summable fun i => ?_
    rw [weighted_norm]
    exact mul_le_mul_of_nonneg_left (hb' _ (r i x).prop) (weight_nonneg _)
  choose g hg using ht
  let f : C → C := fun x => ⟨g x, mem_of_hasSum hc hcv (fun i => (r i x).prop) (hg x)⟩
  have hf (x : C) : HasSum (fun i => weight i • (r i x : X)) (f x : X) := hg x
  refine ⟨f, LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro x y
    rw [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one]
    apply ((hf x).sub (hf y)).norm_le_of_bounded (hasSum_weight.mul_right (dist x y))
    intro i
    rw [← smul_sub, weighted_norm, ← dist_eq_norm, ← Subtype.dist_eq]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
    simpa using (hr i).dist_le_mul x y
  · intro x
    constructor
    · intro h
      exact fixed_of_hasSum hb r hr hfix x (by simpa only [h] using hf x)
    · intro h
      apply Subtype.ext
      exact (hf x).unique (by simpa only [h] using hasSum_const (x : X))
  · intro D hd hv hD x hx
    exact mem_of_hasSum hd hv (fun i => hD i x hx) (hf x)

end MathlibAnnex.Nonexpansive
