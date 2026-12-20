/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §8.2, equations (8.4)–(8.10) and the final comparison.
No upstream Lean proofs are ported. See the repository LICENSE for Apache-2.0 terms.
-/
module

public import MathlibAnnex.Analysis.Convex.Slice
public import MathlibAnnex.Analysis.Convex.Tree.Deficit
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Lower bounds on the diameters of slices of a convex tree

We fix a single positive-weight vertex in the slice. At all later levels a
positive fraction of its mass must remain in the slice. Pointwise vanishing
on its vector alone then makes a small diameter incompatible with vanishing
of the weighted deficit.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical Topology

namespace MathlibAnnex.ConvexTree

open MathlibAnnex.Convex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (T : FiniteLevelTree) (d : ∀ n, T.ι n → X)

/-- Only positive-weight nodes contribute generators. -/
def positiveRange : Set X :=
  {x | ∃ k, ∃ a : T.ι k, 0 < pathWeight T k a ∧ d k a = x}

/-- The norm-closed convex hull in the ambient space. -/
def positiveHull : Set X := closedConvexHull ℝ (positiveRange T d)

theorem mem_positiveHull {k : ℕ} {a : T.ι k} (ha : 0 < pathWeight T k a) :
    d k a ∈ positiveHull T d :=
  subset_closedConvexHull (s := positiveRange T d) ⟨k, a, ha, rfl⟩

theorem positiveHull_nonempty : (positiveHull T d).Nonempty := by
  obtain ⟨a⟩ := T.levelNonempty 0
  exact ⟨d 0 a, mem_positiveHull T d (by simp)⟩

theorem isClosed_positiveHull : IsClosed (positiveHull T d) :=
  isClosed_closedConvexHull

theorem convex_positiveHull : _root_.Convex ℝ (positiveHull T d) :=
  convex_closedConvexHull

theorem positiveHull_subset_closedBall (hd : ∀ n v, ‖d n v‖ ≤ 1) :
    positiveHull T d ⊆ Metric.closedBall (0 : X) 1 := by
  refine closedConvexHull_min ?_ (convex_closedBall _ _) Metric.isClosed_closedBall
  rintro _ ⟨k, a, _, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hd k a

theorem isBounded_positiveHull (hd : ∀ n v, ‖d n v‖ ≤ 1) :
    Bornology.IsBounded (positiveHull T d) :=
  Metric.isBounded_closedBall.subset (positiveHull_subset_closedBall T d hd)

/-- Closedness of the submodule is needed only for this inclusion. -/
theorem positiveHull_subset_submodule (Y : Submodule ℝ X) (hc : IsClosed (Y : Set X))
    (hy : ∀ n v, d n v ∈ Y) : positiveHull T d ⊆ (Y : Set X) := by
  refine closedConvexHull_min ?_ Y.convex hc
  rintro _ ⟨k, a, _, rfl⟩
  exact hy k a

/-- Choose one vertex before choosing any later level. -/
theorem exists_pos_mem_slice (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (g : X →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∃ a : T.ι k, 0 < pathWeight T k a ∧ d k a ∈ slice (positiveHull T d) g ε := by
  have hs := slice_nonempty (positiveHull_nonempty T d) (isBounded_positiveHull T d hd) g hε
  obtain ⟨_, ⟨k, a, ha, rfl⟩, hmem⟩ :=
    exists_mem_slice_closedConvexHull (A := positiveRange T d) hs
  exact ⟨k, a, ha, hmem⟩

/-- The fixed vertex's relative height is a uniform lower bound on the
fraction of descendant mass in the slice, including the starting level. -/
theorem slice_descendant_mass_lower_bound (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (hbar : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    {g : X →L[ℝ] ℝ} {ε : ℝ} (hε : 0 < ε) {k : ℕ} {a : T.ι k}
    (ha : 0 < pathWeight T k a) (hu : d k a ∈ slice (positiveHull T d) g ε)
    {m : ℕ} (h : k ≤ m) :
    (g (d k a) - (sSup (g '' positiveHull T d) - ε)) / ε ≤
      ∑ v ∈ (descendants T h a).filter (fun v => d m v ∈ slice (positiveHull T d) g ε),
        pathWeight T m v / pathWeight T k a := by
  refine slice_mass_lower_bound (descendants T h a)
    (fun v => pathWeight T m v / pathWeight T k a) (d m)
    (isBounded_positiveHull T d hd) hε hu
    (fun v _ => div_nonneg (pathWeight_nonneg T m v) ha.le)
    (sum_relativeWeight_descendants T h ha) ?_ (descendant_barycenter T d hbar h ha)
  intro v _ hv
  exact mem_positiveHull T d ((div_pos_iff_of_pos_right ha).mp hv)

variable (f : ∀ n, T.ι (n + 1) → (X →L[ℝ] ℝ))

/-- The quantitative contradiction at a single sufficiently late level. -/
theorem slice_deficit_lower_bound (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (hbar : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    (hf : ∀ n v, ‖f n v‖ ≤ 1) {g : X →L[ℝ] ℝ} {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} {a : T.ι k} (ha : 0 < pathWeight T k a)
    (hu : d k a ∈ slice (positiveHull T d) g ε)
    (hsmall : Metric.diam (slice (positiveHull T d) g ε) < 1)
    {n : ℕ} (hn : k ≤ n + 1)
    (hvan : ∀ v, |f n v (d k a)| < (1 - Metric.diam (slice (positiveHull T d) g ε)) / 2) :
    ((g (d k a) - (sSup (g '' positiveHull T d) - ε)) / ε) *
        ((1 - Metric.diam (slice (positiveHull T d) g ε)) / 2) ≤
      weightedDeficit T d f n / pathWeight T k a := by
  have hb := isBounded_slice (isBounded_positiveHull T d hd) g ε
  have hm := slice_descendant_mass_lower_bound T d hd hbar hε ha hu hn
  refine le_weightedDeficit_div T d f hd hf n _ ha
    (div_nonneg (sub_nonneg.mpr hsmall.le) (by norm_num)) hm ?_
  intro v hv
  exact half_sub_diam_le_deficit hb hu (Finset.mem_filter.mp hv).2 (hf n v) (hvan v).le

/-- Every positive-width functional slice has diameter at least one. The
vanishing threshold may depend on the fixed vector in the submodule. -/
theorem one_le_diam_slice_of_weightedDetection (Y : Submodule ℝ X)
    (hy : ∀ n v, d n v ∈ Y) (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (hbar : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    (hf : ∀ n v, ‖f n v‖ ≤ 1)
    (hvan : ∀ x ∈ Y, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ v, |f n v x| < η)
    (hq : Tendsto (weightedDeficit T d f) atTop (𝓝 0))
    (g : X →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ Metric.diam (slice (positiveHull T d) g ε) := by
  by_contra! hsmall
  obtain ⟨k, a, ha, hu⟩ := exists_pos_mem_slice T d hd g hε
  let κ := (g (d k a) - (sSup (g '' positiveHull T d) - ε)) / ε
  let c := (1 - Metric.diam (slice (positiveHull T d) g ε)) / 2
  have hκ : 0 < κ := slice_ratio_pos hε hu
  have hc : 0 < c := half_pos (sub_pos.mpr hsmall)
  obtain ⟨N, hN⟩ := hvan (d k a) (hy k a) c hc
  have hlim : Tendsto (fun n => weightedDeficit T d f n / pathWeight T k a) atTop (𝓝 0) := by
    simpa only [zero_div] using hq.div_const (pathWeight T k a)
  obtain ⟨n, hn, hnN, hnk⟩ := ((hlim.eventually (gt_mem_nhds (mul_pos hκ hc))).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop k))).exists
  exact (not_lt_of_ge (slice_deficit_lower_bound T d f hd hbar hf hε ha hu hsmall
    (Nat.le.step hnk) (hN n hnN))) hn

/-- The positive-weight hull fails the geometric small-slice condition. -/
theorem not_hasSmallSlices_of_weightedDetection (Y : Submodule ℝ X)
    (hy : ∀ n v, d n v ∈ Y) (hd : ∀ n v, ‖d n v‖ ≤ 1)
    (hbar : ∀ n (a : T.ι n), d n a = ∑ v ∈ children T a, T.α n v • d (n + 1) v)
    (hf : ∀ n v, ‖f n v‖ ≤ 1)
    (hvan : ∀ x ∈ Y, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ v, |f n v x| < η)
    (hq : Tendsto (weightedDeficit T d f) atTop (𝓝 0)) :
    ¬ HasSmallSlices (positiveHull T d) := by
  intro hs
  obtain ⟨g, ε, hε, _, hdiam⟩ := hs 1 one_pos
  exact (not_lt_of_ge
    (one_le_diam_slice_of_weightedDetection T d f Y hy hd hbar hf hvan hq g hε)) hdiam

end MathlibAnnex.ConvexTree
