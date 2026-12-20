/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §§2.3, 7.1–7.2 and 8.1–8.2.
See the repository LICENSE for Apache-2.0 terms.
-/
import MathlibAnnex.Analysis.Nonexpansive.ResponseLimit
import MathlibAnnex.Analysis.Convex.Tree.Slice

/-!
# Restricting responses and detectors to the difference span

The construction in the ambient space `X` uses differences in the closed
submodule `Y = differenceSpan K`, without requiring the labels themselves
to belong to `Y`. Restricting each detector does not increase its norm and
preserves its evaluation on every response. Hahn–Banach gives convergence
in the weak topology of `Y` along the very same subsequence as in `X`.
The ambient positive-weight closed convex hull is exactly the image of the
corresponding hull in `Y`. In particular all its points belong to `Y`,
their norms are at most one, and the diameters of its slices agree with
those for the restricted functionals.
-/

noncomputable section

namespace MathlibAnnex.Nonexpansive

open Set Filter Topology TopologicalSpace ConvexTree
open MathlibAnnex.Convex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {K : Set X}

private theorem tendsto_toWeakSpace_of_eval {x : ℕ → X} {a : X}
    (h : ∀ g : X →L[ℝ] ℝ, Tendsto (fun j => g (x j)) atTop (𝓝 (g a))) :
    Tendsto (fun j => toWeakSpace ℝ X (x j)) atTop (𝓝 (toWeakSpace ℝ X a)) := by
  have hinj : Function.Injective (topDualPairing ℝ X).flip := by
    intro y z heq
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun g =>
      DFunLike.congr_fun heq g
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ X).flip hinj).mpr h

/-- The same vector, now a point of the closed linear span of the differences. -/
def responseInSpan {w : ℝ} {x : X} (hx : x ∈ responseSet K w) : differenceSpan K :=
  ⟨x, (responseSet_subset_differenceBall K w hx).1⟩

/-- The common subsequence converges weakly in both spaces. Extend a test
functional by Hahn–Banach only after selecting the subsequence. -/
theorem exists_weak_response_subseq {ι : Type*} [Countable ι] (hsep : IsSeparable K)
    (hw : WeaklyCompact K) (p : ι → ℝ) (x : ℕ → ι → X)
    (hx : ∀ N i, x N i ∈ responseSet K (p i)) :
    ∃ (d : ι → X) (η : ℕ → ℕ) (hd : ∀ i, d i ∈ responseSet K (p i)), StrictMono η ∧
      (∀ i, Tendsto (fun j => toWeakSpace ℝ X (x (η j) i)) atTop (𝓝 (toWeakSpace ℝ X (d i)))) ∧
      ∀ i, Tendsto (fun j => toWeakSpace ℝ (differenceSpan K) (responseInSpan (hx (η j) i)))
        atTop (𝓝 (toWeakSpace ℝ (differenceSpan K) (responseInSpan (hd i)))) := by
  obtain ⟨d, η, hη, hd, hlim⟩ := exists_response_subseq hsep hw p x hx
  refine ⟨d, η, hd, hη, fun i => tendsto_toWeakSpace_of_eval (hlim i), ?_⟩
  intro i
  apply tendsto_toWeakSpace_of_eval
  intro g
  obtain ⟨f, hf, _⟩ := exists_extension_norm_eq (differenceSpan K) g
  simp only [← hf]
  exact hlim i f

/-- Includes the case of a trivial difference span. -/
theorem norm_domRestrict_differenceSpan_le (K : Set X) (f : X →L[ℝ] ℝ) :
    ‖f.domRestrict (differenceSpan K)‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => f.le_opNorm x

variable (T : FiniteLevelTree) (d : ∀ n, T.ι n → X)
variable (hy : ∀ n v, d n v ∈ differenceSpan K)

/-- The same limiting nodes, including the null nodes, in the difference span. -/
def treeInSpan : ∀ n, T.ι n → differenceSpan K :=
  fun n v => ⟨d n v, hy n v⟩

theorem treeInSpan_convex
    (hbar : ∀ n a, d n a = ∑ v ∈ children T a, T.α n v • d (n+1) v)
    (n : ℕ) (a : T.ι n) :
    treeInSpan T d hy n a = ∑ v ∈ children T a, T.α n v • treeInSpan T d hy (n+1) v := by
  apply (differenceSpan K).subtype_injective
  rw [map_sum]
  simp only [map_smul, treeInSpan, Submodule.subtype_apply]
  exact hbar n a

theorem weightedDeficit_treeInSpan (f : ∀ n, T.ι (n+1) → X →L[ℝ] ℝ) :
    weightedDeficit T (treeInSpan T d hy) (fun n v => (f n v).domRestrict (differenceSpan K)) =
      weightedDeficit T d f := rfl

theorem eventually_abs_domRestrict_lt_iff (K : Set X) (f : ∀ n, T.ι (n+1) → X →L[ℝ] ℝ) :
    (∀ x : differenceSpan K, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v,
      |(f n v).domRestrict (differenceSpan K) x| < ε) ↔
    (∀ x ∈ differenceSpan K, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v, |f n v x| < ε) :=
  ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.property⟩

/-- Closedness of the difference span ensures the ambient closure stays in
the span. The reverse inclusion follows by continuous linear preimage. -/
theorem image_positiveHull_treeInSpan :
    (differenceSpan K).subtype '' positiveHull T (treeInSpan T d hy) = positiveHull T d := by
  apply Set.Subset.antisymm
  · apply Set.image_subset_iff.mpr
    refine closedConvexHull_min ?_ ((convex_positiveHull T d).linear_preimage
      (differenceSpan K).subtype) ((isClosed_positiveHull T d).preimage continuous_subtype_val)
    rintro _ ⟨k, a, ha, rfl⟩
    exact mem_positiveHull T d ha
  · have hc : IsClosed (differenceSpan K : Set X) := Submodule.isClosed_topologicalClosure _
    refine closedConvexHull_min ?_ ((convex_positiveHull T
      (treeInSpan T d hy)).linear_image (differenceSpan K).subtype)
      (hc.isClosedMap_subtype_val _ (isClosed_positiveHull T (treeInSpan T d hy)))
    rintro _ ⟨k, a, ha, rfl⟩
    exact ⟨_, mem_positiveHull T (treeInSpan T d hy) ha, rfl⟩

include hy in
theorem positiveHull_subset_differenceBall (hd : ∀ n v, ‖d n v‖ ≤ 1) :
    positiveHull T d ⊆ differenceBall K := by
  rw [differenceBall_eq_inter]
  exact Set.subset_inter (positiveHull_subset_submodule T d (differenceSpan K)
    (Submodule.isClosed_topologicalClosure _) hy) (positiveHull_subset_closedBall T d hd)

/-- Restricting the functional does not change the subset cut out by a slice. -/
theorem image_slice_treeInSpan (g : X →L[ℝ] ℝ) (ε : ℝ) :
    (differenceSpan K).subtype '' slice (positiveHull T (treeInSpan T d hy))
      (g.domRestrict (differenceSpan K)) ε = slice (positiveHull T d) g ε := by
  rw [← image_positiveHull_treeInSpan T d hy]
  simp only [slice, Set.image_image]
  ext x
  constructor
  · rintro ⟨y, ⟨hy', hg⟩, rfl⟩
    exact ⟨⟨y, hy', rfl⟩, hg⟩
  · rintro ⟨⟨y, hy', rfl⟩, hg⟩
    exact ⟨y, ⟨hy', hg⟩, rfl⟩

theorem diam_slice_treeInSpan (g : X →L[ℝ] ℝ) (ε : ℝ) :
    Metric.diam (slice (positiveHull T (treeInSpan T d hy)) (g.domRestrict (differenceSpan K)) ε) =
      Metric.diam (slice (positiveHull T d) g ε) := by
  have hi : Isometry (differenceSpan K).subtype := fun _ _ => rfl
  rw [← hi.diam_image, image_slice_treeInSpan]

end MathlibAnnex.Nonexpansive

end
