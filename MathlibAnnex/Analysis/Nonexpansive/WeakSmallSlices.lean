/-
New Lean proofs for the geometric small-slice route to Corollary 1.2 of
the Exact Mathematics with AI FPP note, version 1. Apache-2.0, see LICENSE.
-/
import MathlibAnnex.Analysis.Convex.Slice
import MathlibAnnex.Analysis.Nonexpansive.WeakReduction
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Small norm slices of weakly compact convex sets

In the separable case Baire's theorem is applied on the **dual**. For each ball
in a countable cover we impose closed inequalities satisfied by functionals
attaining their maximum in that ball. Interior in the dual norm permits a
perturbation by a functional norming the displacement from the center.

For general sets, failure of small slices implies each point belongs to the
closed convex hull of points a fixed distance away. Select countably many
witnesses recursively, then apply the preceding result to their closed convex
hull. Neither the ambient space nor its dual needs to be separable.
-/

noncomputable section

open Set Metric NormedSpace TopologicalSpace
open MathlibAnnex.Convex

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

private theorem exists_support_point (hC : C.Nonempty) (hw : WeaklyCompact C)
    (g : X →L[ℝ] ℝ) : ∃ y ∈ C, ∀ x ∈ C, g x ≤ g y := by
  change IsCompact ((toWeakSpace ℝ X) '' C) at hw
  have hcont : Continuous (fun z : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip g
  obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ :=
    hw.exists_isMaxOn (hC.image _) hcont.continuousOn
  exact ⟨y, hy, fun x hx => hmax (show toWeakSpace ℝ X x ∈ (toWeakSpace ℝ X) '' C from
    ⟨x, hx, rfl⟩)⟩

/-- If a maximizer of a functional lies in a ball centered at `a`, then
the functional satisfies these inequalities against every test `f`. -/
private def supportBounds (C : Set X) (a : X) (r : ℝ) : Set (X →L[ℝ] ℝ) :=
  {g | ∀ x ∈ C, ∀ f : X →L[ℝ] ℝ, g x ≤ sSup (f '' C) + (g - f) a + ‖g - f‖ * r}

private theorem isClosed_supportBounds (a : X) (r : ℝ) :
    IsClosed (supportBounds C a r) := by
  simp only [supportBounds, ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have ev (x : X) : Continuous (fun g : X →L[ℝ] ℝ => g x) :=
    (inclusionInDoubleDual ℝ X x).continuous
  exact isClosed_le (ev x) ((continuous_const.add
    ((ev a).comp (continuous_id.sub continuous_const))).add
      ((continuous_id.sub continuous_const).norm.mul continuous_const))

private theorem mem_supportBounds_of_dist_le {g : X →L[ℝ] ℝ} (hb : Bornology.IsBounded C)
    {a y : X} {r : ℝ} (hy : y ∈ C) (hmax : ∀ x ∈ C, g x ≤ g y) (hya : dist y a ≤ r) :
    g ∈ supportBounds C a r := by
  intro x hx f
  rw [dist_eq_norm] at hya
  have h1 : f y ≤ sSup (f '' C) :=
    le_csSup (bddAbove_image_of_isBounded hb f) ⟨y, hy, rfl⟩
  have h2 : (g - f) (y - a) ≤ ‖g - f‖ * r :=
    (le_abs_self _).trans ((g - f).le_opNorm_of_le hya)
  rw [map_sub] at h2
  simp only [sub_apply] at h2 ⊢
  linarith [hmax x hx]

private theorem slice_subset_of_ball_subset_supportBounds {a : X} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) {f : X →L[ℝ] ℝ}
    (h : closedBall f t ⊆ supportBounds C a r) :
    slice C f (t * r) ⊆ closedBall a (2 * r) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨u, hu, hux⟩ := exists_dual_vector'' ℝ (x - a)
  have ht' : ‖t • u‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hu
  have hball : f + t • u ∈ closedBall f t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact ht'
  have hb := h hball x hx f
  rw [add_sub_cancel_left, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul] at hb
  rw [map_sub] at hux
  change u x - u a = ‖x - a‖ at hux
  rw [mem_closedBall, dist_eq_norm]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hx', hb, mul_le_mul_of_nonneg_right ht' hr.le,
    congrArg (fun z : ℝ => t * z) hux]

private theorem hasSmallSlices_of_isSeparable (hC : C.Nonempty) (hw : WeaklyCompact C)
    (hs : IsSeparable C) : HasSmallSlices C := by
  intro η hη
  let r := η / 8
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨A, hA, hd⟩ := hs
  let : Countable A := hA.to_subtype
  have hcover : (⋃ a : A, supportBounds C a.val r) = univ := by
    refine eq_univ_of_forall fun g => ?_
    obtain ⟨y, hy, hmax⟩ := exists_support_point hC hw g
    obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp (hd hy) r hr
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, mem_supportBounds_of_dist_le hw.isBounded hy hmax hdist.le⟩
  obtain ⟨a, f, hf⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ => isClosed_supportBounds _ _) hcover
  obtain ⟨t, ht, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  refine ⟨f, t * r, mul_pos ht hr, slice_nonempty hC hw.isBounded f (mul_pos ht hr), ?_⟩
  refine (diam_le_of_subset_closedBall (by positivity)
    (slice_subset_of_ball_subset_supportBounds hr ht hball)).trans_lt ?_
  unfold r
  linarith

private theorem mem_closedConvexHull_far_of_no_small_slice (hb : Bornology.IsBounded C)
    {η : ℝ} (hη : 0 < η)
    (hbad : ¬ ∃ g : X →L[ℝ] ℝ, ∃ ε : ℝ, 0 < ε ∧ (slice C g ε).Nonempty ∧
      diam (slice C g ε) < η) {x : X} (hx : x ∈ C) :
    x ∈ closedConvexHull ℝ {y ∈ C | η / 4 ≤ dist y x} := by
  by_contra h
  obtain ⟨g, u, hug, hgx⟩ :=
    geometric_hahn_banach_closed_point convex_closedConvexHull isClosed_closedConvexHull h
  let ε := sSup (g '' C) - u
  have hε : 0 < ε := sub_pos.mpr (hgx.trans_le
    (le_csSup (bddAbove_image_of_isBounded hb g) ⟨x, hx, rfl⟩))
  have hsub : slice C g ε ⊆ closedBall x (η / 4) := by
    rintro y ⟨hy, hy'⟩
    rw [mem_closedBall]
    by_contra! hh
    have hlt := hug y (subset_closedConvexHull ⟨hy, hh.le⟩)
    unfold ε at hy'
    linarith
  exact hbad ⟨g, ε, hε, slice_nonempty ⟨x, hx⟩ hb g hε,
    (diam_le_of_subset_closedBall (by positivity) hsub).trans_lt (by linarith)⟩

private theorem exists_countable_generators {x : X} (hx : x ∈ closedConvexHull ℝ C) :
    ∃ S : Set X, S.Countable ∧ S ⊆ C ∧ x ∈ closedConvexHull ℝ S := by
  rw [closedConvexHull_eq_closure_convexHull] at hx
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hx
  have hf (n : ℕ) : ∃ s : Finset X, (s : Set X) ⊆ C ∧ u n ∈ convexHull ℝ (s : Set X) := by
    have hn := hu n
    rw [convexHull_eq_union_convexHull_finite_subsets] at hn
    simpa only [mem_iUnion, exists_prop] using hn
  choose F hsub hmem using hf
  let S : Set X := ⋃ n, (F n : Set X)
  refine ⟨S, countable_iUnion fun n => (F n).countable_toSet, iUnion_subset hsub, ?_⟩
  rw [closedConvexHull_eq_closure_convexHull]
  exact mem_closure_iff_seq_limit.mpr ⟨u, fun n =>
    convexHull_mono (subset_iUnion (fun m => (F m : Set X)) n) (hmem n), hl⟩

private theorem exists_countable_far_witnesses (hC : C.Nonempty) {r : ℝ}
    (hfar : ∀ x ∈ C, x ∈ closedConvexHull ℝ {y ∈ C | r ≤ dist y x}) :
    ∃ S : Set X, S.Countable ∧ S.Nonempty ∧ S ⊆ C ∧
      ∀ x ∈ S, x ∈ closedConvexHull ℝ {y ∈ S | r ≤ dist y x} := by
  classical
  obtain ⟨a, ha⟩ := hC
  have hex (x : X) : ∃ S : Set X, S.Countable ∧ S ⊆ {y ∈ C | r ≤ dist y x} ∧
      (x ∈ C → x ∈ closedConvexHull ℝ S) := by
    by_cases hx : x ∈ C
    · obtain ⟨S, hc, hs, hm⟩ := exists_countable_generators (hfar x hx)
      exact ⟨S, hc, hs, fun _ => hm⟩
    · exact ⟨∅, countable_empty, empty_subset _, fun h => (hx h).elim⟩
  choose F hc hs hm using hex
  let A : ℕ → Set X := Nat.rec {a} (fun _ s => ⋃ x ∈ s, F x)
  have hAc : ∀ n, (A n).Countable := by
    intro n
    induction n with
    | zero => exact countable_singleton a
    | succ n ih =>
      change (⋃ x ∈ A n, F x).Countable
      exact ih.biUnion fun x _ => hc x
  have hAs : ∀ n, A n ⊆ C := by
    intro n
    cases n with
    | zero => exact singleton_subset_iff.mpr ha
    | succ n =>
      change (⋃ x ∈ A n, F x) ⊆ C
      exact iUnion_subset fun x => iUnion_subset fun _ _ hy => (hs x hy).1
  let S := ⋃ n, A n
  have hS : S ⊆ C := iUnion_subset hAs
  refine ⟨S, countable_iUnion hAc, ⟨a, mem_iUnion.mpr ⟨0, mem_singleton a⟩⟩, hS, ?_⟩
  intro x hx
  refine (closedConvexHull ℝ).monotone ?_ (hm x (hS hx))
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  intro y hy
  refine ⟨mem_iUnion.mpr ⟨n + 1, ?_⟩, (hs x hy).2⟩
  change y ∈ ⋃ z ∈ A n, F z
  exact mem_iUnion₂.mpr ⟨x, hn, hy⟩

/-- Every nonempty weakly compact convex set has nonempty functional slices of
arbitrarily small norm diameter. -/
theorem hasSmallSlices_of_weaklyCompact (hC : C.Nonempty) (hw : WeaklyCompact C)
    (hc : Convex ℝ C) : HasSmallSlices C := by
  intro η hη
  by_contra hbad
  obtain ⟨S, hSc, hSn, hSC, hfar⟩ := exists_countable_far_witnesses hC
    (fun _ hx => mem_closedConvexHull_far_of_no_small_slice hw.isBounded hη hbad hx)
  let D := closedConvexHull ℝ S
  have hD : WeaklyCompact D := hw.of_isClosed_convex_subset isClosed_closedConvexHull
    convex_closedConvexHull (closedConvexHull_min hSC hc hw.isClosed)
  have hsep : IsSeparable D := by
    unfold D
    rw [closedConvexHull_eq_closure_convexHull]
    exact ((hSc.isSeparable.span (R := ℝ)).mono
      (convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex)).closure
  obtain ⟨g, ε, _, hne, hdiam⟩ := hasSmallSlices_of_isSeparable
    (hSn.mono subset_closedConvexHull) hD hsep (η / 4) (by positivity)
  obtain ⟨x, hx, _, hxg⟩ := exists_mem_slice_closedConvexHull hne
  apply not_le.mpr hxg
  refine le_on_closedConvexHull ?_ x (hfar x hx)
  rintro y ⟨hy, hdist⟩
  apply le_of_not_gt
  intro hy'
  have hxy := dist_le_diam_of_mem (isBounded_slice hD.isBounded g ε)
    (show y ∈ slice D g ε from ⟨subset_closedConvexHull hy, hy'⟩)
    (show x ∈ slice D g ε from ⟨subset_closedConvexHull hx, hxg⟩)
  exact hdiam.not_ge (hdist.trans hxy)

end MathlibAnnex.Nonexpansive
