/-
New Lean proofs following Exact Mathematics with AI, FPP expository note,
version 1 (2026-10-16), §7. See the repository LICENSE for Apache-2.0 terms.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakMetric
import MathlibAnnex.Analysis.Convex.Tree.Deficit
import Mathlib.Topology.Sequences

/-!
# Common weak limits of the finite block responses

Only a rescaled copy of the compact difference set at a fixed vertex is needed.
The product used to select the subsequence has one factor per vertex, including
the root. The finite addition identity and detection inequalities are passed to
the limit by scalar evaluation along that same subsequence.
-/

noncomputable section

open Set Metric Filter TopologicalSpace
open scoped Pointwise Topology

namespace MathlibAnnex.Nonexpansive

open MathlibAnnex.ConvexTree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The container for a normalized response of weight `w`. The zero branch
is a singleton, even if the ambient closed difference ball is noncompact. -/
def responseSet (K : Set X) (w : ℝ) : Set X :=
  if 0 < w then
    ((fun x : X => w⁻¹ • x) '' (K - K)) ∩ closedBall (0 : X) 1
  else {0}

variable {K : Set X} {w : ℝ}

theorem zero_mem_responseSet (hK : K.Nonempty) (w : ℝ) :
    (0 : X) ∈ responseSet K w := by
  obtain ⟨x, hx⟩ := hK
  unfold responseSet
  split
  · exact ⟨⟨x - x, sub_mem_sub hx hx, by simp⟩, by simp⟩
  · rfl

theorem responseSet_subset_differenceBall (K : Set X) (w : ℝ) :
    responseSet K w ⊆ differenceBall K := by
  unfold responseSet
  split
  · rintro x ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨(differenceSpan K).smul_mem _ ?_, by simpa only [mem_closedBall,
      dist_zero_right] using hx⟩
    exact (Submodule.span ℝ (K - K)).le_topologicalClosure (Submodule.subset_span hy)
  · rintro x (rfl : x = 0)
    exact ⟨(differenceSpan K).zero_mem, by simp⟩

theorem isSeparable_responseSet (hsep : IsSeparable K) (w : ℝ) :
    IsSeparable (responseSet K w) :=
  (differenceSpan_isSeparable hsep).mono fun _ hx =>
    (responseSet_subset_differenceBall K w hx).1

/-- Take differences and multiply by the fixed scalar in the actual weak topology. -/
theorem weaklyCompact_scaledDifferences (hw : WeaklyCompact K) (c : ℝ) :
    WeaklyCompact ((fun x : X => c • x) '' (K - K)) := by
  let W := toWeakSpace ℝ X
  let g : WeakSpace ℝ X × WeakSpace ℝ X → WeakSpace ℝ X :=
    fun p => c • (p.1 - p.2)
  have hgc : Continuous g := (continuous_fst.sub continuous_snd).const_smul c
  have hk : IsCompact (W '' K) := hw
  have heq : W '' ((fun x : X => c • x) '' (K - K)) =
      g '' ((W '' K) ×ˢ (W '' K)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx, t, ht, rfl⟩ := mem_sub.mp hy
      exact ⟨(W x, W t), ⟨⟨x, hx, rfl⟩, ⟨t, ht, rfl⟩⟩, by simp only [g, map_smul, map_sub]⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨x, hx, hxu⟩, ⟨t, ht, htv⟩⟩, rfl⟩
      change W x = u at hxu
      change W t = v at htv
      subst u v
      exact ⟨_, ⟨x - t, sub_mem_sub hx ht, rfl⟩, by simp only [g, map_smul, map_sub]⟩
  change IsCompact (W '' ((fun x : X => c • x) '' (K - K)))
  rw [heq]
  exact (hk.prod hk).image hgc

theorem weaklyCompact_responseSet (hw : WeaklyCompact K) (w : ℝ) :
    WeaklyCompact (responseSet K w) := by
  unfold responseSet WeaklyCompact
  split
  · rw [Set.image_inter (toWeakSpace ℝ X).injective]
    exact IsCompact.inter_right (weaklyCompact_scaledDifferences hw w⁻¹)
      (weaklyClosed_closedBall 0 1)
  · rw [Set.image_singleton]
    exact isCompact_singleton

/-- Normalization is performed only at a reached vertex of positive weight. -/
def normalizedResponse (N k : ℕ) (w : ℝ) (x : X) : X :=
  if k ≤ N ∧ 0 < w then w⁻¹ • x else 0

theorem normalizedResponse_mem (hK : K.Nonempty) {N k : ℕ} {x : X}
    (hx : k ≤ N → x ∈ K - K) (hb : k ≤ N → ‖x‖ ≤ w) :
    normalizedResponse N k w x ∈ responseSet K w := by
  unfold normalizedResponse
  split
  · next h =>
      rw [responseSet, ite_eq_left h.2]
      refine ⟨⟨x, hx h.1, rfl⟩, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h.2)]
      exact (mul_le_mul_of_nonneg_left (hb h.1) (inv_pos.mpr h.2).le).trans_eq
        (inv_mul_cancel₀ h.2.ne')
  · exact zero_mem_responseSet hK _

theorem smul_normalizedResponse {N k : ℕ} {x : X} (hk : k ≤ N) (hb : ‖x‖ ≤ w) :
    w • normalizedResponse N k w x = x := by
  by_cases hp : 0 < w
  · rw [normalizedResponse, ite_eq_left ⟨hk, hp⟩, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · have hx : x = 0 := norm_le_zero_iff.mp (hb.trans (le_of_not_gt hp))
    simp [hx, normalizedResponse]

/-- Compactness and countable first countability give one subsequence for all
coordinates. No subsequence is reselected when applying a functional. -/
theorem exists_response_subseq {ι : Type*} [Countable ι] (hsep : IsSeparable K)
    (hw : WeaklyCompact K) (p : ι → ℝ) (x : ℕ → ι → X)
    (hx : ∀ N i, x N i ∈ responseSet K (p i)) :
    ∃ (d : ι → X) (η : ℕ → ℕ), StrictMono η ∧
      (∀ i, d i ∈ responseSet K (p i)) ∧
      ∀ (i : ι) (g : X →L[ℝ] ℝ), Tendsto (fun j => g (x (η j) i)) atTop (𝓝 (g (d i))) := by
  let C := fun i => responseSet K (p i)
  let : ∀ i, CompactSpace (WeakCarrier (C i)) :=
    fun i => (weaklyCompact_responseSet hw (p i)).compactSpace
  let : ∀ i, MetrizableSpace (WeakCarrier (C i)) :=
    fun i => weakCarrier_metrizable (isSeparable_responseSet hsep (p i))
      (weaklyCompact_responseSet hw (p i))
  let y : ℕ → ∀ i, WeakCarrier (C i) :=
    fun N i => normToWeak (C i) ⟨x N i, hx N i⟩
  obtain ⟨a, η, hη, ha⟩ := CompactSpace.tendsto_subseq y
  refine ⟨fun i => (normToWeak (C i)).symm (a i), η, hη,
    fun i => ((normToWeak (C i)).symm (a i)).property, ?_⟩
  intro i g
  have hc : Continuous (fun z : WeakCarrier (C i) => g ((normToWeak (C i)).symm z)) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip g).comp continuous_subtype_val
  exact (hc.tendsto _).comp (tendsto_pi_nhds.mp ha i)

section Tree

variable (T : FiniteLevelTree) (Δ : ℕ → ∀ k, T.ι k → X)

/-- At every fixed vertex the raw response converges weakly along this
subsequence to the path weight times a point of the corresponding container.
The initial finitely many out-of-range values of the raw array are irrelevant. -/
theorem exists_weightedResponse_subseq (hK : K.Nonempty) (hsep : IsSeparable K)
    (hw : WeaklyCompact K)
    (hmem : ∀ N k v, k ≤ N → Δ N k v ∈ K - K)
    (hnorm : ∀ N k v, k ≤ N → ‖Δ N k v‖ ≤ pathWeight T k v) :
    ∃ (d : ∀ k, T.ι k → X) (η : ℕ → ℕ), StrictMono η ∧
      (∀ k v, d k v ∈ responseSet K (pathWeight T k v)) ∧
      ∀ k v (g : X →L[ℝ] ℝ), Tendsto (fun j => g (Δ (η j) k v)) atTop
        (𝓝 (g (pathWeight T k v • d k v))) := by
  let p : (Σ k, T.ι k) → ℝ := fun i => pathWeight T i.1 i.2
  let x : ℕ → (Σ k, T.ι k) → X :=
    fun N i => normalizedResponse N i.1 (p i) (Δ N i.1 i.2)
  obtain ⟨z, η, hη, hz, hlim⟩ := exists_response_subseq hsep hw p x
    (fun N i => normalizedResponse_mem hK (hmem N i.1 i.2) (hnorm N i.1 i.2))
  refine ⟨fun k v => z ⟨k, v⟩, η, hη, fun k v => hz ⟨k, v⟩, ?_⟩
  intro k v g
  rw [map_smul, smul_eq_mul]
  refine ((hlim ⟨k, v⟩ g).const_mul (pathWeight T k v)).congr' ?_
  filter_upwards [hη.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
  change pathWeight T k v * g (normalizedResponse (η j) k (pathWeight T k v)
    (Δ (η j) k v)) = g (Δ (η j) k v)
  rw [← smul_eq_mul, ← map_smul, smul_normalizedResponse hj (hnorm (η j) k v hj)]

variable {η : ℕ → ℕ} (d : ∀ k, T.ι k → X)

/-- The finite telescoping identity survives along the common subsequence. -/
theorem weightedResponse_limit_add (hη : StrictMono η)
    (hlim : ∀ k v (g : X →L[ℝ] ℝ), Tendsto (fun j => g (Δ (η j) k v)) atTop
      (𝓝 (g (pathWeight T k v • d k v))))
    (hsum : ∀ N k a, k < N → Δ N k a = ∑ v ∈ children T a, Δ N (k+1) v)
    (k : ℕ) (a : T.ι k) :
    pathWeight T k a • d k a =
      ∑ v ∈ children T a, pathWeight T (k+1) v • d (k+1) v := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro g
  rw [map_sum]
  apply tendsto_nhds_unique (hlim k a g)
  refine (tendsto_finsetSum (children T a) (fun v _ => hlim (k+1) v g)).congr' ?_
  filter_upwards [hη.tendsto_atTop.eventually (eventually_gt_atTop k)] with j hj
  rw [hsum (η j) k a hj, map_sum]

theorem eq_zero_of_mem_responseSet_zero {x : X} (hx : x ∈ responseSet K 0) : x = 0 := by
  simpa [responseSet] using hx

/-- Divide only for a positive parent. At a null parent all children belong
to their singleton containers, so the convex relation still holds. -/
theorem response_limit_convex
    (hmem : ∀ k v, d k v ∈ responseSet K (pathWeight T k v))
    (hadd : ∀ k a, pathWeight T k a • d k a =
      ∑ v ∈ children T a, pathWeight T (k+1) v • d (k+1) v)
    (k : ℕ) (a : T.ι k) :
    d k a = ∑ v ∈ children T a, T.α k v • d (k+1) v := by
  rcases (pathWeight_nonneg T k a).eq_or_lt with hz | hp
  · have hz' : ∀ m v, pathWeight T m v = 0 → d m v = 0 := by
      intro m v h
      exact eq_zero_of_mem_responseSet_zero (h ▸ hmem m v)
    rw [hz' k a hz.symm, eq_comm]
    apply Finset.sum_eq_zero
    intro v hv
    have hpv : pathWeight T (k+1) v = 0 := by
      rw [pathWeight_succ, (mem_children T).mp hv, ← hz, zero_mul]
    rw [hz' _ _ hpv, smul_zero]
  · apply smul_right_injective X hp.ne'
    dsimp only
    rw [hadd k a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [pathWeight_succ, (mem_children T).mp hv, mul_smul]

/-- The weighted deficit estimate has no denominator, including on null paths. -/
theorem response_limit_deficit (hη : StrictMono η)
    (hlim : ∀ k v (g : X →L[ℝ] ℝ), Tendsto (fun j => g (Δ (η j) k v)) atTop
      (𝓝 (g (pathWeight T k v • d k v))))
    (f : ∀ n, T.ι (n+1) → X →L[ℝ] ℝ) (e : ∀ n, T.ι (n+1) → ℝ)
    (hdet : ∀ N n v, n+1 ≤ N → pathWeight T (n+1) v - 5 * e n v ≤ f n v (Δ N (n+1) v))
    (n : ℕ) (v : T.ι (n+1)) :
    pathWeight T (n+1) v * (1 - f n v (d (n+1) v)) ≤ 5 * e n v := by
  have h : pathWeight T (n+1) v - 5 * e n v ≤
      f n v (pathWeight T (n+1) v • d (n+1) v) := by
    apply ge_of_tendsto (hlim (n+1) v (f n v))
    filter_upwards [hη.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with j hj
    exact hdet _ _ _ hj
  rw [map_smul, smul_eq_mul] at h
  rw [mul_sub, mul_one]
  exact sub_le_comm.mp h

end Tree

/-- The finite root responses yield the exact convex tree and the vanishing
level deficit. The hypotheses require detection only at nonroot vertices. -/
theorem exists_limitTree_of_responses (hK : K.Nonempty) (hsep : IsSeparable K)
    (hw : WeaklyCompact K) (T : FiniteLevelTree) (Δ : ℕ → ∀ k, T.ι k → X)
    (f : ∀ n, T.ι (n+1) → X →L[ℝ] ℝ) (e : ∀ n, T.ι (n+1) → ℝ)
    (hmem : ∀ N k v, k ≤ N → Δ N k v ∈ K - K)
    (hnorm : ∀ N k v, k ≤ N → ‖Δ N k v‖ ≤ pathWeight T k v)
    (hsum : ∀ N k a, k < N → Δ N k a = ∑ v ∈ children T a, Δ N (k+1) v)
    (hdet : ∀ N n v, n+1 ≤ N → pathWeight T (n+1) v - 5 * e n v ≤ f n v (Δ N (n+1) v))
    (hf : ∀ n v, ‖f n v‖ ≤ 1) (he : Tendsto (fun n => ∑ v, e n v) atTop (𝓝 0)) :
    ∃ d : ∀ n, T.ι n → X, (∀ n v, d n v ∈ differenceSpan K) ∧ (∀ n v, ‖d n v‖ ≤ 1) ∧
      (∀ n a, d n a = ∑ v ∈ children T a, T.α n v • d (n+1) v) ∧
      Tendsto (weightedDeficit T d f) atTop (𝓝 0) := by
  obtain ⟨d, η, hη, hd, hlim⟩ :=
    exists_weightedResponse_subseq T Δ hK hsep hw hmem hnorm
  have hb : ∀ n v, d n v ∈ differenceBall K :=
    fun n v => responseSet_subset_differenceBall K _ (hd n v)
  have hd' : ∀ n v, ‖d n v‖ ≤ 1 := fun n v => (hb n v).2
  refine ⟨d, fun n v => (hb n v).1, hd',
    response_limit_convex T d hd (weightedResponse_limit_add T Δ d hη hlim hsum), ?_⟩
  refine tendsto_weightedDeficit_of_budget T d f e (fun n v => ?_) he
  exact ⟨deficitTerm_nonneg T d f hd' hf n v, response_limit_deficit T Δ d hη hlim f e hdet n v⟩

end MathlibAnnex.Nonexpansive

end
