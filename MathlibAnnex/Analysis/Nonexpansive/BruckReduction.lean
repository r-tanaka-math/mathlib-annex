/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
-/
import MathlibAnnex.Analysis.Nonexpansive.SeparableInvariant

/-!
# Countable reduction for nonexpansive retractions

The reduction uses no minimality. In a closed convex set invariant under all
finite-family retractions we grow a separable subset and a countable set of
indices together. Residuals `dist (T i x) x` are uniformly 2-Lipschitz in `x`.
Witnesses for large residuals on dense sets detect every failure to be fixed,
even for indices outside the chosen countable set. This gives an alternative
to the minimal orbit step in Bruck's argument.
-/

open Set TopologicalSpace
namespace MathlibAnnex.Nonexpansive

universe u v
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C : Set X} {ι : Type v}

omit [NormedSpace ℝ X] in
/-- On a separable set, select countably many indices testing all displacements.
A test need not attain the supremum over the family. -/
private theorem exists_countable_residual_tests (T : ι → C → C)
    (hT : ∀ i, LipschitzWith 1 (T i)) {D : Set C} (hD : IsSeparable D) :
    ∃ J : Set ι, J.Countable ∧ ∀ x : C, (∀ j ∈ J, T j x = x) →
      ∀ i, ∀ z ∈ D, dist (T i z) z ≤ 2 * dist z x := by
  obtain ⟨s, hs, hsub⟩ := hD
  let := hs.to_subtype
  let A := {p : s × ℚ // ∃ i, (p.2 : ℝ) < dist (T i p.1) p.1}
  choose w hw using (fun p : A => p.property)
  refine ⟨Set.range w, countable_range w, ?_⟩
  intro x hfix i
  have hclosed : IsClosed {z : C | dist (T i z) z ≤ 2 * dist z x} :=
    isClosed_le ((hT i).continuous.dist continuous_id)
      (continuous_const.mul (continuous_id.dist continuous_const))
  refine hsub.trans ?_
  apply closure_minimal _ hclosed
  intro y hy
  change dist (T i y) y ≤ 2 * dist y x
  by_contra! h
  obtain ⟨q, hq, hqy⟩ := exists_rat_btwn h
  let p : A := ⟨(⟨y, hy⟩, q), i, hqy⟩
  have htest : (q : ℝ) < dist (T (w p) y) y := hw p
  have hl : dist (T (w p) y) (T (w p) x) ≤ dist y x := by
    simpa using (hT (w p)).dist_le_mul y x
  rw [hfix (w p) (mem_range_self p)] at hl
  have := dist_triangle (T (w p) y) x y
  rw [dist_comm x y] at this
  linarith

/-- Extend a separable stage by applying all the finite retractions already indexed. -/
private theorem exists_separable_retraction_stage (r : Finset ι → C → C)
    (hr : ∀ F, LipschitzWith 1 (r F))
    {K : Set X} (hconv : Convex ℝ K) (hinv : ∀ F, InvariantSubset C (r F) K)
    {D : Set X} (hsub : D ⊆ K) (hsep : IsSeparable D) {J : Set ι} (hc : J.Countable) :
    ∃ E : Set X, E ⊆ K ∧ IsSeparable E ∧ Convex ℝ E ∧ D ⊆ E ∧
      ∀ F : Finset ι, (↑F : Set ι) ⊆ J → ∀ y : C, (y : X) ∈ D → (r F y : X) ∈ E := by
  let S : Set (Finset ι) := {F | (↑F : Set ι) ⊆ J}
  have hs : S.Countable :=
    by
      apply ((countable_ofPred_finite_subset hc).preimage Finset.coe_injective).mono
      intro F h
      exact And.intro F.finite_toSet h
  let := hs.to_subtype
  let P := (Subtype.val : C → X) ⁻¹' D
  let B (F : S) := (fun y : C => (r F y : X)) '' P
  let U := D ∪ ⋃ F : S, B F
  have hU : IsSeparable U := by
    have hp : IsSeparable P := Topology.IsEmbedding.subtypeVal.isSeparable_preimage hsep
    exact hsep.union (IsSeparable.iUnion fun F =>
      hp.image (continuous_subtype_val.comp (hr F).continuous))
  have hUK : U ⊆ K := by
    rintro z (hz | hz)
    · exact hsub hz
    obtain ⟨F, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact hinv F y (hsub hy)
  refine ⟨convexHull ℝ U, convexHull_min hUK hconv, ?_, convex_convexHull ℝ U,
    fun _ h => subset_convexHull ℝ U (Or.inl h), ?_⟩
  · exact (hU.span (R := ℝ)).mono
      (convexHull_min Submodule.subset_span (Submodule.span ℝ U).convex)
  · intro F hF y hy
    exact subset_convexHull ℝ U (Or.inr (mem_iUnion.mpr ⟨⟨F, hF⟩, y, hy, rfl⟩))

/-- Reduce an arbitrary family to countably many tests, preserving all finite-family
retractions over those tests. The point found on this smaller set will satisfy
the entire family. -/
theorem exists_countable_fixedPoint_tests (T : ι → C → C)
    (hT : ∀ i, LipschitzWith 1 (T i)) (r : Finset ι → C → C)
    (hr : ∀ F, LipschitzWith 1 (r F)) {K : Set X} (hsub : K ⊆ C)
    (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hinv : ∀ F, InvariantSubset C (r F) K) :
    ∃ (L : Set X) (J : Set ι), L ⊆ K ∧ L.Nonempty ∧ IsClosed L ∧ Convex ℝ L ∧
      J.Countable ∧ (∀ F : Finset ι, (↑F : Set ι) ⊆ J → InvariantSubset C (r F) L) ∧
      ∀ x : C, (x : X) ∈ L → (∀ j ∈ J, T j x = x) → ∀ i, T i x = x := by
  classical
  obtain ⟨a, ha⟩ := hne
  let A := {p : Set X × Set ι // p.1 ⊆ K ∧ IsSeparable p.1 ∧ Convex ℝ p.1 ∧
    p.2.Countable}
  let D (p : A) := p.val.1
  let J (p : A) := p.val.2
  let a₀ : A := ⟨({a}, ∅), singleton_subset_iff.mpr ha, (countable_singleton a).isSeparable,
    convex_singleton a, countable_empty⟩
  have hstep (p : A) : ∃ q : A, D p ⊆ D q ∧ J p ⊆ J q ∧
      (∀ F : Finset ι, (↑F : Set ι) ⊆ J p → ∀ y : C, (y : X) ∈ D p → (r F y : X) ∈ D q) ∧
      ∀ x : C, (∀ j ∈ J q, T j x = x) → ∀ i, ∀ z : C, (z : X) ∈ D p →
        dist (T i z) z ≤ 2 * dist z x := by
    obtain ⟨E, hEK, hsep, hconv, hDE, he⟩ :=
      exists_separable_retraction_stage r hr hcv hinv p.property.1 p.property.2.1
        p.property.2.2.2
    have hp : IsSeparable ((Subtype.val : C → X) ⁻¹' D p) :=
      Topology.IsEmbedding.subtypeVal.isSeparable_preimage p.property.2.1
    obtain ⟨I, hIc, htest⟩ := exists_countable_residual_tests T hT hp
    refine ⟨⟨(E, J p ∪ I), hEK, hsep, hconv, p.property.2.2.2.union hIc⟩,
      hDE, subset_union_left, he, ?_⟩
    exact fun x hx => htest x (fun j hj => hx j (Or.inr hj))
  choose nextStage hnext using hstep
  let b : ℕ → A := Nat.rec a₀ (fun _ p => nextStage p)
  have hm : Monotone (fun n => D (b n)) :=
    monotone_nat_of_le_succ (fun n => (hnext (b n)).1)
  have hj : Monotone (fun n => J (b n)) :=
    monotone_nat_of_le_succ (fun n => (hnext (b n)).2.1)
  let U := ⋃ n, D (b n)
  let I := ⋃ n, J (b n)
  let P := (Subtype.val : C → X) ⁻¹' U
  have hu : U ⊆ K := iUnion_subset fun n => (b n).property.1
  have hpre {x : C} (hx : (x : X) ∈ closure U) : x ∈ closure P := by
    have he : (Subtype.val : C → X) '' P = U :=
      Subset.antisymm (image_preimage_subset _ _) (fun y hy => ⟨⟨y, hsub (hu hy)⟩, hy, rfl⟩)
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, he]
    exact hx
  have hc : Convex ℝ U :=
    hm.directed_le.convex_iUnion (fun {n} => (b n).property.2.2.1)
  refine ⟨closure U, I, closure_minimal hu hcl,
    ⟨a, subset_closure (mem_iUnion.mpr ⟨0, show a ∈ ({a} : Set X) from rfl⟩)⟩,
    isClosed_closure, hc.closure, countable_iUnion (fun n => (b n).property.2.2.2), ?_, ?_⟩
  · intro F hF x hx
    obtain ⟨m, hmF⟩ := hj.directed_le.exists_mem_subset_of_finset_subset_biUnion hF
    have hmap : MapsTo (fun z : C => (r F z : X)) P U := by
      intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show (z : X) ∈ U from hz)
      exact mem_iUnion.mpr ⟨max m n + 1, (hnext (b (max m n))).2.2.1 F
        (hmF.trans (hj (le_max_left m n))) z (hm (le_max_right m n) hn)⟩
    exact hmap.closure (continuous_subtype_val.comp (hr F).continuous) (hpre hx)
  · intro x hx hfix i
    have hclosed : IsClosed {z : C | dist (T i z) z ≤ 2 * dist z x} :=
      isClosed_le ((hT i).continuous.dist continuous_id)
        (continuous_const.mul (continuous_id.dist continuous_const))
    have hs : P ⊆ {z : C | dist (T i z) z ≤ 2 * dist z x} := by
      intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show (z : X) ∈ U from hz)
      exact (hnext (b n)).2.2.2 x
        (fun j h => hfix j (mem_iUnion.mpr ⟨n+1, h⟩)) i z hn
    have hdist : dist (T i x) x ≤ 2 * dist x x := closure_minimal hs hclosed (hpre hx)
    simpa using hdist

/-- An increasing exhaustion works also when there are no tests. -/
theorem exists_monotone_finset_cover {J : Set ι} (hJ : J.Countable) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ n, (↑(F n) : Set ι) ⊆ J) ∧
      ∀ i ∈ J, ∃ n, i ∈ F n := by
  classical
  rcases J.eq_empty_or_nonempty with h | h
  · subst J
    exact ⟨fun _ => ∅, monotone_const, by simp, by simp⟩
  obtain ⟨f, rfl⟩ := hJ.exists_eq_range h
  refine ⟨fun n => (Finset.range n).image f, ?_, ?_, ?_⟩
  · exact fun _ _ h => Finset.image_subset_image (Finset.range_mono h)
  · intro n i hi
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hi
    exact mem_range_self m
  · rintro _ ⟨n, rfl⟩
    exact ⟨n+1, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩⟩

end MathlibAnnex.Nonexpansive
