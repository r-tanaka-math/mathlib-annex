/-
Derived in part from openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a
Original files in lean/OAI/Analysis/Nonexpansive/
  MinimalInvariant.lean, lines 53–123
  ScalarNormalization.lean, lines 124–145
  Reduction.lean, lines 29–49
Apache-2.0, see LICENSES/OPENAI_MATH_APACHE_2_0.txt and
LICENSES/OPENAI_MATH_LEAN_APACHE_2_0.txt.
Modified for MathlibAnnex. Use weak compactness of the original domain and its
scalar images in the reduction. Derive norm closedness and boundedness, and
omit the separate hypothesis on the unit ball of the difference span.
Updated declaration names and their uses in MathlibAnnex.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakNormalizedData
import MathlibAnnex.Analysis.Nonexpansive.MinimalInvariant
import MathlibAnnex.Analysis.Nonexpansive.ScalarNormalization
import MathlibAnnex.Analysis.Nonexpansive.WeakMetric
import MathlibAnnex.Analysis.Nonexpansive.DenseDifferences
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Reduction on a weakly compact convex domain

This implements the reduction of the FPP note, §2.3, in the original ambient space.
The normalization uses just the positive homothety of ratio `1 / diam K₀`. Translating
by `-a₀ / diam K₀` as in (2.4) leaves all point differences unchanged. We only
need differences in the closed span, so membership of the points themselves in
that span is unnecessary.
-/

noncomputable section

open Set Metric NormedSpace TopologicalSpace
open scoped Pointwise

namespace MathlibAnnex.Nonexpansive

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace WeaklyCompact

variable {C : Set X}

/-- Pull back the compact image along the continuous injection into the weak space. -/
theorem isClosed (hC : WeaklyCompact C) : IsClosed C := by
  let : T2Space (WeakSpace ℝ X) := weakSpaceT2Space
  change IsCompact ((toWeakSpace ℝ X) '' C) at hC
  have hcont : Continuous (toWeakSpace ℝ X) := (toWeakSpaceCLM ℝ X).continuous
  have h := hC.isClosed.preimage hcont
  rwa [Set.preimage_image_eq C (toWeakSpace ℝ X).injective] at h

/-- Uniform boundedness on the continuous dual gives a bound in the original norm. -/
theorem isBounded (hC : WeaklyCompact C) : Bornology.IsBounded C := by
  change IsCompact ((toWeakSpace ℝ X) '' C) at hC
  have hpt : ∀ f : StrongDual ℝ X, ∃ R : ℝ, ∀ x : C, ‖f x‖ ≤ R := by
    intro f
    have hf : Continuous (fun z : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hC.image hf).isBounded
    exact ⟨R, fun x => hR _ ⟨toWeakSpace ℝ X x, ⟨x, x.property, rfl⟩, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun x : C => inclusionInDoubleDual ℝ X x) hpt
  refine isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx => ?_⟩
  rw [← (inclusionInDoubleDualLi (E := X) ℝ).norm_map x]
  exact hM ⟨x, hx⟩

/-- A norm-closed convex subset inherits weak compactness from its parent. -/
theorem of_isClosed_convex_subset (hC : WeaklyCompact C) {s : Set X}
    (hs : IsClosed s) (hv : Convex ℝ s) (hsub : s ⊆ C) : WeaklyCompact s :=
  IsCompact.of_isClosed_subset hC (isClosed_toWeakSpace_image_of_closed_convex hs hv)
    (Set.image_mono hsub)

/-- A scalar homothety is continuous on the weak carrier. -/
theorem smul (hC : WeaklyCompact C) (c : ℝ) : WeaklyCompact (c • C) := by
  change IsCompact ((toWeakSpace ℝ X) '' ((fun x : X => c • x) '' C))
  rw [Set.image_image]
  have h := IsCompact.image (s := (toWeakSpace ℝ X) '' C) hC
    (continuous_const.smul continuous_id :
      Continuous (fun z : WeakSpace ℝ X => c • z))
  rw [Set.image_image] at h
  exact h

end WeaklyCompact

/-- A counterexample on a weakly compact domain has a norm-separable minimal
invariant subset. Invariance of a chain intersection is checked pointwise. -/
theorem exists_minimalInvariantData_of_weaklyCompact
    {C : Set X} (hne : C.Nonempty) (hC : WeaklyCompact C) (hconvex : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) (hno : ∀ x : C, F x ≠ x) :
    ∃ D : MinimalInvariantData (X := X), D.carrier ⊆ C := by
  classical
  obtain ⟨S, hSC, hSne, hSclosed, hSbounded, hSconvex, hSsep, hSinv⟩ :=
    exists_separable_invariant_subset hne hC.isClosed hC.isBounded hconvex F hF
  let family : Set (Set X) := {s | s ⊆ S ∧ s.Nonempty ∧ IsClosed s ∧
    Convex ℝ s ∧ InvariantSubset C F s}
  have hSmem : S ∈ family :=
    ⟨Subset.rfl, hSne, hSclosed, hSconvex, hSinv⟩
  have lower : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ family, ∀ s ∈ c, lb ⊆ s := by
    intro c hcf hc hcn
    obtain ⟨s₀, hs₀⟩ := hcn
    have hinterS : ⋂₀ c ⊆ S :=
      (Set.sInter_subset_of_mem hs₀).trans (hcf hs₀).1
    have hinterne : (⋂₀ c).Nonempty := by
      apply nonempty_sInter_of_weaklyCompact_chain ⟨s₀, hs₀⟩ hc
      · intro s hs
        exact hC.of_isClosed_convex_subset (hcf hs).2.2.1 (hcf hs).2.2.2.1
          ((hcf hs).1.trans hSC)
      · intro s hs
        exact weaklyClosed_of_closed_convex (hcf hs).2.2.1 (hcf hs).2.2.2.1
      · intro s hs
        exact (hcf hs).2.1
    refine ⟨⋂₀ c, ⟨hinterS, hinterne, ?_, ?_, ?_⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩
    · exact isClosed_sInter fun s hs => (hcf hs).2.2.1
    · exact convex_sInter fun s hs => (hcf hs).2.2.2.1
    · intro x hx
      apply Set.mem_sInter.mpr
      intro s hs
      exact (hcf hs).2.2.2.2 x (Set.mem_sInter.mp hx s hs)
  obtain ⟨K, hKS, hKmin⟩ := zorn_superset_nonempty family lower S hSmem
  have hK := hKmin.prop
  have hKC : K ⊆ C := hKS.trans hSC
  let T : K → K := fun x =>
    ⟨F ⟨x, hKC x.property⟩, hK.2.2.2.2 ⟨x, hKC x.property⟩ x.property⟩
  have hT : LipschitzWith 1 T := by
    intro x y
    exact hF ⟨x, hKC x.property⟩ ⟨y, hKC y.property⟩
  have hTno : ∀ x : K, T x ≠ x := by
    intro x hx
    apply hno ⟨x, hKC x.property⟩
    apply Subtype.ext
    exact congrArg (fun y : K => (y : X)) hx
  have hTmin : MinimalInvariant K T := by
    intro s hsK hsne hsclosed hsconvex hsinv
    apply hKmin.eq_of_subset
    · refine ⟨hsK.trans hKS, hsne, hsclosed, hsconvex, ?_⟩
      intro x hx
      have hxK : (x : X) ∈ K := hsK hx
      exact hsinv ⟨x, hxK⟩ hx
    · exact hsK
  refine ⟨{
    carrier := K
    nonempty := hK.2.1
    closed := hK.2.2.1
    bounded := hSbounded.subset hKS
    convex := hK.2.2.2.1
    separable := hSsep.mono hKS
    weak_compact := hC.of_isClosed_convex_subset hK.2.2.1 hK.2.2.2.1 hKC
    selfMap := T
    nonexpansive := hT
    no_fixed := hTno
    minimal := hTmin
  }, hKC⟩

namespace MinimalInvariantData

/-- All structural properties survive the actual scalar homothety. -/
def weakScaled (D : MinimalInvariantData (X := X))
    (c : ℝ) (hc : 0 < c) : MinimalInvariantData (X := X) where
  carrier := c • D.carrier
  nonempty := D.nonempty.image (fun x : X => c • x)
  closed := D.closed.smul_of_ne_zero hc.ne'
  bounded := D.bounded.smul₀ c
  convex := D.convex.smul c
  separable := D.separable.image (continuous_const.smul continuous_id)
  weak_compact := D.weak_compact.smul c
  selfMap := scaledMap D.carrier D.selfMap c hc.ne'
  nonexpansive := scaledMap_nonexpansive D.carrier D.selfMap D.nonexpansive c hc
  no_fixed := fun y h => D.no_fixed _ ((scaledMap_fixed_iff D.carrier D.selfMap c hc.ne' y).mp h)
  minimal := scaledMap_minimal D.carrier D.selfMap D.minimal c hc

/-- Diameter is exactly one after inverse-diameter scaling. -/
theorem weakScaled_inv_diam (D : MinimalInvariantData (X := X)) :
    Metric.diam (D.weakScaled (Metric.diam D.carrier)⁻¹ (inv_pos.mpr D.diam_pos)).carrier = 1 := by
  change Metric.diam ((Metric.diam D.carrier)⁻¹ • D.carrier) = 1
  rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr D.diam_pos),
    inv_mul_cancel₀ D.diam_pos.ne']

end MinimalInvariantData

/-- The normalized data in the same ambient space follow from a fixed-point-free
nonexpansive map on a nonempty weakly compact convex set. -/
theorem exists_weakNormalizedData_of_counterexample
    {C : Set X} (hne : C.Nonempty) (hC : WeaklyCompact C) (hconvex : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) (hno : ∀ x : C, F x ≠ x) :
    Nonempty (WeakNormalizedData (X := X)) := by
  classical
  obtain ⟨D, _hDC⟩ := exists_minimalInvariantData_of_weaklyCompact hne hC hconvex F hF hno
  let E := D.weakScaled (Metric.diam D.carrier)⁻¹ (inv_pos.mpr D.diam_pos)
  let : Nonempty E.carrier := E.nonempty.to_subtype
  let : SeparableSpace E.carrier := E.separable.separableSpace
  obtain ⟨z, hz⟩ := exists_dense_seq E.carrier
  exact ⟨{
    toMinimalInvariantData := E
    diam_one := D.weakScaled_inv_diam
    z := z
    dense_z := hz
    weak_metrizable := weakCarrier_metrizable E.separable E.weak_compact
  }⟩

/-- The pairwise differences of the chosen dense sequence generate the whole
closed difference span, as in (2.6). -/
theorem WeakNormalizedData.closure_span_pairwiseDifferences
    (D : WeakNormalizedData (X := X)) :
    (Submodule.span ℝ
      (Set.range (fun ij : ℕ × ℕ => (D.z ij.1 : X) - (D.z ij.2 : X)))).topologicalClosure =
      differenceSpan D.carrier :=
  closure_span_pairwiseDifferences_eq_differenceSpan D.z D.dense_z

end MathlibAnnex.Nonexpansive

end
