/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proof for the weakly compact case of Bruck (1974), Theorem 1.
DOI 10.2140/pjm.1974.53.59. See also the FPP article v1, §8.3.
-/
import MathlibAnnex.Analysis.Nonexpansive.WeakSelfMap
import MathlibAnnex.Analysis.Nonexpansive.WeakReduction
import MathlibAnnex.Analysis.Nonexpansive.GeneratedMaps

/-!
# Orbits of maps fixing a subset pointwise

For Bruck's nonexpansive retraction argument (Pacific J. Math. 53 (1974),
Theorem 1), the space of maps carries pointwise weak convergence. The argument
requires no weak continuity of the maps or weak closedness of their fixed point sets.
-/

open Set
namespace MathlibAnnex.Nonexpansive

open WeakSelfMap

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}

/-- The nonexpansive maps fixing a prescribed subset pointwise form a compact
set in the topology of pointwise weak convergence. -/
theorem isCompact_fixingMaps (hw : WeaklyCompact C) (H : Set C) :
    IsCompact {g : WeakSelfMap C | LipschitzWith 1 (toNorm g) ∧
      ∀ y ∈ H, toNorm g y = y} := by
  let : CompactSpace (WeakCarrier C) := hw.compactSpace
  let : T2Space (WeakCarrier C) := weakCarrierT2Space C
  apply IsClosed.isCompact
  refine IsClosed.inter (s₁ := {g : WeakSelfMap C | LipschitzWith 1 (toNorm g)})
    (s₂ := {g : WeakSelfMap C | ∀ y ∈ H, toNorm g y = y}) ?_ ?_
  · have hdist (x y : C) :
        IsClosed {g : WeakSelfMap C | dist (toNorm g x) (toNorm g y) ≤ dist x y} := by
      let f (g : WeakSelfMap C) : WeakSpace ℝ X := (g x).val - (g y).val
      have hf : Continuous f := (continuous_subtype_val.comp (continuous_apply x)).sub
        (continuous_subtype_val.comp (continuous_apply y))
      have he : {g : WeakSelfMap C | dist (toNorm g x) (toNorm g y) ≤ dist x y} =
          f ⁻¹' ((toWeakSpace ℝ X) '' Metric.closedBall 0 (dist x y)) := by
        ext g
        rw [mem_ofPred_eq, mem_preimage, Subtype.dist_eq, dist_eq_norm]
        have heq : f g = toWeakSpace ℝ X ((toNorm g x : X) - (toNorm g y : X)) := by
          simp only [f, map_sub, toNorm, normToWeak_symm_val, LinearEquiv.apply_symm_apply]
        rw [heq, mem_image_iff_of_inverse (toWeakSpace ℝ X).symm_apply_apply
            (toWeakSpace ℝ X).apply_symm_apply, LinearEquiv.symm_apply_apply,
          Metric.mem_closedBall, dist_zero_right]
      rw [he]
      exact IsClosed.preimage hf (weaklyClosed_closedBall 0 (dist x y))
    have he : {g : WeakSelfMap C | LipschitzWith 1 (toNorm g)} =
        ⋂ x : C, ⋂ y : C, {g | dist (toNorm g x) (toNorm g y) ≤ dist x y} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h x y => by simpa using h.dist_le_mul x y, LipschitzWith.mk_one⟩
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter (hdist x)
  · have he : {g : WeakSelfMap C | ∀ y ∈ H, toNorm g y = y} =
        ⋂ y ∈ H, {g : WeakSelfMap C | g y = normToWeak C y} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter, toNorm, Equiv.symm_apply_eq]
    rw [he]
    exact isClosed_biInter fun y _ => isClosed_eq (continuous_apply y) continuous_const

/-- All possible values at one argument of a nonexpansive map fixing `H`. -/
def fixingOrbit (H : Set C) (x : C) : Set X :=
  {z | ∃ f : C → C, LipschitzWith 1 f ∧ (∀ y ∈ H, f y = y) ∧ (f x : X) = z}

omit [NormedSpace ℝ X] in
theorem fixingOrbit_subset (H : Set C) (x : C) : fixingOrbit H x ⊆ C := by
  rintro _ ⟨f, -, -, rfl⟩
  exact (f x).property

omit [NormedSpace ℝ X] in
theorem mem_fixingOrbit (H : Set C) (x : C) : (x : X) ∈ fixingOrbit H x :=
  ⟨id, LipschitzWith.id, fun _ _ => rfl, rfl⟩

theorem weaklyCompact_fixingOrbit (hw : WeaklyCompact C) (H : Set C) (x : C) :
    WeaklyCompact (fixingOrbit H x) := by
  have he : (toWeakSpace ℝ X) '' fixingOrbit H x =
      (fun g : WeakSelfMap C => (g x).val) ''
        {g : WeakSelfMap C | LipschitzWith 1 (toNorm g) ∧ ∀ y ∈ H, toNorm g y = y} := by
    ext z
    constructor
    · rintro ⟨_, ⟨f, hf, hfix, rfl⟩, rfl⟩
      exact ⟨ofNorm f, by simp only [mem_ofPred_eq, toNorm_ofNorm]; exact ⟨hf, hfix⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hfix⟩, rfl⟩
      exact ⟨_, ⟨toNorm g, hg, hfix, rfl⟩, (toWeakSpace ℝ X).apply_symm_apply (g x).val⟩
  unfold WeaklyCompact
  rw [he]
  exact (isCompact_fixingMaps hw H).image (continuous_subtype_val.comp (continuous_apply x))

theorem convex_fixingOrbit (hcv : Convex ℝ C) (H : Set C) (x : C) :
    Convex ℝ (fixingOrbit H x) := by
  rintro _ ⟨f, hf, hfix, rfl⟩ _ ⟨g, hg, hgfix, rfl⟩ a b ha hb hab
  refine ⟨convexMix hcv f g a b ha hb hab,
    convexMix_nonexpansive hcv f g a b ha hb hab hf hg, ?_, rfl⟩
  intro y hy
  apply Subtype.ext
  rw [convexMix_val, hfix y hy, hgfix y hy, ← add_smul, hab, one_smul]

omit [NormedSpace ℝ X] in
/-- Invariance follows from composition, with no continuity in the weak topology. -/
theorem invariantSubset_fixingOrbit {H : Set C} (x : C) {f : C → C}
    (hf : LipschitzWith 1 f) (hfix : ∀ y ∈ H, f y = y) :
    InvariantSubset C f (fixingOrbit H x) := by
  rintro y ⟨g, hg, hgfix, hxy⟩
  refine ⟨f ∘ g, by simpa using hf.comp hg, ?_, ?_⟩
  · intro z hz
    rw [Function.comp_apply, hgfix z hz, hfix z hz]
  · rw [Function.comp_apply, show g x = y from Subtype.ext hxy]

end MathlibAnnex.Nonexpansive
