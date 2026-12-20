/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.EnvelopingEquivalence
import MathlibAnnex.Analysis.InnerProductSpace.MonotoneWeakOperator
import MathlibAnnex.Analysis.VonNeumannAlgebra.MonotoneConvergence

/-!
# Actual bidual limits of bounded monotone original nets

The universal representation turns a bounded monotone positive original
net into a bounded monotone operator net. Its strong limit lies in the
actual enveloping von Neumann algebra because that algebra is its WOT
closure. The fixed weak-star/WOT homeomorphism then gives a literal Banach
bidual limit. No sequential replacement or new monotone-completion carrier
is introduced.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped CStarAlgebra
noncomputable section

open Filter Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- Actual canonical weak-star limits preserve positivity. -/
theorem nonneg_bidualEnvelopingEquiv_of_nonneg_weakStarCanonical
    (x : ι → A) (hpos : ∀ i, 0 ≤ x i)
    (F : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual F))) :
    0 ≤ bidualEnvelopingEquiv (A := A) F := by
  let pi := universalRepresentation (A := A)
  have hw : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (pi (x i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi F))) := by
    have ht := (extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim
    change Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (extension pi
      (NormedSpace.inclusionInDoubleDual ℂ A (x i)))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi F))) at ht
    simpa only [extension_canonical] using ht
  change (0 : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A) ≤ (bidualEnvelopingEquiv (A := A) F).val
  rw [bidualEnvelopingEquiv_apply_coe]
  apply ContinuousLinearMap.nonneg_of_tendsto_wot hw
  exact Eventually.of_forall fun i => by
    simpa only [map_zero] using (OrderHomClass.mono pi) (hpos i)

universe w w'

-- Transport in a subtype with its induced topology. Keep this argument
-- independent of both implementations of the double dual.
private theorem tendsto_of_subtype_homeomorph_symm
    {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → Prop}
    (e : X ≃ₜ Subtype p) (x : ι → X) (g : ι → Subtype p)
    (z : Subtype p) (w : X)
    (hg : Tendsto (fun i => (g i).val) atTop (𝓝 z.val))
    (hval : ∀ i, e.symm (g i) = x i) (hlim : e.symm z = w) :
    Tendsto x atTop (𝓝 w) := by
  have hsub : Tendsto g atTop (𝓝 z) := tendsto_subtype_rng.mpr hg
  have h : Tendsto (fun i => e.symm (g i)) atTop (𝓝 (e.symm z)) :=
    e.symm.continuous.continuousAt.tendsto.comp hsub
  rw [show (fun i => e.symm (g i)) = x from funext hval, hlim] at h
  exact h

-- These are the points of the existing WOT subtype, with its actual
-- membership proofs. No norm topology on the envelope is used here.
private def envelopingWOTPoint
    (T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A)
    (hT : T ∈ envelopingVonNeumannAlgebra (A := A)) :
    {S : UniversalHilbertSpace A →WOT[ℂ] UniversalHilbertSpace A //
      S.toCLM ∈ envelopingVonNeumannAlgebra (A := A)} :=
  ⟨ContinuousLinearMapWOT.ofCLM T, hT⟩

private def canonicalWOTPoint (a : A) :
    {S : UniversalHilbertSpace A →WOT[ℂ] UniversalHilbertSpace A //
      S.toCLM ∈ envelopingVonNeumannAlgebra (A := A)} :=
  envelopingWOTPoint (A := A) (universalRepresentation (A := A) a)
    (universalRepresentation_mem_envelopingVonNeumannAlgebra a)

private theorem bidualEnvelopingWeakStarEquiv_canonical_point (a : A) :
    bidualEnvelopingWeakStarEquiv (A := A) (StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A a)) = canonicalWOTPoint a := by
  let F : StrongDual ℂ (StrongDual ℂ A) := NormedSpace.inclusionInDoubleDual ℂ A a
  let W := bidualEnvelopingWeakStarEquiv (A := A) (StrongDual.toWeakDual F)
  have h : W.val.toCLM = universalRepresentation (A := A) a :=
    (bidualEnvelopingWeakStarEquiv_apply (A := A) (StrongDual.toWeakDual F)).trans
      ((bidualEnvelopingEquiv_apply_coe (A := A) F).trans
        (extension_canonical (universalRepresentation (A := A)) a))
  apply Subtype.ext
  change W.val = ContinuousLinearMapWOT.ofCLM (universalRepresentation (A := A) a)
  exact (ContinuousLinearMapWOT.ofCLM_toCLM W.val).symm.trans
    (congrArg (fun T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A =>
      ContinuousLinearMapWOT.ofCLM T) h)

private theorem bidualEnvelopingWeakStarEquiv_symm_canonical_point (a : A) :
    (bidualEnvelopingWeakStarEquiv (A := A)).symm (canonicalWOTPoint a) =
      StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a) := by
  let e := bidualEnvelopingWeakStarEquiv (A := A)
  exact (congrArg e.symm (bidualEnvelopingWeakStarEquiv_canonical_point a).symm).trans
    (e.symm_apply_apply _)

private theorem bidualEnvelopingWeakStarEquiv_symm_enveloping_point
    (T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A)
    (hT : T ∈ envelopingVonNeumannAlgebra (A := A)) :
    (bidualEnvelopingWeakStarEquiv (A := A)).symm (envelopingWOTPoint (A := A) T hT) =
      StrongDual.toWeakDual ((bidualEnvelopingEquiv (A := A)).symm ⟨T, hT⟩) := by
  apply WeakDual.toStrongDual.injective
  exact bidualEnvelopingWeakStarEquiv_symm_apply (A := A) (envelopingWOTPoint (A := A) T hT)

private theorem tendsto_weakStarCanonical_of_tendsto_universal_wot
    (x : ι → A) (T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A)
    (hT : T ∈ envelopingVonNeumannAlgebra (A := A))
    (hw : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM
      (universalRepresentation (A := A) (x i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T))) :
    Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual ((bidualEnvelopingEquiv (A := A)).symm ⟨T, hT⟩))) :=
  tendsto_of_subtype_homeomorph_symm (bidualEnvelopingWeakStarEquiv (A := A))
    (fun i => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A (x i)))
    (fun i => canonicalWOTPoint (x i)) (envelopingWOTPoint (A := A) T hT)
    (StrongDual.toWeakDual ((bidualEnvelopingEquiv (A := A)).symm ⟨T, hT⟩)) hw
    (fun i => bidualEnvelopingWeakStarEquiv_symm_canonical_point (x i))
    (bidualEnvelopingWeakStarEquiv_symm_enveloping_point (A := A) T hT)

-- Transport the estimates before specializing to the universal Hilbert
-- space. This avoids computing with the implementation of the GNS sum.
private theorem monotone_nonneg_bounded_image
    {B : Type w} [Norm B] [Zero B] [Preorder B]
    (f : A → B) (hf : Monotone f) (hf0 : f 0 = 0) (hfN : ∀ a, ‖f a‖ = ‖a‖)
    (x : ι → A) (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i)
    (hbounded : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) :
    Monotone (fun i => f (x i)) ∧ (∀ i, 0 ≤ f (x i)) ∧
      ∃ C : ℝ, ∀ i, ‖f (x i)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨hf.comp hx, ?_, C, fun i => le_trans (le_of_eq (hfN (x i))) (hC i)⟩
  intro i
  rw [← hf0]
  exact hf (hpos i)

private theorem exists_strongLimit_universalRepresentation_of_monotone
    (x : ι → A) (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i)
    (hbounded : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) :
    ∃ T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A,
      ContinuousLinearMap.StronglyConverges
        (fun i => universalRepresentation (A := A) (x i)) atTop T := by
  let pi := universalRepresentation (A := A)
  have hmap := monotone_nonneg_bounded_image (A := A) (ι := ι)
    (B := UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A)
    pi (OrderHomClass.mono pi) (map_zero pi) (norm_universalRepresentation (A := A))
    x hx hpos hbounded
  obtain ⟨T, _, _, hT⟩ :=
    ContinuousLinearMap.exists_isLUB_stronglyConverges_of_monotone
      (fun i => pi (x i)) hmap.1 hmap.2.1 hmap.2.2
  exact ⟨T, hT⟩

private theorem mem_enveloping_of_tendsto_universal_wot
    (x : ι → A) (T : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A)
    (hw : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM
      (universalRepresentation (A := A) (x i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T))) :
    T ∈ envelopingVonNeumannAlgebra (A := A) := by
  apply (mem_envelopingVonNeumannAlgebra_iff_mem_wotClosure (A := A) T).mpr
  apply isClosed_closure.mem_of_tendsto hw
  exact Eventually.of_forall fun i => subset_closure
    ⟨universalRepresentation (A := A) (x i), ⟨x i, rfl⟩, rfl⟩

private theorem exists_weakStarCanonical_of_monotone
    (x : ι → A) (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i)
    (hbounded : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) :
    ∃ F : StrongDual ℂ (StrongDual ℂ A),
      Tendsto (fun i => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
        (𝓝 (StrongDual.toWeakDual F)) := by
  obtain ⟨T, hstrong⟩ :=
    exists_strongLimit_universalRepresentation_of_monotone x hx hpos hbounded
  have hw : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM
      (universalRepresentation (A := A) (x i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := hstrong.tendsto_wot
  have hT := mem_enveloping_of_tendsto_universal_wot x T hw
  exact ⟨(bidualEnvelopingEquiv (A := A)).symm ⟨T, hT⟩,
    tendsto_weakStarCanonical_of_tendsto_universal_wot x T hT hw⟩

-- Keep positivity of the same witness separate from its construction.
private theorem exists_with_property_of_exists {X : Type w} (P L : X → Prop)
    (h : ∀ x, L x → P x) (hl : ∃ x, L x) : ∃ x, P x ∧ L x := by
  obtain ⟨x, hx⟩ := hl
  exact ⟨x, h x hx, hx⟩

/-- A norm-bounded positive increasing net in the original algebra has
its actual positive weak-star limit in the literal Banach bidual. -/
theorem exists_weakStarCanonical_limit_of_monotone_of_nonneg_of_norm_bounded
    (x : ι → A) (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i)
    (hbounded : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) :
    ∃ F : StrongDual ℂ (StrongDual ℂ A),
      0 ≤ bidualEnvelopingEquiv (A := A) F ∧
      Tendsto (fun i => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
        (𝓝 (StrongDual.toWeakDual F)) := by
  exact exists_with_property_of_exists (X := StrongDual ℂ (StrongDual ℂ A))
    (fun F : StrongDual ℂ (StrongDual ℂ A) => 0 ≤ bidualEnvelopingEquiv (A := A) F)
    (fun F => Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop (𝓝 (StrongDual.toWeakDual F)))
    (nonneg_bidualEnvelopingEquiv_of_nonneg_weakStarCanonical x hpos)
    (exists_weakStarCanonical_of_monotone x hx hpos hbounded)

private theorem tendsto_weakStarCanonical_of_const_sub (x : ι → A) (z : A)
    (G : StrongDual ℂ (StrongDual ℂ A))
    (hG : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (z - x i))) atTop
      (𝓝 (StrongDual.toWeakDual G))) :
    Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A z - G))) := by
  have hz : Tendsto (fun _ : ι => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A z)) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A z))) :=
    tendsto_const_nhds
  have h : Tendsto (fun i => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A z) -
      StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A (z - x i))) atTop
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A z) -
        StrongDual.toWeakDual G)) := hz.sub hG
  simpa only [map_sub, sub_sub_cancel] using! h

private theorem exists_weakStarCanonical_of_antitone
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (z : A) (hz : ∀ i, x i ≤ z) :
    ∃ F : StrongDual ℂ (StrongDual ℂ A),
      Tendsto (fun i => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
        (𝓝 (StrongDual.toWeakDual F)) := by
  have hm : Monotone (fun i => z - x i) := fun _ _ h => sub_le_sub_left (hx h) z
  have hp : ∀ i, 0 ≤ z - x i := fun i => sub_nonneg.mpr (hz i)
  have hb : ∀ i, ‖z - x i‖ ≤ ‖z‖ := fun i =>
    _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self z (hpos i)) (hp i)
  obtain ⟨G, hG⟩ :=
    exists_weakStarCanonical_of_monotone (fun i => z - x i) hm hp ⟨‖z‖, hb⟩
  exact ⟨NormedSpace.inclusionInDoubleDual ℂ A z - G,
    tendsto_weakStarCanonical_of_const_sub x z G hG⟩

/-- A positive decreasing net bounded above by one actual original
element has an actual positive weak-star bidual limit. -/
theorem exists_weakStarCanonical_limit_of_antitone_of_nonneg_of_le
    (x : ι → A) (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i)
    (z : A) (hz : ∀ i, x i ≤ z) :
    ∃ F : StrongDual ℂ (StrongDual ℂ A),
      0 ≤ bidualEnvelopingEquiv (A := A) F ∧
      Tendsto (fun i => StrongDual.toWeakDual
        (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
        (𝓝 (StrongDual.toWeakDual F)) := by
  exact exists_with_property_of_exists (X := StrongDual ℂ (StrongDual ℂ A))
    (fun F : StrongDual ℂ (StrongDual ℂ A) => 0 ≤ bidualEnvelopingEquiv (A := A) F)
    (fun F => Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop (𝓝 (StrongDual.toWeakDual F)))
    (nonneg_bidualEnvelopingEquiv_of_nonneg_weakStarCanonical x hpos)
    (exists_weakStarCanonical_of_antitone x hx hpos z hz)

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
