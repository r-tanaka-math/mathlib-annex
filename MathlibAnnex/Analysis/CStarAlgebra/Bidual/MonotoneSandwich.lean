/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.EnvelopingEquivalence
import MathlibAnnex.Analysis.CStarAlgebra.MonotoneWeakConvergence
import MathlibAnnex.Analysis.InnerProductSpace.MonotoneWeakOperator
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Norm approximation from actual monotone sandwiches

An increasing lower net and decreasing upper net consist of original
algebra elements and bound the specified operator in the actual envelope.
The difference of their actual bidual limits controls a simultaneous
norm approximation. The limits themselves need not belong to the
original algebra. This is the quantitative analytic step needed between
finite spectral upper/lower sums and an original-algebra sandwich value.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
open scoped CStarAlgebra
noncomputable section

open Filter Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]
variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- Every term of a monotone original net is below its specified actual
bidual weak-star limit. The comparison is in the actual envelope order. -/
theorem envelopingInclusion_le_of_monotone_weakStarCanonical
    (x : ι → A) (hx : Monotone x) (F : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual F))) (i : ι) :
    envelopingInclusion (A := A) (x i) ≤ bidualEnvelopingEquiv (A := A) F := by
  let pi := universalRepresentation (A := A)
  have hm : Monotone (fun j => pi (x j)) :=
    fun _ _ h => (OrderHomClass.mono pi) (hx h)
  have hw : Tendsto (fun j => ContinuousLinearMapWOT.ofCLM (pi (x j))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi F))) := by
    have ht := (extension_weakStar_wotContinuous pi).continuousAt.tendsto.comp hlim
    change Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (extension pi
      (NormedSpace.inclusionInDoubleDual ℂ A (x i)))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (extension pi F))) at ht
    simpa only [extension_canonical] using ht
  change pi (x i) ≤ (bidualEnvelopingEquiv (A := A) F).val
  rw [bidualEnvelopingEquiv_apply_coe]
  exact (ContinuousLinearMap.isLUB_of_tendsto_wot_of_monotone hm hw).1
    (Set.mem_range_self i)

/-- The corresponding upper bound for an antitone original net. -/
theorem le_envelopingInclusion_of_antitone_weakStarCanonical
    (x : ι → A) (hx : Antitone x) (F : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (x i))) atTop
      (𝓝 (StrongDual.toWeakDual F))) (i : ι) :
    bidualEnvelopingEquiv (A := A) F ≤ envelopingInclusion (A := A) (x i) := by
  have hm : Monotone (fun i => -x i) := fun _ _ h => neg_le_neg (hx h)
  have hw : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (-x i))) atTop
      (𝓝 (StrongDual.toWeakDual (-F))) := by
    simp only [map_neg]
    exact hlim.neg
  have hneg : bidualEnvelopingEquiv (A := A) (-F) = -bidualEnvelopingEquiv (A := A) F :=
    map_neg (bidualEnvelopingEquiv (A := A)).toLinearEquiv F
  simpa only [hneg, map_neg, neg_le_neg_iff] using
    envelopingInclusion_le_of_monotone_weakStarCanonical (fun i => -x i) hm (-F) hw i

-- Work in the original algebra until the order comparison is required.
-- In particular no operator instance is involved in the weak-star subtraction.
private theorem eventually_norm_upper_sub_lower_lt
    (lower upper : ι → A) (hlower : Monotone lower) (hupper : Antitone upper)
    (L U : StrongDual ℂ (StrongDual ℂ A))
    (hL : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (lower i))) atTop
      (𝓝 (StrongDual.toWeakDual L)))
    (hU : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (upper i))) atTop
      (𝓝 (StrongDual.toWeakDual U)))
    {r : ℝ} (hr : ‖U - L‖ < r) (hpos : ∀ i, 0 ≤ upper i - lower i) :
    ∀ᶠ i in atTop, ‖upper i - lower i‖ < r := by
  let d : ι → A := fun i => upper i - lower i
  have hd : Antitone d := fun _ _ hij => sub_le_sub (hupper hij) (hlower hij)
  have hw : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (d i))) atTop
      (𝓝 (StrongDual.toWeakDual (U - L))) := by
    simpa only [d, map_sub] using! hU.sub hL
  exact _root_.CStarAlgebra.eventually_norm_lt_of_antitone_of_nonneg_of_weakStarCanonical
    d hd hpos (U - L) hw hr

private theorem sub_nonneg_of_map_bounds
    {B : Type w} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f)
    {a b : A} {X : B} (ha : f a ≤ X) (hb : X ≤ f b) :
    0 ≤ b - a :=
  sub_nonneg.mpr ((NonUnitalStarAlgHom.map_le_map_iff f hf).mp (ha.trans hb))

private theorem norm_map_sub_map_of_injective
    {B : Type w} [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) (b a : A) :
    ‖f b - f a‖ = ‖b - a‖ := by
  rw [← map_sub, NonUnitalStarAlgHom.norm_map f hf]

private theorem norm_sub_lt_of_order_bounds
    {B : Type w} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {a b X : B} (ha : a ≤ X) (hb : X ≤ b) {r : ℝ} (h : ‖b - a‖ < r) :
    ‖X - a‖ < r ∧ ‖b - X‖ < r := by
  have hl : ‖X - a‖ ≤ ‖b - a‖ :=
    _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (sub_le_sub_right hb a) (sub_nonneg.mpr ha)
  have hu : ‖b - X‖ ≤ ‖b - a‖ :=
    _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (sub_le_sub_left ha b) (sub_nonneg.mpr hb)
  exact ⟨lt_of_le_of_lt hl h, lt_of_le_of_lt hu h⟩

-- Extract the common index only here. No information about the specific
-- representation of B, or even the two limiting bidual elements, is needed.
private theorem exists_index_of_small_original_gap
    {B : Type w} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f)
    (X : B) (lower upper : ι → A)
    (hlo : ∀ i, f (lower i) ≤ X) (hup : ∀ i, X ≤ f (upper i))
    {r : ℝ} (hsmall : (∀ i, 0 ≤ upper i - lower i) →
      ∀ᶠ i in atTop, ‖upper i - lower i‖ < r) :
    ∃ i : ι, ‖X - f (lower i)‖ < r ∧ ‖f (upper i) - X‖ < r := by
  have hpos : ∀ i, 0 ≤ upper i - lower i :=
    fun i => sub_nonneg_of_map_bounds f hf (hlo i) (hup i)
  obtain ⟨i, hi⟩ := (hsmall hpos).exists
  have hgap : ‖f (upper i) - f (lower i)‖ < r := by
    rw [norm_map_sub_map_of_injective f hf]
    exact hi
  exact ⟨i, norm_sub_lt_of_order_bounds (hlo i) (hup i) hgap⟩

-- Install the subtype order while K and M are still abstract.
private theorem exists_index_of_small_gap_in_vonNeumannAlgebra
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K) (f : A →⋆ₙₐ[ℂ] M.toStarSubalgebra)
    (hf : Function.Injective f) (X : M.toStarSubalgebra) (lower upper : ι → A)
    (hlo : ∀ i, f (lower i) ≤ X) (hup : ∀ i, X ≤ f (upper i))
    {r : ℝ} (hsmall : (∀ i, 0 ≤ upper i - lower i) →
      ∀ᶠ i in atTop, ‖upper i - lower i‖ < r) :
    ∃ i : ι, ‖X - f (lower i)‖ < r ∧ ‖f (upper i) - X‖ < r := by
  letI : StarOrderedRing M.toStarSubalgebra :=
    Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
  exact exists_index_of_small_original_gap (B := M.toStarSubalgebra) f hf X
    lower upper hlo hup hsmall

private theorem exists_pair_of_common_index
    {B : Type w} [LE B] [Sub B] [Norm B]
    (f : A → B) (X : B) (lower upper : ι → A)
    (hlo : ∀ i, f (lower i) ≤ X) (hup : ∀ i, X ≤ f (upper i))
    {r : ℝ} (h : ∃ i : ι, ‖X - f (lower i)‖ < r ∧ ‖f (upper i) - X‖ < r) :
    ∃ a b : A, f a ≤ X ∧ X ≤ f b ∧ ‖X - f a‖ < r ∧ ‖f b - X‖ < r := by
  obtain ⟨i, hi⟩ := h
  exact ⟨lower i, upper i, hlo i, hup i, hi⟩

/-- A strict bound on the gap of the actual bidual limits gives one
original lower element close in norm to the same specified envelope
operator. The lower and upper witnesses are selected at the same index. -/
theorem exists_norm_sub_lt_of_monotone_sandwich
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (lower upper : ι → A) (hlower : Monotone lower) (hupper : Antitone upper)
    (hlo : ∀ i, envelopingInclusion (A := A) (lower i) ≤ X)
    (hup : ∀ i, X ≤ envelopingInclusion (A := A) (upper i))
    (L U : StrongDual ℂ (StrongDual ℂ A))
    (hL : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (lower i))) atTop
      (𝓝 (StrongDual.toWeakDual L)))
    (hU : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (upper i))) atTop
      (𝓝 (StrongDual.toWeakDual U)))
    {r : ℝ} (hr : ‖U - L‖ < r) :
    ∃ i : ι, ‖X - envelopingInclusion (A := A) (lower i)‖ < r ∧
      ‖envelopingInclusion (A := A) (upper i) - X‖ < r :=
  exists_index_of_small_gap_in_vonNeumannAlgebra (A := A) (ι := ι)
    (K := UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A)) (envelopingInclusion_injective (A := A))
    X lower upper hlo hup (r := r)
    (eventually_norm_upper_sub_lower_lt lower upper hlower hupper L U hL hU hr)

/-- Both approximants are actual original elements, with an explicit
common error bound. This form is convenient when the product index of
finite spectral approximants is local to a proof. -/
theorem exists_original_norm_sub_lt_of_monotone_sandwich
    (X : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (lower upper : ι → A) (hlower : Monotone lower) (hupper : Antitone upper)
    (hlo : ∀ i, envelopingInclusion (A := A) (lower i) ≤ X)
    (hup : ∀ i, X ≤ envelopingInclusion (A := A) (upper i))
    (L U : StrongDual ℂ (StrongDual ℂ A))
    (hL : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (lower i))) atTop
      (𝓝 (StrongDual.toWeakDual L)))
    (hU : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (upper i))) atTop
      (𝓝 (StrongDual.toWeakDual U)))
    {r : ℝ} (hr : ‖U - L‖ < r) :
    ∃ a b : A, envelopingInclusion (A := A) a ≤ X ∧
      X ≤ envelopingInclusion (A := A) b ∧
      ‖X - envelopingInclusion (A := A) a‖ < r ∧
      ‖envelopingInclusion (A := A) b - X‖ < r :=
  exists_pair_of_common_index (A := A) (ι := ι)
    (B := (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra)
    (envelopingInclusion (A := A)) X lower upper hlo hup (r := r)
    (exists_norm_sub_lt_of_monotone_sandwich (A := A) (ι := ι)
      X lower upper hlower hupper hlo hup L U hL hU hr)

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
