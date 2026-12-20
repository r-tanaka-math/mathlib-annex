/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.Akemann
import MathlibAnnex.Analysis.InnerProductSpace.MonotoneWeakOperator

/-!
# Normalization of Akemann nets

An arbitrary positive increasing net is replaced by its actual range in
the original algebra. Its weak limit supplies an order bound in the
all-state representation. Monotone operator convergence on the range and
a proved cofinal parametrization identify the range limit with the same
literal bidual element. In particular no boundedness premise, countable
cofinal family, or filter equality is added.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology
open scoped InnerProduct
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u v

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Strong convergence in the actual all-state representation recovers
weak-star convergence of the canonical images in the literal bidual. -/
theorem tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
    {ι : Type v} {l : Filter ι} (a : ι → A)
    (p : StrongDual ℂ (StrongDual ℂ A))
    (hlim : ContinuousLinearMap.StronglyConverges
      (fun i => universalRepresentation (A := A) (a i)) l
      (extension (universalRepresentation (A := A)) p)) :
    Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (a i))) l
      (𝓝 (StrongDual.toWeakDual p)) := by
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro f
  obtain ⟨x, y, hxy, _⟩ := exists_universalRepresentation_coefficient f
  have hc : coefficient (universalRepresentation (A := A)) x (innerSL ℂ y) = f := by
    rw [← hxy]
    ext b
    rfl
  have hp : p f = inner ℂ y (extension (universalRepresentation (A := A)) p x) := by
    simpa only [hc] using!
      (coefficient_extension (universalRepresentation (A := A)) p x (innerSL ℂ y)).symm
  change Tendsto (fun i => f (a i)) l (𝓝 (p f))
  rw [hp, ← hxy]
  simpa only [NonUnitalCStarRepresentation.matrixCoefficient_apply, Function.comp_def] using!
    ((innerSL ℂ y).continuous.continuousAt.tendsto.comp (hlim x))

/-- The original arbitrary-index positive net has a range inclusion net
with exactly the same weak-star limit. The two index universes are independent. -/
theorem tendsto_weakStar_canonical_range_of_monotone
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → A) (ha : Monotone a) (hpos : ∀ i, 0 ≤ a i)
    (p : StrongDual ℂ (StrongDual ℂ A))
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (a i))) atTop
      (𝓝 (StrongDual.toWeakDual p))) :
    Tendsto (fun b : Set.range a => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A b.val)) atTop
      (𝓝 (StrongDual.toWeakDual p)) := by
  have hdir : DirectedOn (· ≤ ·) (Set.range a) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨a k, Set.mem_range_self k, ha hik, ha hjk⟩
  letI : Nonempty (Set.range a) := (Set.range_nonempty a).to_subtype
  letI : IsDirected (Set.range a) (· ≤ ·) := hdir.isDirectedOrder
  let r : ι → Set.range a := fun i => ⟨a i, Set.mem_range_self i⟩
  have hr : Monotone r := fun _ _ hij => ha hij
  have hsurj : Function.Surjective r := by
    intro b
    obtain ⟨i, hi⟩ := b.property
    exact ⟨i, Subtype.ext hi⟩
  let g : Set.range a → UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A :=
    fun b => universalRepresentation (A := A) b.val
  have hg : Monotone g := by
    intro b c hbc
    exact (OrderHomClass.mono (universalRepresentation (A := A))) hbc
  have hgpos : ∀ b, 0 ≤ g b := by
    intro b
    obtain ⟨i, hi⟩ := b.property
    have h := (OrderHomClass.mono (universalRepresentation (A := A))) (hpos i)
    simpa only [g, map_zero, hi] using h
  have hwot : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (g (r i))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM
        (extension (universalRepresentation (A := A)) p))) := by
    have hc := (extension_weakStar_wotContinuous
      (universalRepresentation (A := A))).continuousAt.tendsto.comp hlim
    change Tendsto (fun i => ContinuousLinearMapWOT.ofCLM
      (extension (universalRepresentation (A := A))
        (NormedSpace.inclusionInDoubleDual ℂ A (a i)))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM
        (extension (universalRepresentation (A := A)) p))) at hc
    simpa only [g, r, extension_canonical] using! hc
  have hstrong := ContinuousLinearMap.stronglyConverges_of_cofinal_of_tendsto_wot
    g hg hgpos r hr hsurj hwot
  exact tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
    (fun b : Set.range a => b.val) p hstrong

/-- Every arbitrary-index Akemann net normalizes to an actual directed
subset in the original algebra, with the original projection unchanged. -/
theorem IsAkemannOpenNet.isAkemannOpen {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpenNet.{u, v} p) : IsAkemannOpen p := by
  obtain ⟨hp, ι, ord, h⟩ := hp
  letI : Preorder ι := ord
  obtain ⟨hne, hdir, a, ha, hpos, hlim⟩ := h
  letI : Nonempty ι := hne
  letI : IsDirected ι (· ≤ ·) := hdir
  refine ⟨hp, Set.range a, Set.range_nonempty a, ?_, ?_,
    tendsto_weakStar_canonical_range_of_monotone a ha hpos p hlim⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨a k, Set.mem_range_self k, ha hik, ha hjk⟩
  · rintro _ ⟨i, rfl⟩
    exact hpos i

/-- Closedness uses the same complement throughout normalization. -/
theorem IsAkemannClosedNet.isAkemannClosed {p : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosedNet.{u, v} p) : IsAkemannClosed p :=
  IsAkemannOpenNet.isAkemannOpen hp

/-- In the algebra's index universe the two original definitions coincide. -/
theorem isAkemannOpenNet_iff (p : StrongDual ℂ (StrongDual ℂ A)) :
    IsAkemannOpenNet.{u, u} p ↔ IsAkemannOpen p :=
  ⟨IsAkemannOpenNet.isAkemannOpen, IsAkemannOpen.isAkemannOpenNet⟩

/-- The actual complementary closed-projection predicates coincide as well. -/
theorem isAkemannClosedNet_iff (p : StrongDual ℂ (StrongDual ℂ A)) :
    IsAkemannClosedNet.{u, u} p ↔ IsAkemannClosed p :=
  isAkemannOpenNet_iff (complement p)

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
