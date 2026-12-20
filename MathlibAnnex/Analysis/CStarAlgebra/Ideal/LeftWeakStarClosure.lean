/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftSupport
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.WeakStarDensity
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.Arens

/-!
# The actual weak-star closure of an original closed left ideal

The closure is formed after the canonical map into the literal Banach
bidual, with its weak-star topology. It is exactly the right fixed-point
space of the previously constructed open support. The reverse inclusion
uses original elements `a * e` of the same left ideal, followed by actual
weak-star density of the original algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Closure of the actual canonical image in the weak-star topology. -/
def weakStarClosure (L : ClosedLeftIdeal A) : Set (WeakDual ℂ (StrongDual ℂ A)) :=
  closure ((fun a : A => StrongDual.toWeakDual
    (NormedSpace.inclusionInDoubleDual ℂ A a)) '' (L : Set A))

theorem isClosed_weakStarClosure (L : ClosedLeftIdeal A) :
    IsClosed L.weakStarClosure := isClosed_closure

/-- Multiplying an actual source element on the right by the same support
is a weak-star limit of actual elements of the original left ideal. -/
theorem arensProduct_canonical_support_mem_weakStarClosure
    (L : ClosedLeftIdeal A) (a : A) :
    StrongDual.toWeakDual (arensProduct
      (NormedSpace.inclusionInDoubleDual ℂ A a) L.support) ∈ L.weakStarClosure := by
  let D := L.starSubalgebra
  letI : IsClosed (D : Set A) := L.isClosed_starSubalgebra
  letI : StarOrderedRing D := Subtype.starOrderedRing (𝕜 := ℂ) D
  let s : Set D := {b | 0 ≤ b ∧ ‖b‖ < 1}
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    have hs : s = {b : D | 0 ≤ b} ∩ Metric.ball 0 1 := by
      ext b
      simp only [s, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [hs]
    exact CStarAlgebra.directedOn_nonneg_ball
  letI : Nonempty s := hne.to_subtype
  letI : IsDirected s (· ≤ ·) := hdir.isDirectedOrder
  have hs := Bidual.stronglyConverges_positiveContractions_subalgebraSupport D
    L.isClosed_starSubalgebra
  have hp : extension (universalRepresentation (A := A)) L.support =
      (L.envelopingSupport : UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A) :=
    congrArg Subtype.val L.bidualEnvelopingEquiv_support
  have he : Tendsto (fun b : s => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A b.val.val)) atTop
      (𝓝 (StrongDual.toWeakDual L.support)) := by
    apply Bidual.tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
    rw [hp]
    exact hs
  have hprod : Tendsto (fun b : s => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (a * b.val.val))) atTop
      (𝓝 (StrongDual.toWeakDual (arensProduct
        (NormedSpace.inclusionInDoubleDual ℂ A a) L.support))) := by
    simpa only [Function.comp_def, StrongDual.toStrongDual_toWeakDual, arensProduct_canonical] using!
      ((Bidual.continuous_arensProduct_right
        (NormedSpace.inclusionInDoubleDual ℂ A a)).continuousAt.tendsto.comp he)
  apply L.isClosed_weakStarClosure.mem_of_tendsto hprod
  exact Eventually.of_forall fun b => subset_closure
    ⟨a * b.val.val, L.mul_mem_left a b.val.property.1, rfl⟩

/-- Exact fixed-point description on the same literal bidual and the
same support, with multiplication on the right. -/
theorem weakStarClosure_eq_fixedPoint_support (L : ClosedLeftIdeal A) :
    L.weakStarClosure = {F : WeakDual ℂ (StrongDual ℂ A) |
      arensProduct (WeakDual.toStrongDual F) L.support = WeakDual.toStrongDual F} := by
  let m : WeakDual ℂ (StrongDual ℂ A) → WeakDual ℂ (StrongDual ℂ A) := fun F =>
    StrongDual.toWeakDual (arensProduct (WeakDual.toStrongDual F) L.support)
  have hm : Continuous m := continuous_arensProduct_left L.support
  have hfixed : IsClosed {F : WeakDual ℂ (StrongDual ℂ A) | m F = F} :=
    isClosed_eq hm continuous_id
  have hforward : L.weakStarClosure ⊆ {F | m F = F} := by
    apply closure_minimal _ hfixed
    rintro _ ⟨a, ha, rfl⟩
    change StrongDual.toWeakDual (arensProduct
      (NormedSpace.inclusionInDoubleDual ℂ A a) L.support) = _
    rw [L.arensProduct_canonical_support_of_mem ha]
  have hrange : Set.range (fun a : A => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A a)) ⊆ m ⁻¹' L.weakStarClosure := by
    rintro _ ⟨a, rfl⟩
    exact L.arensProduct_canonical_support_mem_weakStarClosure a
  have hclosure := closure_minimal hrange (L.isClosed_weakStarClosure.preimage hm)
  ext F
  constructor
  · intro hF
    exact congrArg WeakDual.toStrongDual (hforward hF)
  · intro hF
    have h := hclosure (Bidual.denseRange_weakStarCanonical (A := A) F)
    change StrongDual.toWeakDual (arensProduct (WeakDual.toStrongDual F) L.support) ∈
      L.weakStarClosure at h
    change arensProduct (WeakDual.toStrongDual F) L.support = WeakDual.toStrongDual F at hF
    rw [hF] at h
    exact h

theorem mem_weakStarClosure_iff (L : ClosedLeftIdeal A)
    (F : WeakDual ℂ (StrongDual ℂ A)) :
    F ∈ L.weakStarClosure ↔
      arensProduct (WeakDual.toStrongDual F) L.support = WeakDual.toStrongDual F := by
  rw [L.weakStarClosure_eq_fixedPoint_support]
  rfl

/-- Restriction back to the original algebra recovers exactly the
original norm-closed left ideal. -/
theorem canonical_mem_weakStarClosure_iff (L : ClosedLeftIdeal A) (a : A) :
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A a) ∈
      L.weakStarClosure ↔ a ∈ L := by
  rw [L.mem_weakStarClosure_iff]
  exact (L.mem_iff_arensProduct_canonical_support a).symm

theorem support_mem_weakStarClosure (L : ClosedLeftIdeal A) :
    StrongDual.toWeakDual L.support ∈ L.weakStarClosure := by
  rw [L.mem_weakStarClosure_iff]
  exact ((Bidual.isStarProjection_iff L.support).mp L.isAkemannOpen_support.1).2

/-- The zero ideal has precisely its zero canonical weak-star closure. -/
@[simp]
theorem weakStarClosure_bot : (⊥ : ClosedLeftIdeal A).weakStarClosure = {0} := by
  change closure ((fun a : A => StrongDual.toWeakDual
    (NormedSpace.inclusionInDoubleDual ℂ A a)) '' ({0} : Set A)) = {0}
  simp

/-- The whole original algebra has the whole literal bidual as closure,
including the zero-algebra boundary. -/
@[simp]
theorem weakStarClosure_top : (⊤ : ClosedLeftIdeal A).weakStarClosure = Set.univ := by
  change closure ((fun a : A => StrongDual.toWeakDual
    (NormedSpace.inclusionInDoubleDual ℂ A a)) '' (Set.univ : Set A)) = Set.univ
  rw [Set.image_univ]
  exact Set.eq_univ_iff_forall.mpr (Bidual.denseRange_weakStarCanonical (A := A))

end MathlibAnnex.Analysis.CStarAlgebra.ClosedLeftIdeal
