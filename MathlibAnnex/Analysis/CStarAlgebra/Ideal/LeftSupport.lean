/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.ClosedLeft
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.SubalgebraSupport
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Actual open support of a norm-closed left ideal

The associated star subalgebra is the original carrier `L ∩ L⋆`.
Its actual envelope support is the right identity for precisely the
original elements of `L`. The reverse direction uses weak-star
convergence of the original left-ideal elements and norm-closed convex
separation, not an asserted ideal/support classification.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra InnerProduct
open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u v

namespace ClosedLeftIdeal

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- The associated closed star subalgebra of a closed left ideal. -/
def starSubalgebra (L : ClosedLeftIdeal A) : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | a ∈ L ∧ star a ∈ L}
  zero_mem' := by simp only [Set.mem_setOf_eq, star_zero, zero_mem, and_self]
  add_mem' := by
    intro a b ha hb
    exact ⟨L.add_mem ha.1 hb.1, by simpa only [star_add] using L.add_mem ha.2 hb.2⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨L.mul_mem_left a hb.1,
      by simpa only [star_mul] using L.mul_mem_left (star b) ha.2⟩
  smul_mem' := by
    intro c a ha
    exact ⟨L.smul_mem c ha.1, by simpa only [star_smul] using L.smul_mem (star c) ha.2⟩
  star_mem' := by
    intro a ha
    exact ⟨ha.2, by simpa only [star_star] using ha.1⟩

@[simp]
theorem mem_starSubalgebra (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L.starSubalgebra ↔ a ∈ L ∧ star a ∈ L := Iff.rfl

theorem isClosed_starSubalgebra (L : ClosedLeftIdeal A) :
    IsClosed (L.starSubalgebra : Set A) :=
  L.isClosed.inter (L.isClosed.preimage continuous_star)

theorem star_mul_self_mem_starSubalgebra (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∈ L) : star a * a ∈ L.starSubalgebra := by
  exact ⟨L.mul_mem_left (star a) ha,
    by simpa only [star_mul, star_star] using L.mul_mem_left (star a) ha⟩

/-- Norm-closed left ideals contain weak-star limits that still belong to
the canonical original-algebra copy. This is ordinary convex separation. -/
theorem mem_of_tendsto_weakStar_canonical (L : ClosedLeftIdeal A)
    {ι : Type v} {l : Filter ι} [l.NeBot] {a : ι → A} {x : A}
    (ha : ∀ᶠ i in l, a i ∈ L)
    (hlim : Tendsto (fun i => StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ A (a i))) l
      (𝓝 (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ A x)))) : x ∈ L := by
  by_contra hx
  obtain ⟨f, r, hf, hr⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := ℂ) (L.toSubmodule.restrictScalars ℝ).convex L.isClosed hx
  have hval : Tendsto (fun i => f (a i)) l (𝓝 (f x)) :=
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) f
  have hreal : Tendsto (fun i => (f (a i)).re) l (𝓝 (f x).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hval
  have hle : (f x).re ≤ r := le_of_tendsto hreal (ha.mono fun i hi => (hf _ hi).le)
  exact (not_le_of_gt hr) hle

variable [PartialOrder A] [StarOrderedRing A]

/-- The concrete right-identity support in the actual all-state envelope. -/
def envelopingSupport (L : ClosedLeftIdeal A) :
    (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra :=
  Bidual.subalgebraEnvelopingSupport L.starSubalgebra

/-- The corresponding element of the literal original Banach bidual. -/
def support (L : ClosedLeftIdeal A) : StrongDual ℂ (StrongDual ℂ A) :=
  Bidual.subalgebraSupport L.starSubalgebra

theorem isStarProjection_envelopingSupport (L : ClosedLeftIdeal A) :
    IsStarProjection L.envelopingSupport :=
  Bidual.isStarProjection_subalgebraEnvelopingSupport L.starSubalgebra

theorem isAkemannOpen_support (L : ClosedLeftIdeal A) : Bidual.IsAkemannOpen L.support :=
  Bidual.isAkemannOpen_subalgebraSupport L.starSubalgebra L.isClosed_starSubalgebra

@[simp]
theorem bidualEnvelopingEquiv_support (L : ClosedLeftIdeal A) :
    bidualEnvelopingEquiv (A := A) L.support = L.envelopingSupport :=
  Bidual.bidualEnvelopingEquiv_subalgebraSupport L.starSubalgebra

/-- The same support acts on the right of every original left-ideal element. -/
theorem envelopingInclusion_mul_support_of_mem (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∈ L) :
    envelopingInclusion (A := A) a * L.envelopingSupport = envelopingInclusion (A := A) a := by
  have bridge (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B)
      (p : B) (hp : IsStarProjection p)
      (hmul : f (star a * a) * p = f (star a * a)) : f a * p = f a := by
    let x := f a
    have hsq : (star x * x) * p = star x * x := by
      simpa only [x, map_star, map_mul] using hmul
    have hz : star (x * (1 - p)) * (x * (1 - p)) = 0 := by
      calc
        _ = (1 - p) * ((star x * x) * (1 - p)) := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, star_sub, star_one, mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hsq, sub_self, mul_zero]
    have hxq : x * (1 - p) = 0 := by
      apply norm_eq_zero.mp
      have hs : ‖x * (1 - p)‖ ^ 2 = 0 := by
        rw [sq, ← CStarRing.norm_star_mul_self, hz, norm_zero]
      nlinarith [norm_nonneg (x * (1 - p))]
    rw [mul_sub, mul_one] at hxq
    exact (sub_eq_zero.mp hxq).symm
  have result := bridge (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra
    (envelopingInclusion (A := A)) L.envelopingSupport L.isStarProjection_envelopingSupport
    (Bidual.mul_subalgebraEnvelopingSupport L.starSubalgebra
      ⟨star a * a, L.star_mul_self_mem_starSubalgebra ha⟩)
  exact result

theorem arensProduct_canonical_support_of_mem (L : ClosedLeftIdeal A)
    {a : A} (ha : a ∈ L) :
    arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) L.support =
      NormedSpace.inclusionInDoubleDual ℂ A a := by
  apply (bidualEnvelopingEquiv (A := A)).injective
  refine (bidualEnvelopingEquiv_arensProduct (A := A)
    (NormedSpace.inclusionInDoubleDual ℂ A a) L.support).trans ?_
  refine (congrArg₂ (· * ·) (bidualEnvelopingEquiv_canonical (A := A) a)
    (L.bidualEnvelopingEquiv_support)).trans ?_
  exact (L.envelopingInclusion_mul_support_of_mem ha).trans
    (bidualEnvelopingEquiv_canonical (A := A) a).symm

/-- The original left ideal is recovered from its actual full-bidual
right support. No two-sided stability is used. -/
theorem mem_iff_envelopingInclusion_mul_support (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L ↔ envelopingInclusion (A := A) a * L.envelopingSupport = envelopingInclusion (A := A) a := by
  refine ⟨L.envelopingInclusion_mul_support_of_mem, ?_⟩
  intro ha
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
  have hmult : ContinuousLinearMap.StronglyConverges
      (fun e : s => universalRepresentation (A := A) (a * e.val.val)) atTop
      (universalRepresentation (A := A) a) := by
    have ht := hs.comp_left (universalRepresentation (A := A) a)
    have heq : (universalRepresentation (A := A) a).comp
        (Bidual.subalgebraEnvelopingSupport D :
          UniversalHilbertSpace A →L[ℂ] UniversalHilbertSpace A) =
        universalRepresentation (A := A) a := congrArg Subtype.val ha
    simpa only [map_mul, ContinuousLinearMap.mul_def, heq] using! ht
  apply L.mem_of_tendsto_weakStar_canonical (l := (atTop : Filter s))
    (a := fun e : s => a * e.val.val) (x := a)
    (Eventually.of_forall fun e : s => L.mul_mem_left a e.val.property.1)
  apply Bidual.tendsto_weakStar_canonical_of_stronglyConverges_universalRepresentation
  simpa only [extension_canonical] using! hmult

theorem mem_iff_arensProduct_canonical_support (L : ClosedLeftIdeal A) (a : A) :
    a ∈ L ↔ arensProduct (NormedSpace.inclusionInDoubleDual ℂ A a) L.support =
      NormedSpace.inclusionInDoubleDual ℂ A a := by
  rw [mem_iff_envelopingInclusion_mul_support]
  constructor
  · intro h
    apply (bidualEnvelopingEquiv (A := A)).injective
    simpa only [bidualEnvelopingEquiv_arensProduct, bidualEnvelopingEquiv_canonical,
      bidualEnvelopingEquiv_support] using h
  · intro h
    simpa only [bidualEnvelopingEquiv_arensProduct, bidualEnvelopingEquiv_canonical,
      bidualEnvelopingEquiv_support] using congrArg (bidualEnvelopingEquiv (A := A)) h

/-- The open support is injective on actual closed left ideals. -/
theorem support_injective : Function.Injective (support (A := A)) := by
  intro L K h
  apply ClosedLeftIdeal.ext
  intro a
  simp only [mem_iff_arensProduct_canonical_support, h]

end ClosedLeftIdeal

end MathlibAnnex.Analysis.CStarAlgebra
