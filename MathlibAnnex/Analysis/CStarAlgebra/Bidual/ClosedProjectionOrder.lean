/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.OpenProjectionIdeal

/-!
# Order of the actual open and closed bidual supports

The order is the existing operator order in the faithful all-state
envelope. In particular, no order on a quotient or on a chosen set of
representatives is substituted for the actual projection order.

Open supports preserve the inclusion order of the original closed left
ideals. Closed supports reverse that order, with the complementary
projection and the same original right-annihilator ideal retained.
The original algebra is allowed to be zero or nonunital.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
noncomputable section

open MathlibAnnex.RepresentedBidual
open scoped CStarAlgebra InnerProduct

namespace MathlibAnnex.Analysis.CStarAlgebra

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

namespace Bidual

/-- The actual support of a larger original star subalgebra is larger. -/
theorem subalgebraEnvelopingSupport_mono
    {D E : NonUnitalStarSubalgebra ℂ A} (hDE : D ≤ E) :
    subalgebraEnvelopingSupport D ≤ subalgebraEnvelopingSupport E := by
  let M := envelopingVonNeumannAlgebra (A := A)
  refine M.iSupProjection_le
    (fun a : D => M.leftSupport (envelopingInclusion (A := A) a.val))
    (fun a => M.isStarProjection_leftSupport (envelopingInclusion (A := A) a.val))
    (isStarProjection_subalgebraEnvelopingSupport E) ?_
  intro a
  exact M.le_iSupProjection
    (fun a : E => M.leftSupport (envelopingInclusion (A := A) a.val))
    (fun a => M.isStarProjection_leftSupport (envelopingInclusion (A := A) a.val))
    (⟨a.val, hDE a.property⟩ : E)

end Bidual

namespace ClosedLeftIdeal

/-- Inclusion of the actual one-sided ideals implies inclusion of their
actual all-state supports. -/
theorem envelopingSupport_mono {L K : ClosedLeftIdeal A} (hLK : L ≤ K) :
    L.envelopingSupport ≤ K.envelopingSupport := by
  apply Bidual.subalgebraEnvelopingSupport_mono
  intro a ha
  exact ⟨hLK ha.1, hLK ha.2⟩

/-- Support order is precisely original left-ideal inclusion. The
converse uses the original right multiplication equation, not only hulls. -/
theorem envelopingSupport_le_iff (L K : ClosedLeftIdeal A) :
    L.envelopingSupport ≤ K.envelopingSupport ↔ L ≤ K := by
  refine ⟨?_, envelopingSupport_mono⟩
  intro h a ha
  apply (K.mem_iff_envelopingInclusion_mul_support a).mpr
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x r t : M.toStarSubalgebra)
      (hr : _root_.IsStarProjection r) (ht : _root_.IsStarProjection t) (hlt : r ≤ t)
      (hx : x * r = x) : x * t = x := by
    letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    have hp := (hr.le_iff_mul_eq_left ht).mp hlt
    calc
      x * t = (x * r) * t := by rw [hx]
      _ = x * (r * t) := mul_assoc _ _ _
      _ = x * r := by rw [hp]
      _ = x := hx
  exact bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (envelopingInclusion (A := A) a) L.envelopingSupport K.envelopingSupport
    L.isStarProjection_envelopingSupport K.isStarProjection_envelopingSupport h
    (L.envelopingInclusion_mul_support_of_mem ha)

/-- The literal bidual support, evaluated in the faithful envelope, has
the same order reflection. -/
theorem bidualEnvelopingEquiv_support_le_iff (L K : ClosedLeftIdeal A) :
    bidualEnvelopingEquiv (A := A) L.support ≤ bidualEnvelopingEquiv (A := A) K.support ↔ L ≤ K := by
  exact (Iff.of_eq (congrArg₂
    (fun x y : (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra => x ≤ y)
    L.bidualEnvelopingEquiv_support K.bidualEnvelopingEquiv_support)).trans
    (L.envelopingSupport_le_iff K)

end ClosedLeftIdeal

namespace Bidual

/-- Actual complement order is the literal Arens right-annihilator
equation. This statement needs projection, not openness or closedness. -/
theorem arensProduct_complement_eq_zero_iff
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    arensProduct p (complement q) = 0 ↔
      bidualEnvelopingEquiv (A := A) p ≤ bidualEnvelopingEquiv (A := A) q := by
  have bridge (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x y : M.toStarSubalgebra)
      (hx : _root_.IsStarProjection x) (hy : _root_.IsStarProjection y) :
      x * (1 - y) = 0 ↔ x ≤ y := by
    letI : StarOrderedRing M.toStarSubalgebra := Subtype.starOrderedRing (𝕜 := ℂ) M.toStarSubalgebra
    constructor
    · intro he
      apply (hx.le_iff_mul_eq_left hy).mpr
      rw [mul_sub, mul_one] at he
      exact (sub_eq_zero.mp he).symm
    · intro h
      rw [mul_sub, mul_one, (hx.le_iff_mul_eq_left hy).mp h, sub_self]
  have hl := bridge (UniversalHilbertSpace A) (envelopingVonNeumannAlgebra (A := A))
    (bidualEnvelopingEquiv (A := A) p) (bidualEnvelopingEquiv (A := A) q) hp hq
  have h0 := LinearIsometryEquiv.map_zero (bidualEnvelopingEquiv (A := A))
  have hx := (bidualEnvelopingEquiv_arensProduct (A := A) p (complement q)).trans
    (congrArg (fun z => bidualEnvelopingEquiv (A := A) p * z)
      (bidualEnvelopingEquiv_complement q))
  constructor
  · intro h
    have he := congrArg (bidualEnvelopingEquiv (A := A)) h
    exact hl.mp (hx.symm.trans (he.trans h0))
  · intro h
    exact (bidualEnvelopingEquiv (A := A)).injective (hx.trans ((hl.mpr h).trans h0.symm))

/-- Actual open projection order is reflected by its original right
fixed-point ideal. Both projections are the specified supports. -/
theorem openProjection_le_iff_projectionLeftIdeal_le
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannOpen p) (hq : IsAkemannOpen q) :
    bidualEnvelopingEquiv (A := A) p ≤ bidualEnvelopingEquiv (A := A) q ↔
      projectionLeftIdeal p ≤ projectionLeftIdeal q := by
  simpa only [support_projectionLeftIdeal hp, support_projectionLeftIdeal hq] using
    (ClosedLeftIdeal.bidualEnvelopingEquiv_support_le_iff
      (projectionLeftIdeal p) (projectionLeftIdeal q))

/-- Actual closed projection order reverses the order of the original
right-annihilator ideals. The complements are literal bidual complements. -/
theorem closedProjection_le_iff_projectionLeftIdeal_le
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosed p) (hq : IsAkemannClosed q) :
    bidualEnvelopingEquiv (A := A) p ≤ bidualEnvelopingEquiv (A := A) q ↔
      projectionLeftIdeal (complement q) ≤ projectionLeftIdeal (complement p) := by
  have h := openProjection_le_iff_projectionLeftIdeal_le (p := complement q) (q := complement p) hq hp
  simpa only [bidualEnvelopingEquiv_complement, sub_le_sub_iff_left] using h

/-- The actual closed full-bidual projection is recovered uniquely from
its original right-annihilator ideal. -/
theorem eq_of_projectionLeftIdeal_complement_eq
    {p q : StrongDual ℂ (StrongDual ℂ A)}
    (hp : IsAkemannClosed p) (hq : IsAkemannClosed q)
    (h : projectionLeftIdeal (complement p) = projectionLeftIdeal (complement q)) :
    p = q := by
  have hs := congrArg (ClosedLeftIdeal.support (A := A)) h
  rw [support_projectionLeftIdeal hp, support_projectionLeftIdeal hq] at hs
  simpa only [complement_complement] using congrArg (complement (A := A)) hs

end Bidual

end MathlibAnnex.Analysis.CStarAlgebra
