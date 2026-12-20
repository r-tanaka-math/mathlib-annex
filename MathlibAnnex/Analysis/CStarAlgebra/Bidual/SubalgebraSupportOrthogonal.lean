/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.SubalgebraSupport
import MathlibAnnex.Analysis.VonNeumannAlgebra.Projection.OrthogonalSup

/-!
# Orthogonality of actual original-subalgebra supports

The support is the existing supremum of the actual represented range
supports. Its product vanishes exactly when every original product
vanishes. This makes the distinction between faithfulness on the original
algebra and faithfulness on the full bidual explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MathlibAnnex.RepresentedBidual

namespace MathlibAnnex.Analysis.CStarAlgebra.Bidual

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]
variable [PartialOrder A] [StarOrderedRing A]

/-- Orthogonality of the two displayed full supports is detected by all
products in the two actual original star subalgebras. -/
theorem subalgebraEnvelopingSupport_mul_eq_zero_iff
    (D E : NonUnitalStarSubalgebra ℂ A) :
    subalgebraEnvelopingSupport D * subalgebraEnvelopingSupport E = 0 ↔
      ∀ a : D, ∀ b : E, a.val * b.val = 0 := by
  constructor
  · intro h a b
    have bridge (B : Type u) [CStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f)
        (P Q : B) (hp : f a.val * P = f a.val) (hq : Q * f b.val = f b.val)
        (hm : P * Q = 0) : a.val * b.val = 0 := by
      apply hf
      rw [map_mul, map_zero]
      calc
        f a.val * f b.val = (f a.val * P) * (Q * f b.val) := by rw [hp, hq]
        _ = f a.val * (P * Q) * f b.val := by simp only [mul_assoc]
        _ = 0 := by rw [hm, mul_zero, zero_mul]
    exact bridge (envelopingVonNeumannAlgebra (A := A)).toStarSubalgebra
      (envelopingInclusion (A := A)) (envelopingInclusion_injective (A := A))
      (subalgebraEnvelopingSupport D) (subalgebraEnvelopingSupport E)
      (mul_subalgebraEnvelopingSupport D a) (subalgebraEnvelopingSupport_mul E b) h
  · intro h
    apply ((envelopingVonNeumannAlgebra (A := A)).iSupProjection_mul_iSupProjection_eq_zero_iff
        (fun a : D => (envelopingVonNeumannAlgebra (A := A)).leftSupport
          (envelopingInclusion (A := A) a.val))
        (fun _ => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)
        (fun b : E => (envelopingVonNeumannAlgebra (A := A)).leftSupport
          (envelopingInclusion (A := A) b.val))
        (fun _ => (envelopingVonNeumannAlgebra (A := A)).isStarProjection_leftSupport _)).mpr
    intro a b
    apply ((envelopingVonNeumannAlgebra (A := A)).leftSupport_mul_leftSupport_eq_zero_iff
        (envelopingInclusion (A := A) a.val) (envelopingInclusion (A := A) b.val)).mpr
    simpa only [StarMemClass.coe_star, map_mul, map_star, map_zero] using!
      congrArg (envelopingInclusion (A := A)) (h (star a) b)

end MathlibAnnex.Analysis.CStarAlgebra.Bidual
