/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.Representation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Continuous functional calculus for the actual multiplier extension

The unit belongs to the native multiplier algebra. The original algebra is
still allowed to be nonunital. Both bundled homomorphisms below have the
same values proved in `Multiplier.Representation`.
-/

set_option autoImplicit false
noncomputable section
open scoped CStarAlgebra

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The same extension, using its already proved actual unit equation. -/
def multiplierStarExtension (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) : DoubleCentralizer ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toAlgHom := AlgHom.ofLinearMap ((pi.multiplierExtension hnd) : DoubleCentralizer ℂ A →ₗ[ℂ] (H →L[ℂ] H))
    (pi.multiplierExtension_one hnd) (map_mul (pi.multiplierExtension hnd))
  map_star' := map_star (pi.multiplierExtension hnd)

@[simp]
theorem multiplierStarExtension_apply (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (m : DoubleCentralizer ℂ A) :
    pi.multiplierStarExtension hnd m = pi.multiplierExtension hnd m := rfl

/-- Real continuous functional calculus commutes with the same actual
representation of native multipliers. -/
theorem multiplierExtension_cfc (pi : NonUnitalCStarRepresentation A H)
    (hnd : pi.IsNondegenerate) (f : ℝ → ℝ) (hf : Continuous f)
    (m : DoubleCentralizer ℂ A) (hm : IsSelfAdjoint m) :
    pi.multiplierExtension hnd (cfc f m) = cfc f (pi.multiplierExtension hnd m) := by
  exact (pi.multiplierStarExtension hnd).map_cfc f m hf.continuousOn
    (by fun_prop) hm (hm.map (pi.multiplierStarExtension hnd))

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
