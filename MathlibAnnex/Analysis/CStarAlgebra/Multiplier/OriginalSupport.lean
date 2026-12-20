/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.Multiplier.EssentialIdeal
import MathlibAnnex.Analysis.CStarAlgebra.Ideal.LeftSupport
import MathlibAnnex.Analysis.CStarAlgebra.Bidual.OpenProjectionIdeal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The actual original-ideal support in the multiplier bidual

The support belongs to the literal Banach bidual of the native multiplier
algebra.  The original carrier is its intersection with the canonical
multiplier copy, with the correct right-support equation.  The canonical
spectral order on the multiplier algebra is selected internally; no order,
unit, or nonzero assumption on the original algebra is added.
-/

set_option autoImplicit false
noncomputable section

open MathlibAnnex.RepresentedBidual
open MathlibAnnex.Analysis.CStarAlgebra

namespace DoubleCentralizer

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A]

local instance multiplierSpectralOrder : PartialOrder (DoubleCentralizer ℂ A) :=
  CStarAlgebra.spectralOrder (DoubleCentralizer ℂ A)

local instance multiplierSpectralOrderedRing : StarOrderedRing (DoubleCentralizer ℂ A) :=
  CStarAlgebra.spectralOrderedRing (DoubleCentralizer ℂ A)

/-- The actual open support of the native original ideal, in `M(A)**`. -/
def originalBidualSupport : StrongDual ℂ (StrongDual ℂ (DoubleCentralizer ℂ A)) :=
  (originalClosedLeftIdeal (A := A)).support

theorem isAkemannOpen_originalBidualSupport :
    Bidual.IsAkemannOpen (originalBidualSupport (A := A)) :=
  (originalClosedLeftIdeal (A := A)).isAkemannOpen_support

theorem isStarProjection_originalBidualSupport :
    Bidual.IsStarProjection (originalBidualSupport (A := A)) :=
  isAkemannOpen_originalBidualSupport.isStarProjection

/-- The original algebra, and not an arbitrary essential ideal, is the
specified support intersection in the actual multiplier bidual. -/
theorem mem_originalClosedLeftIdeal_iff_originalBidualSupport
    (m : DoubleCentralizer ℂ A) :
    m ∈ originalClosedLeftIdeal (A := A) ↔
      arensProduct (NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) m)
          originalBidualSupport =
        NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) m :=
  (originalClosedLeftIdeal (A := A)).mem_iff_arensProduct_canonical_support m

/-- The exact set equation on the actual native multiplier carrier. -/
theorem range_coeHom_eq_originalBidualSupport_intersection :
    Set.range (coeHom (𝕜 := ℂ) (A := A)) =
      {m : DoubleCentralizer ℂ A |
        arensProduct (NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) m)
            originalBidualSupport =
          NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) m} := by
  ext m
  exact mem_originalClosedLeftIdeal_iff_originalBidualSupport m

theorem canonical_coeHom_mul_originalBidualSupport (a : A) :
    arensProduct
        (NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) (coeHom a))
        originalBidualSupport =
      NormedSpace.inclusionInDoubleDual ℂ (DoubleCentralizer ℂ A) (coeHom a) :=
  (mem_originalClosedLeftIdeal_iff_originalBidualSupport (coeHom a)).mp ⟨a, rfl⟩

/-- The inverse of the established open-projection/left-ideal equivalence
returns this same original ideal, not a newly selected isomorphic copy. -/
theorem projectionLeftIdeal_originalBidualSupport :
    Bidual.projectionLeftIdeal (originalBidualSupport (A := A)) =
      originalClosedLeftIdeal (A := A) :=
  Bidual.projectionLeftIdeal_support _

/-- In the zero original algebra the native ideal and its support are zero. -/
theorem originalBidualSupport_eq_zero_of_subsingleton [Subsingleton A] :
    originalBidualSupport (A := A) = 0 := by
  have hI : originalClosedLeftIdeal (A := A) = ⊥ := by
    apply ClosedLeftIdeal.ext
    intro m
    constructor
    · rintro ⟨a, rfl⟩
      rw [ClosedLeftIdeal.mem_bot, Subsingleton.elim a 0, map_zero]
    · intro hm
      rw [ClosedLeftIdeal.mem_bot] at hm
      rw [hm]
      exact ⟨0, map_zero (coeHom (𝕜 := ℂ) (A := A))⟩
  change (originalClosedLeftIdeal (A := A)).support = 0
  rw [hI, Bidual.support_bot]

end DoubleCentralizer
