/-
MathlibAnnex. Apache-2.0, see LICENSE.
New proofs for the article route to Corollary 1.2 of the FPP note v1.
-/
import MathlibAnnex.Analysis.Nonexpansive.GeometricFixedPoint
import MathlibAnnex.Analysis.Nonexpansive.WeakSmallSlices
import MathlibAnnex.Analysis.Nonexpansive.WeakCompactness

/-! # Reflexivity through the geometric small-slice property -/

namespace MathlibAnnex.Nonexpansive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a reflexive space each relevant set is itself weakly compact. -/
theorem hasSmallSliceProperty_of_canonicallyReflexive
    (hX : CanonicallyReflexive X) : HasSmallSliceProperty X := by
  intro C hne hcl hb hc
  exact hasSmallSlices_of_weaklyCompact hne
    (weaklyCompact_of_closed_bounded_convex hX hcl hb hc) hc

variable [CompleteSpace X]

/-- Corollary 1.2, deduced from Theorem 1.1 in the original norm. -/
theorem exists_fixedPoint_of_canonicallyReflexive_via_smallSlices
    (hX : CanonicallyReflexive X) (C : Set X) (hne : C.Nonempty)
    (hcl : IsClosed C) (hb : Bornology.IsBounded C) (hc : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) : ∃ x : C, F x = x :=
  exists_fixedPoint_of_hasSmallSliceProperty (hasSmallSliceProperty_of_canonicallyReflexive hX)
    C hne (weaklyCompact_of_closed_bounded_convex hX hcl hb hc) hc F hF

/-- The corresponding property for all self-maps on all such domains. -/
theorem hasNonexpansiveFixedPointProperty_of_canonicallyReflexive_via_smallSlices
    (hX : CanonicallyReflexive X) : HasNonexpansiveFixedPointProperty X :=
  fun C hne hcl hb hc F hF => exists_fixedPoint_of_canonicallyReflexive_via_smallSlices
    hX C hne hcl hb hc F ((nonexpansiveOn_iff_lipschitzWith_one C F).mp hF)

end MathlibAnnex.Nonexpansive
