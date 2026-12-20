/-
Copyright (c) 2026 Ryotaro Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryotaro Tanaka (with ChatGPT assistance)
-/
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.QClopenMultiplier
import MathlibAnnex.Analysis.CStarAlgebra.GeometricStructure.MultiplierSpectral
import MathlibAnnex.Analysis.CStarAlgebra.Representation.OperatorProductFiniteSpectrum

/-!
# Actual multiplier recognition for a common finite real spectrum

Each singleton spectral projection has a closed finite spectral complement.
The actual q-clopen recognition theorem therefore supplies its native
double centralizer. Their finite spectral sum has exactly the prescribed
operator-product value. Its uniqueness, self-adjointness, and both original
algebra actions are proved for that same multiplier.

The common finite spectral containing set is an explicit hypothesis of
this subcase. No claim of general spectral recognition is made here.
The algebra can be nonunital and nonseparable; no finiteness hypothesis is
placed on its coefficient index family or Hilbert coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
noncomputable section
open scoped BigOperators

namespace MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation

universe u
variable {A : Type u} [NonUnitalCStarAlgebra A] [Nontrivial A]
variable [PartialOrder A] [StarOrderedRing A]

/-- The complementary projection is supplied by the actual closed
spectral set inside the finite containing set. -/
theorem isQClosedProjection_identity_sub_closedSpectralProjection_of_spectrum_subset_finset
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    {F : Set ℝ} (hF : IsClosed F) :
    IsQClosedProjection
      (OperatorBoundedProduct.identity
        (fun i : CoefficientComponentIndex A => CoefficientComponentHilbert i) -
          OperatorBoundedProduct.closedSpectralProjection X F) := by
  rw [← OperatorBoundedProduct.closedSpectralProjection_finset_diff X hX s hs hF]
  have hfinite : ((s : Set ℝ) \ F).Finite :=
    s.finite_toSet.subset fun _ ht => ht.1
  exact hclosed ((s : Set ℝ) \ F) hfinite.isClosed

/-- The actual native multiplier, as the real spectral sum of the
recognized singleton multipliers. Complex scalar multiplication is the
native scalar action on double centralizers. -/
def finiteSpectralMultiplier
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    DoubleCentralizer ℂ A :=
  ∑ r ∈ s, (r : ℂ) • qclopenMultiplier
    (OperatorBoundedProduct.closedSpectralProjection X {r})
    (hclosed {r} isClosed_singleton)
    (isQClosedProjection_identity_sub_closedSpectralProjection_of_spectrum_subset_finset
      X hX s hs hclosed isClosed_singleton)

/-- Exact value: this constructed multiplier represents the specified
operator family, not merely another element with an equivalent spectrum. -/
@[simp]
theorem coefficientMultiplierEmbedding_finiteSpectralMultiplier
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    (coefficientMultiplierEmbedding (A := A)) (finiteSpectralMultiplier X hX s hs hclosed) = X := by
  classical
  rw [finiteSpectralMultiplier, map_sum]
  simp only [map_smul, coefficientMultiplierEmbedding_qclopenMultiplier,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (OperatorBoundedProduct.eq_sum_smul_closedSpectralProjection_singleton
    X hX s hs).symm

/-- The same native multiplier is self-adjoint by its faithful actual
coefficient value. -/
theorem isSelfAdjoint_finiteSpectralMultiplier
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    IsSelfAdjoint (finiteSpectralMultiplier X hX s hs hclosed) := by
  apply coefficientMultiplierEmbedding_injective (A := A)
  let v := finiteSpectralMultiplier X hX s hs hclosed
  have he := coefficientMultiplierEmbedding_finiteSpectralMultiplier X hX s hs hclosed
  have hv := ((coefficientMultiplierEmbedding (A := A)).map_star' v).trans (congrArg star he)
  refine hv.trans (Eq.trans ?_ he.symm)
  apply lp.ext
  funext i
  exact (hX i).star_eq

/-- Reverse recognition in the explicitly finite-spectrum subcase. -/
theorem mem_range_coefficientMultiplierEmbedding_of_spectrum_subset_finset
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F)) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) :=
  ⟨finiteSpectralMultiplier X hX s hs hclosed,
    coefficientMultiplierEmbedding_finiteSpectralMultiplier X hX s hs hclosed⟩

/-- Actual inverse uniqueness. It in particular proves independence of
the displayed containing finite set and of all closedness proof choices. -/
theorem finiteSpectralMultiplier_eq_of_embedding_eq
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    (m : DoubleCentralizer ℂ A) (hm : (coefficientMultiplierEmbedding (A := A)) m = X) :
    finiteSpectralMultiplier X hX s hs hclosed = m := by
  apply coefficientMultiplierEmbedding_injective (A := A)
  exact (coefficientMultiplierEmbedding_finiteSpectralMultiplier X hX s hs hclosed).trans hm.symm

/-- The same explicit multiplier has the displayed original left value. -/
theorem coefficientProductEmbedding_finiteSpectralMultiplier_fst
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    (a : A) :
    (coefficientProductEmbedding (A := A)) ((finiteSpectralMultiplier X hX s hs hclosed).fst a) =
      X * (coefficientProductEmbedding (A := A)) a := by
  rw [← coefficientMultiplierEmbedding_mul,
    coefficientMultiplierEmbedding_finiteSpectralMultiplier]

/-- The same explicit multiplier has the displayed original right value. -/
theorem coefficientProductEmbedding_finiteSpectralMultiplier_snd
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ))
    (hclosed : ∀ F : Set ℝ, IsClosed F →
      IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F))
    (a : A) :
    (coefficientProductEmbedding (A := A)) ((finiteSpectralMultiplier X hX s hs hclosed).snd a) =
      (coefficientProductEmbedding (A := A)) a * X := by
  rw [← mul_coefficientMultiplierEmbedding,
    coefficientMultiplierEmbedding_finiteSpectralMultiplier]

/-- Exact equivalence in the stated finite-spectrum domain. The forward
implication reuses the actual multiplier spectral provider; the reverse
constructs the multiplier above. -/
theorem mem_range_coefficientMultiplierEmbedding_iff_qclosed_spectral_of_spectrum_subset_finset
    (X : CoefficientOperatorProduct A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s : Finset ℝ) (hs : ∀ i, spectrum ℝ (X i) ⊆ (s : Set ℝ)) :
    X ∈ Set.range (coefficientMultiplierEmbedding (A := A)) ↔
      ∀ F : Set ℝ, IsClosed F →
        IsQClosedProjection (OperatorBoundedProduct.closedSpectralProjection X F) := by
  constructor
  · rintro ⟨m, hm⟩ F hF
    have hsa : IsSelfAdjoint m := by
      apply coefficientMultiplierEmbedding_injective (A := A)
      have hv := ((coefficientMultiplierEmbedding (A := A)).map_star' m).trans (congrArg star hm)
      refine hv.trans (Eq.trans ?_ hm.symm)
      apply lp.ext
      funext i
      exact (hX i).star_eq
    rw [← hm]
    exact isQClosedProjection_closedSpectralProjection_multiplier m hsa F hF
  · exact mem_range_coefficientMultiplierEmbedding_of_spectrum_subset_finset X hX s hs

end MathlibAnnex.Analysis.CStarAlgebra.NonUnitalCStarRepresentation
